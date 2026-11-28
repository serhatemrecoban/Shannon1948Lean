import LeanInfoTheory.Shannon.SourceChannelSeparation

/-! # Matching a source prefix to a full channel block

At positive entropy equal to capacity, protect a fixed fraction of the
source letters using every channel use. Compression of the shorter word and
channel coding for the full word then have a common message budget.
-/

namespace ShannonCaseStudy.Theorem11

open LeanInfoTheory.Shannon Filter

universe u v w

/-- For a protected fraction strictly between zero and one, the prefix
compressor and full-length channel code share a positive budget. Their source
error and maximal channel error both vanish along all natural block lengths. -/
theorem exists_prefix_code_families
    {S : Type u} {X : Type v} {Y : Type w} [Fintype S] [Fintype X] [Nonempty X] [Fintype Y]
    (p : PMF S) (W : X → PMF Y) (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hH : 0 < entropy p) (hEq : entropy p = channelCapacity W) :
    ∃ (K : ℕ → ℕ) (hK : ∀ n, 1 ≤ K n)
      (a : ∀ n : ℕ, BlockSourceCode S ⌊ρ * (n : ℝ)⌋₊ (K n))
      (b : ∀ n : ℕ, BlockChannelCode X Y n (K n)),
      Tendsto (fun n : ℕ => (a n).errorProbability (PMF.iid p ⌊ρ * (n : ℝ)⌋₊))
        atTop (nhds 0) ∧
      Tendsto (fun n : ℕ => (b n).maximalErrorProbability W (hK n)) atTop (nhds 0) := by
  classical
  let m (n : ℕ) := ⌊ρ * (n : ℝ)⌋₊
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop ρ hρ
  have hroom : entropy p < entropy p / ρ :=
    (lt_div_iff₀ hρ).2 (mul_lt_of_lt_one_right hH hρ₁)
  obtain ⟨rs, hSource, hrs⟩ := exists_between hroom
  have hrs₀ : 0 ≤ rs := hH.le.trans hSource.le
  have hscaled : ρ * rs < channelCapacity W := by
    rw [← hEq, mul_comm]
    exact (lt_div_iff₀ hρ).1 hrs
  obtain ⟨rc, hgap, hChannel⟩ := exists_between hscaled
  obtain ⟨K, hK, a, hSourceError, hSourceRate⟩ :=
    exists_blockSourceCode_tendsto_errorProbability_zero p hSource
  obtain ⟨_, M, hM, c, hUniformError, hChannelRate⟩ :=
    isAchievableRate_of_lt_channelCapacity W ((mul_nonneg hρ.le hrs₀).trans hgap.le) hChannel
  obtain ⟨L, hL, B, _, _, hMaxError, _, hRetainedRate⟩ :=
    exists_expurgated_family_of_tendsto_errorProbability W rc M hM c hUniformError hChannelRate
  have hRate : ∀ᶠ n : ℕ in atTop, ρ * rs ≤ codeRate n (L n) := by
    simpa only [sub_sub_cancel] using hRetainedRate (rc - ρ * rs) (sub_pos.2 hgap)
  have hfit : ∀ᶠ n in atTop, K (m n) ≤ L n := by
    filter_upwards [eventually_gt_atTop 0, hm.eventually (eventually_gt_atTop 0),
      hm.eventually hSourceRate, hRate] with n hn hmn hsrc hchan
    have hfloor : (m n : ℝ) ≤ ρ * n := Nat.floor_le (mul_nonneg hρ.le (Nat.cast_nonneg n))
    have hlog : (m n : ℝ) * rs ≤ n * codeRate n (L n) := calc
      (m n : ℝ) * rs ≤ (ρ * n) * rs := mul_le_mul_of_nonneg_right hfloor hrs₀
      _ = n * (ρ * rs) := by ring
      _ ≤ n * codeRate n (L n) := mul_le_mul_of_nonneg_left hchan (Nat.cast_nonneg n)
    have hsize := ((codeRate_le_iff hmn (hK _) rs).mp hsrc).trans (Real.exp_le_exp.mpr hlog)
    rw [exp_mul_codeRate hn (hL n)] at hsize
    exact_mod_cast hsize
  -- A total code also needs maps at the finitely many lengths before the budgets fit.
  let b (n : ℕ) : BlockChannelCode X Y n (K (m n)) :=
    if fit : K (m n) ≤ L n then
      (B n).restrictMessages (Fin.castLEEmb fit) ⟨0, hK _⟩
    else
      (fun _ => (B n).encoder ⟨0, hL n⟩, fun _ => ⟨0, hK _⟩)
  refine ⟨fun n => K (m n), fun n => hK (m n), fun n => a (m n), b,
    hSourceError.comp hm, ?_⟩
  apply squeeze_zero' _ _ hMaxError
  · apply Eventually.of_forall
    intro n
    let π : PMF (Fin (K (m n))) := PMF.pure ⟨0, hK _⟩
    exact (decodingErrorProbability_nonneg _ _).trans
      ((b n).errorProbabilityWithPrior_le_maximalErrorProbability W π (hK _))
  · filter_upwards [hfit] with n fit
    unfold b
    rw [dif_pos fit]
    apply (BlockChannelCode.maximalErrorProbability_le_iff _ W _ _).2
    intro j
    exact ((B n).messageErrorProbability_restrictMessages_le W (Fin.castLEEmb fit)
      ⟨0, hK _⟩ j).trans (((B n).maximalErrorProbability_le_iff W (hL n) _).1 le_rfl _)

end ShannonCaseStudy.Theorem11
