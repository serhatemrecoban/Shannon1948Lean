import SC04CoverCount
import LeanInfoTheory.Shannon.SemanticBridge.AEP
import LeanInfoTheory.Shannon.CodingRate

/-! # Typical words and fixed-mass covers for a finite iid source

Theorem 3 in §7 of the corrected edition separates small exceptional mass from
small information deviation. Theorem 4 gives the exponential growth rate of
the number of words needed to cover a prescribed mass. Here the source is iid
and information is in nats.
-/

namespace ShannonCaseStudy

open LeanInfoTheory.Shannon Filter
open scoped Classical

universe u

/-- Given a positive width and a positive mass tolerance, the complement of
the supported typical set eventually has mass below that tolerance. -/
private theorem eventually_coverMass_typical_compl_lt {A : Type u} [Fintype A]
    (p : PMF A) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, coverMass (PMF.iid p n) (weakTypicalSet p n δ)ᶜ < η := by
  apply eventually_atTop.mp
  have typical := (tendsto_prob_weakTypicalSet p hδ).eventually
    (lt_mem_nhds (show 1 - η < 1 by linarith))
  filter_upwards [typical] with n hn
  let T := weakTypicalSet p n δ
  have hsum : coverMass (PMF.iid p n) T + coverMass (PMF.iid p n) Tᶜ = 1 := by
    unfold coverMass
    rw [Finset.sum_add_sum_compl, PMF.sum_toReal]
  rw [← coverMass_eq_toOuterMeasure (PMF.iid p n) T] at hn
  change coverMass (PMF.iid p n) Tᶜ < η
  linarith

/-- At every sufficiently large length the exceptional class has mass less
than `ε`. Each remaining word has positive probability, and its negative log
probability per symbol differs from the source entropy by less than `δ`. -/
theorem iidTwoClasses {A : Type u} [Fintype A] (p : PMF A)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ N₀, ∃ B : Finset (Fin n → A),
      coverMass (PMF.iid p n) B < ε ∧
      ∀ w : Fin n → A, w ∉ B →
        0 < (PMF.iid p n w).toReal ∧
        |(-Real.log (PMF.iid p n w).toReal) / (n : ℝ) - entropy p| < δ := by
  obtain ⟨N, hN⟩ := eventually_coverMass_typical_compl_lt p δ ε hδ hε
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  intro n hn
  refine ⟨(weakTypicalSet p n δ)ᶜ, hN n (Nat.le_trans (Nat.le_succ N) hn), ?_⟩
  intro w hw
  have hwT : w ∈ weakTypicalSet p n δ := by simpa using hw
  obtain ⟨_, hsupp, hdev⟩ := (mem_weakTypicalSet p).1 hwT
  have hmass : 0 < (PMF.iid p n w).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hsupp) (PMF.apply_ne_top _ _)
  exact ⟨hmass, by rwa [selfInfo_of_toReal_ne_zero _ hmass.ne'] at hdev⟩

/-- Eventually the supported typical words cover the threshold and fit within
the upper entropy bound. At the same lengths every qualifying cover satisfies
the lower cardinality bound. -/
theorem iidCoverBounds {A : Type u} [Fintype A] (p : PMF A)
    (q : Set.Ioo (0 : ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ (n : ℕ) in atTop,
      let P := PMF.iid p n
      let T := weakTypicalSet p n δ
      (q : ℝ) ≤ coverMass P T ∧
        (T.card : ℝ) ≤ Real.exp ((n : ℝ) * (entropy p + δ)) ∧
        ∀ S : Finset (Fin n → A), (q : ℝ) ≤ coverMass P S →
          ((q : ℝ) / 2) * Real.exp ((n : ℝ) * (entropy p - δ)) ≤ (S.card : ℝ) := by
  have hη : 0 < min (1 - (q : ℝ)) ((q : ℝ) / 2) :=
    lt_min (sub_pos.mpr q.property.2) (half_pos q.property.1)
  obtain ⟨N, hN⟩ := eventually_coverMass_typical_compl_lt p δ _ hδ hη
  filter_upwards [eventually_ge_atTop N] with n hn
  let P := PMF.iid p n
  let T := weakTypicalSet p n δ
  have hbad : coverMass P Tᶜ < min (1 - (q : ℝ)) ((q : ℝ) / 2) := hN n hn
  obtain ⟨hbadCover, hbadHalf⟩ := lt_min_iff.mp hbad
  have htotal : coverMass P T + coverMass P Tᶜ = 1 := by
    unfold coverMass
    rw [Finset.sum_add_sum_compl, PMF.sum_toReal]
  refine ⟨show (q : ℝ) ≤ coverMass P T by linarith, card_weakTypicalSet_le p n δ, ?_⟩
  intro S hS
  have houtside : coverMass P (S \ T) ≤ coverMass P Tᶜ :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hw => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hw).2)
      (fun w _ _ => P.toReal_nonneg w)
  have hsplit : coverMass P (S ∩ T) + coverMass P (S \ T) = coverMass P S :=
    Finset.sum_inter_add_sum_sdiff S T (fun w => (P w).toReal)
  have hinside : (q : ℝ) / 2 ≤ coverMass P (S ∩ T) := by linarith
  have hcap : coverMass P (S ∩ T) ≤ (S.card : ℝ) * Real.exp (-(n : ℝ) * (entropy p - δ)) := by
    calc
      _ ≤ ∑ _w ∈ S ∩ T, Real.exp (-(n : ℝ) * (entropy p - δ)) :=
        Finset.sum_le_sum fun _ hw => (weakTypicalSet_mass_bounds p (Finset.mem_inter.mp hw).2).2
      _ = ((S ∩ T).card : ℝ) * Real.exp (-(n : ℝ) * (entropy p - δ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_right (hinside.trans hcap)
    (Real.exp_pos ((n : ℝ) * (entropy p - δ))).le
  simpa only [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] using h

/-- At each fixed interior probability threshold the normalized log of the
minimum covering count tends to the one-letter entropy in nats. -/
theorem tendsto_minCoverRate {A : Type u} [Fintype A] (p : PMF A)
    (q : Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => codeRate n (minCoverCount (PMF.iid p n) q)) atTop (nhds (entropy p)) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  let δ := r / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hhalf : 0 < (q : ℝ) / 2 := half_pos q.property.1
  have htail := (tendsto_const_div_atTop_nhds_zero_nat (Real.log ((q : ℝ) / 2))).eventually
    (lt_mem_nhds (neg_lt_zero.mpr hδ))
  filter_upwards [eventually_gt_atTop (0 : ℕ), iidCoverBounds p q δ hδ, htail] with n hn hbounds hlog
  let P := PMF.iid p n
  let T := weakTypicalSet p n δ
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hpos, ⟨S, hcard, hS⟩, hleast⟩ := minCoverCount_spec P q
  obtain ⟨hT, hTcard, hlower⟩ := hbounds
  have hupper : codeRate n (minCoverCount P q) ≤ entropy p + δ :=
    (codeRate_le_iff hn hpos _).mpr ((Nat.cast_le.mpr (hleast T hT)).trans hTcard)
  have hmass := Real.log_le_log (mul_pos hhalf (Real.exp_pos _)) (hlower S hS)
  rw [hcard, Real.log_mul hhalf.ne' (Real.exp_pos _).ne', Real.log_exp] at hmass
  have hlowerRate : Real.log ((q : ℝ) / 2) / n + (entropy p - δ) ≤ codeRate n (minCoverCount P q) := by
    rw [codeRate, le_div_iff₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne', mul_comm (entropy p - δ)]
    exact hmass
  change -δ < Real.log ((q : ℝ) / 2) / n at hlog
  change dist (codeRate n (minCoverCount P q)) (entropy p) < r
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [show δ = r / 3 from rfl]

/-- Shannon’s descending cumulative crossing has the same fixed-threshold
limit for every family of tie orderings. -/
theorem tendsto_firstCoverRate {A : Type u} [Fintype A] (p : PMF A)
    (q : Set.Ioo (0 : ℝ) 1)
    (e : ∀ n : ℕ, Fin (Fintype.card (Fin n → A)) ≃ (Fin n → A))
    (he : ∀ n, Antitone (fun i => (PMF.iid p n (e n i)).toReal)) :
    Tendsto (fun n : ℕ => codeRate n (firstCoverCount (PMF.iid p n) (e n) q))
      atTop (nhds (entropy p)) := by
  simpa only [firstCoverCount_eq_minCoverCount _ _ (he _) q] using tendsto_minCoverRate p q

end ShannonCaseStudy
