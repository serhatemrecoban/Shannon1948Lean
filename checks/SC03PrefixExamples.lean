import SC03PrefixEstimate
import SC01PrefixConsumer
import LeanInfoTheory.Shannon.EntropyBounds
import LeanInfoTheory.Shannon.PrefixCodeLengthIid
import LeanInfoTheory.Examples.StochasticChannels

/-! Finite block examples for the rounded and attained optimal prefix lengths. -/

namespace ShannonCaseStudy.Checks

open LeanInfoTheory.Shannon

/-- Specializing the local block theorem to an iid law cancels the blocklength
in the entropy per source symbol. -/
private theorem iidOptimalPrefixBounds {A : Type*} [Fintype A] (p : PMF A)
    (n : ℕ) (hn : 0 < n) :
    natsToBits (entropy p) ≤ optimalPrefixLength (PMF.iid p n) / (n : ℝ) ∧
      optimalPrefixLength (PMF.iid p n) / (n : ℝ) < natsToBits (entropy p) + 1 / n := by
  obtain ⟨_, hlower, hupper⟩ := optimalPrefixLengthPerSymbol n hn (PMF.iid p n)
  have hrate : natsToBits (entropy (PMF.iid p n)) / n = natsToBits (entropy p) := by
    rw [entropy_iid]
    change ((n : ℝ) * entropy p / Real.log 2) / n = entropy p / Real.log 2
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact ⟨hrate ▸ hlower, hrate ▸ hupper⟩

example {A : Type*} [Fintype A] (p : PMF A) (n : ℕ) (hn : 0 < n) :
    natsToBits (entropy p) ≤ optimalPrefixLength (PMF.iid p n) / (n : ℝ) ∧
      optimalPrefixLength (PMF.iid p n) / (n : ℝ) < natsToBits (entropy p) + 1 / n :=
  optimalPrefixLength_iid_div_bounds p n hn

private theorem doubleBitInjective :
    Function.Injective (fun b : Bool => fun _ : Fin 2 => b) :=
  fun _ _ h => congrFun h 0

private theorem repeatedBitSupport (w : Fin 2 → Bool) :
    w ∈ repeatedBit.supportFinset ↔ ∃ b : Bool, (fun _ : Fin 2 => b) = w := by
  simp [PMF.mem_supportFinset, repeatedBit]

private theorem repeatedBitConstantMass (b : Bool) :
    (repeatedBit (fun _ : Fin 2 => b)).toReal = 1 / 2 := by
  rw [repeatedBit, PMF.map_apply_of_injective _ doubleBitInjective,
    PMF.uniformOfFintype_apply]
  norm_num

/-- Repeating a fair bit creates two equiprobable constant words. Their rounded
code and an optimal code each cost one binary digit per block of two symbols. -/
theorem repeatedBitPrefixRates :
    (∀ w : Fin 2 → Bool,
      w ∈ repeatedBit.supportFinset ↔ ∃ b : Bool, (fun _ : Fin 2 => b) = w) ∧
    (∀ b : Bool, (repeatedBit (fun _ : Fin 2 => b)).toReal = 1 / 2) ∧
    ∃ c : ↥repeatedBit.supportFinset → List Bool, IsBinaryPrefixCode c ∧
      (∀ w, (c w).length = 1) ∧ natsToBits (entropy repeatedBit) = 1 ∧
      expectedCodewordLength repeatedBit c = 1 ∧ optimalPrefixLength repeatedBit = 1 ∧
      natsToBits (entropy repeatedBit) / 2 = 1 / 2 ∧
      expectedCodewordLength repeatedBit c / 2 = 1 / 2 ∧
      optimalPrefixLength repeatedBit / 2 = 1 / 2 := by
  obtain ⟨c, hc, hrounded, _, _⟩ := roundedPrefixLengthPerSymbol 2 (by decide) repeatedBit
  have hlength (w : ↥repeatedBit.supportFinset) : (c w).length = 1 := by
    obtain ⟨b, hb⟩ := (repeatedBitSupport w.val).mp w.property
    rw [hrounded, ← hb, repeatedBitConstantMass, one_div, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hentropy : natsToBits (entropy repeatedBit) = 1 := by
    rw [repeatedBit, entropy_map_injective _ doubleBitInjective, entropy_uniformOfFintype,
      Fintype.card_bool, Nat.cast_ofNat]
    exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hmean : expectedCodewordLength repeatedBit c = 1 := by
    classical
    simp only [expectedCodewordLength, hlength, Nat.cast_one, mul_one]
    rw [Finset.sum_coe_sort repeatedBit.supportFinset (fun w => (repeatedBit w).toReal)]
    apply Eq.trans _ repeatedBit.sum_toReal
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    have hz := (repeatedBit.apply_eq_zero_iff w).mpr
      (fun hs => hw ((repeatedBit.mem_supportFinset w).mpr hs))
    simp [hz]
  have hopt : optimalPrefixLength repeatedBit = 1 := by
    apply le_antisymm ((isLeast_optimalPrefixLength repeatedBit).2 ⟨c, hc, hmean⟩)
    simpa only [hentropy] using repeatedBitOptimalBounds.1
  exact ⟨repeatedBitSupport, repeatedBitConstantMass, c, hc, hlength, hentropy,
    hmean, hopt, by rw [hentropy], by rw [hmean], by rw [hopt]⟩

/-- The released biased Boolean law, transported to one-coordinate source words. -/
noncomputable def biasedOneBitBlock : PMF (Fin 1 → Bool) :=
  LeanInfoTheory.Examples.StochasticChannels.biasedLaw.map (Equiv.funUnique (Fin 1) Bool).symm

private theorem biasedBlockMass (w : Fin 1 → Bool) :
    (biasedOneBitBlock w).toReal = if w 0 then 3 / 4 else 1 / 4 := by
  let e := Equiv.funUnique (Fin 1) Bool
  have h : biasedOneBitBlock w = LeanInfoTheory.Examples.StochasticChannels.biasedLaw (w 0) := by
    have heval : e w = w 0 := congrArg w (Subsingleton.elim default 0)
    rw [← heval]
    change (LeanInfoTheory.Examples.StochasticChannels.biasedLaw.map e.symm) w = _
    simpa only [Equiv.symm_apply_apply] using
      PMF.map_apply_equiv LeanInfoTheory.Examples.StochasticChannels.biasedLaw e.symm (e w)
  rw [h]
  have quarter : (1 - 3 / 4 : NNReal) = 1 / 4 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by change (3 / 4 : ℝ) ≤ 1; norm_num)]
    norm_num
  cases hw : w 0 <;>
    simp only [LeanInfoTheory.Examples.StochasticChannels.biasedLaw, PMF.ofFintype_apply,
      Bool.cond_false, Bool.cond_true, quarter] <;> norm_num

private theorem biasedBlockSupported (w : Fin 1 → Bool) : w ∈ biasedOneBitBlock.supportFinset := by
  rw [PMF.mem_supportFinset, PMF.mem_support_iff]
  intro hz
  have h := biasedBlockMass w
  rw [hz] at h
  cases hw : w 0 <;> norm_num [hw] at h

private def biasedBlockAtom (b : Bool) : ↥biasedOneBitBlock.supportFinset :=
  ⟨fun _ => b, biasedBlockSupported _⟩

private theorem biasedBlockMean (c : ↥biasedOneBitBlock.supportFinset → List Bool) :
    expectedCodewordLength biasedOneBitBlock c =
      3 / 4 * ((c (biasedBlockAtom true)).length : ℝ) +
      1 / 4 * ((c (biasedBlockAtom false)).length : ℝ) := by
  let e : Bool ≃ ↥biasedOneBitBlock.supportFinset :=
    ⟨biasedBlockAtom, fun w => w.val 0, fun _ => rfl,
      fun w => Subtype.ext (funext fun i => congrArg w.val (Subsingleton.elim 0 i))⟩
  unfold expectedCodewordLength
  rw [← e.sum_comp _, Fintype.sum_bool]
  simp only [biasedBlockMass]
  rfl

private theorem biasedBlockMinimum : optimalPrefixLength biasedOneBitBlock = 1 := by
  let oneBit (w : ↥biasedOneBitBlock.supportFinset) : List Bool := [w.val 0]
  have hprefix : IsBinaryPrefixCode oneBit := by
    intro x y h
    have hbit : x.val 0 = y.val 0 := by
      simpa [oneBit] using h.eq_of_length_le (by rfl)
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0]
    exact hbit
  have cost : expectedCodewordLength biasedOneBitBlock oneBit = 1 := by
    norm_num [biasedBlockMean, oneBit]
  have least := isLeast_optimalPrefixLength biasedOneBitBlock
  refine le_antisymm (least.2 ⟨oneBit, hprefix, cost⟩) ?_
  obtain ⟨d, hd, hcost⟩ := least.1
  have length_pos (b : Bool) : 1 ≤ (d (biasedBlockAtom b)).length := by
    by_contra! h
    have hnil : d (biasedBlockAtom b) = [] := List.length_eq_zero_iff.mp (by omega)
    have heq : biasedBlockAtom b = biasedBlockAtom (!b) := hd (hnil ▸ List.nil_prefix)
    have : b = !b := congrArg (fun w : ↥biasedOneBitBlock.supportFinset => w.val 0) heq
    cases b <;> contradiction
  rw [← hcost, biasedBlockMean]
  have htrue : (1 : ℝ) ≤ (d (biasedBlockAtom true)).length := by exact_mod_cast length_pos true
  have hfalse : (1 : ℝ) ≤ (d (biasedBlockAtom false)).length := by exact_mod_cast length_pos false
  linarith

/-- At blocklength one, the rounded binary lengths cost a quarter bit more than the minimum. -/
theorem biasedOneBlockPrefixCosts :
    (∀ w : Fin 1 → Bool, (biasedOneBitBlock w).toReal = if w 0 then 3 / 4 else 1 / 4) ∧
    (∀ w : Fin 1 → Bool, w ∈ biasedOneBitBlock.supportFinset) ∧
    ∃ c : ↥biasedOneBitBlock.supportFinset → List Bool, IsBinaryPrefixCode c ∧
      (∀ w, (c w).length = if w.val 0 then 1 else 2) ∧
      expectedCodewordLength biasedOneBitBlock c = 5 / 4 ∧
      optimalPrefixLength biasedOneBitBlock = 1 ∧
      optimalPrefixLength biasedOneBitBlock < expectedCodewordLength biasedOneBitBlock c := by
  obtain ⟨c, hc, hround, _, _⟩ := roundedPrefixLengthPerSymbol 1 (by decide) biasedOneBitBlock
  have lengths (w : ↥biasedOneBitBlock.supportFinset) :
      (c w).length = if w.val 0 then 1 else 2 := by
    rw [hround, biasedBlockMass]
    cases hw : w.val 0
    · change ⌈-Real.logb 2 (1 / 4 : ℝ)⌉₊ = 2
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.logb_inv, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    · change ⌈-Real.logb 2 (3 / 4 : ℝ)⌉₊ = 1
      apply (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).2
      have hneg : Real.logb 2 (3 / 4 : ℝ) < 0 := Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
      have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      have hmono : Real.logb 2 (1 / 2 : ℝ) < Real.logb 2 (3 / 4 : ℝ) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      norm_num
      constructor <;> linarith
  have mean : expectedCodewordLength biasedOneBitBlock c = 5 / 4 := by
    norm_num [biasedBlockMean, lengths, biasedBlockAtom]
  exact ⟨biasedBlockMass, biasedBlockSupported, c, hc, lengths, mean, biasedBlockMinimum,
    by rw [mean, biasedBlockMinimum]; norm_num⟩

/-- For a point mass the rounded encoder sends the sole supported word to the
empty list. With the block count known, the rounded and optimal costs are zero. -/
theorem pureBlockPrefixCosts {A : Type*} [Fintype A] (n : ℕ) (hn : 0 < n) (w : Fin n → A) :
    let P := PMF.pure w
    (∀ v, v ∈ P.supportFinset ↔ v = w) ∧
      ∃ c : ↥P.supportFinset → List Bool, IsBinaryPrefixCode c ∧ (∀ a, c a = []) ∧
        natsToBits (entropy P) = 0 ∧ expectedCodewordLength P c = 0 ∧
        optimalPrefixLength P = 0 := by
  classical
  let P := PMF.pure w
  have hs (v : Fin n → A) : v ∈ P.supportFinset ↔ v = w :=
    (P.mem_supportFinset v).trans (PMF.mem_support_pure_iff w v)
  obtain ⟨c, hc, hlength, _, _⟩ := roundedPrefixLengthPerSymbol n hn P
  have hempty (a : ↥P.supportFinset) : c a = [] := by
    apply List.length_eq_zero_iff.mp
    rw [hlength]
    simp [P, (hs a.val).mp a.property]
  have hbits : natsToBits (entropy P) = 0 := by
    change entropy (PMF.pure w) / Real.log 2 = 0
    rw [entropy_pure, zero_div]
  have hmean : expectedCodewordLength P c = 0 := by simp [expectedCodewordLength, hempty]
  have hleast := isLeast_optimalPrefixLength P
  exact ⟨hs, c, hc, hempty, hbits, hmean,
    le_antisymm (hleast.2 ⟨c, hc, hmean⟩) (hbits ▸ (optimalPrefixLength_bounds P).1)⟩

end ShannonCaseStudy.Checks
