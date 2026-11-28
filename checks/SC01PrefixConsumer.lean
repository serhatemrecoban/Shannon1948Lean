import LeanInfoTheory.Shannon.PrefixCodeLength
import Mathlib.Probability.Distributions.Uniform

/-! Binary prefix coding for a two-symbol block formed by repeating a fair bit. -/

namespace ShannonCaseStudy.Checks

open LeanInfoTheory.Shannon

/-- Both positions in the block contain the same fair bit. -/
noncomputable def repeatedBit : PMF (Fin 2 → Bool) :=
  PMF.map (fun b : Bool => fun _ : Fin 2 => b) (PMF.uniformOfFintype Bool)

/-- The word 01 has zero mass because the repeated bit has equal coordinates. -/
theorem repeatedBitMixedWordMass :
    repeatedBit (fun i : Fin 2 => decide (i = 1)) = 0 := by
  apply (repeatedBit.apply_eq_zero_iff _).2
  intro h
  rw [repeatedBit, PMF.mem_support_map_iff] at h
  obtain ⟨b, _, hword⟩ := h
  have hzero : b = false := congrFun hword 0
  have hone : b = true := congrFun hword 1
  exact (by decide : false ≠ true) (hzero.symm.trans hone)

/-- A binary prefix code realizes the rounded information of each supported block. -/
theorem repeatedBitRoundedCode :
    ∃ c : ↥repeatedBit.supportFinset → List Bool, IsBinaryPrefixCode c ∧
      (∀ a, (c a).length = ⌈-Real.logb 2 (repeatedBit a.val).toReal⌉₊) ∧
      expectedCodewordLength repeatedBit c < natsToBits (entropy repeatedBit) + 1 :=
  exists_isBinaryPrefixCode_length_eq_ceil repeatedBit

/-- The optimal mean binary code length lies within one bit of the block entropy. -/
theorem repeatedBitOptimalBounds :
    natsToBits (entropy repeatedBit) ≤ optimalPrefixLength repeatedBit ∧
      optimalPrefixLength repeatedBit < natsToBits (entropy repeatedBit) + 1 :=
  optimalPrefixLength_bounds repeatedBit

end ShannonCaseStudy.Checks
