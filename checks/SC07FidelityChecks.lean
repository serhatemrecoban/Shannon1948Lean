import SC07ExactDistortion

/-! # Exact-distortion checks for a fair bit

The least information in bits per source symbol is one at either deterministic
endpoint and zero at crossover one half. A constant reconstruction also attains
zero information at distortion one half.
-/

namespace ShannonCaseStudy.Checks.FairBitFidelity

open LeanInfoTheory.Shannon ShannonCaseStudy.FairBitFidelity

private theorem bitsZero : natsToBits 0 = 0 := zero_div (Real.log 2)

/-- Exact reproduction carries one bit under the fair input. -/
theorem minimumAtZero :
    let B := PMF.binarySymmetricChannel 0 zero_le_one
    distortion B = 0 ∧ informationBits B = 1 ∧
      IsLeast {r : ℝ | ∃ W : Bool → PMF Bool, distortion W = 0 ∧ informationBits W = r} 1 := by
  simpa only [NNReal.coe_zero, Real.binEntropy_zero, bitsZero, sub_zero]
    using attainedMinimum 0 zero_le_one

/-- At crossover one half the BSC attains the zero-bit minimum. -/
theorem minimumAtHalf :
    let B := PMF.binarySymmetricChannel (1 / 2) (NNReal.half_le_self 1)
    distortion B = 1 / 2 ∧ informationBits B = 0 ∧
      IsLeast {r : ℝ | ∃ W : Bool → PMF Bool, distortion W = 1 / 2 ∧ informationBits W = r} 0 := by
  have halfValue : 1 - natsToBits (Real.binEntropy (1 / 2 : ℝ)) = 0 := by
    rw [one_div, Real.binEntropy_two_inv]
    change 1 - Real.log 2 / Real.log 2 = 0
    rw [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', sub_self]
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_two, halfValue]
    using attainedMinimum (1 / 2) (NNReal.half_le_self 1)

/-- At crossover one the bit is always wrong and still carries one bit. -/
theorem minimumAtOne :
    let B := PMF.binarySymmetricChannel 1 le_rfl
    distortion B = 1 ∧ informationBits B = 1 ∧
      IsLeast {r : ℝ | ∃ W : Bool → PMF Bool, distortion W = 1 ∧ informationBits W = r} 1 := by
  simpa only [NNReal.coe_one, Real.binEntropy_one, bitsZero, sub_zero]
    using attainedMinimum 1 le_rfl

/-- Both source atoms have positive mass, so distortion one determines both rows. -/
theorem complement_of_distortion_one (W : Bool → PMF Bool)
    (hW : distortion W = 1) : ∀ x : Bool, W x = PMF.pure (!x) := by
  rw [distortion_offDiagonal] at hW
  norm_num [fairJoint, PMF.uniformOfFintype_apply, ENNReal.toReal_mul] at hW
  have falseBound := (W false).toReal_le_one true
  have trueBound := (W true).toReal_le_one false
  intro x
  apply ((W x).eq_pure_iff_support_eq_singleton (!x)).2
  apply ((W x).apply_eq_one_iff (!x)).1
  apply (ENNReal.toReal_eq_one_iff _).1
  cases x
  · change (W false true).toReal = 1
    linarith
  · change (W true false).toReal = 1
    linarith

/-- The constant observation has zero information and misses precisely the true input. -/
theorem constantFalse_distortion_information :
    distortion (fun _ : Bool => PMF.pure false) = 1 / 2 ∧
      informationBits (fun _ : Bool => PMF.pure false) = 0 := by
  constructor
  · rw [distortion_offDiagonal]
    norm_num [fairJoint, PMF.uniformOfFintype_apply, PMF.pure_apply, ENNReal.toReal_mul]
  · change natsToBits (mutualInfo (indepProd (PMF.uniformOfFintype Bool) (PMF.pure false))) = 0
    rw [(mutualInfo_eq_zero_iff_isIndependent _).2 (isIndependent_indepProd _ _)]
    exact bitsZero

end ShannonCaseStudy.Checks.FairBitFidelity
