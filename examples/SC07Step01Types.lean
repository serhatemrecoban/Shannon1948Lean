import SC07FairBitFidelity
import LeanInfoTheory.Shannon.SemanticBridge.Convexity

open LeanInfoTheory.Shannon ShannonCaseStudy.FairBitFidelity
open scoped BigOperators

namespace SC07Step01Caller

-- The distortion parameter and its equality constraint apply to any binary channel.
example : ∀ (d : NNReal), d ≤ 1 → ∀ W : Bool → PMF Bool,
    distortion W = (d : ℝ) →
      1 - natsToBits (Real.binEntropy (d : ℝ)) ≤ informationBits W :=
  lowerBound

private theorem offDiagonal (W : Bool → PMF Bool) :
    distortion W =
      (fairJoint W (false, true)).toReal + (fairJoint W (true, false)).toReal := by
  rw [distortion, decodingErrorProbability_eq_sum, Fintype.sum_prod_type]
  simp [add_comm]

local notation "fair" => PMF.uniformOfFintype Bool

private noncomputable def asymmetric : Bool → PMF Bool
  | false => PMF.pure false
  | true => fair

private theorem mismatchAtoms :
    (fairJoint asymmetric (false, true)).toReal = 0 ∧
      (fairJoint asymmetric (true, false)).toReal = 1 / 4 := by
  norm_num [fairJoint, PMF.channelJoint_apply, asymmetric, PMF.pure_apply,
    PMF.uniformOfFintype_apply, ENNReal.toReal_mul]

private theorem asymmetricDistortion : distortion asymmetric = 1 / 4 := by
  rw [offDiagonal, mismatchAtoms.1, mismatchAtoms.2, zero_add]

example : 1 - natsToBits (Real.binEntropy (1 / 4 : ℝ)) ≤ informationBits asymmetric := by
  have quarter_le_one : (1 / 4 : NNReal) ≤ 1 := by
    change (1 / 4 : ℝ) ≤ 1
    norm_num
  have bound := lowerBound (1 / 4 : NNReal) quarter_le_one asymmetric
    (by simpa using asymmetricDistortion)
  simpa using bound

-- Compute this objective from the output law and the two row entropies.
example : informationBits asymmetric = natsToBits (Real.binEntropy (1 / 4 : ℝ)) - 1 / 2 := by
  have outputMass : (((PMF.uniformOfFintype Bool).bind asymmetric) true).toReal = 1 / 4 := by
    rw [PMF.bind_toReal_apply, Fintype.sum_bool]
    norm_num [asymmetric, PMF.pure_apply, PMF.uniformOfFintype_apply]
  have meanRowEntropy : (∑ x, (fair x).toReal * entropy (asymmetric x)) = Real.log 2 / 2 := by
    rw [Fintype.sum_bool]
    simp only [asymmetric, entropy_uniformOfFintype, entropy_pure, Fintype.card_bool,
      Nat.cast_ofNat, mul_zero, add_zero]
    norm_num [PMF.uniformOfFintype_apply]
    ring
  have logTwo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  change mutualInfo (PMF.channelJoint fair asymmetric) / Real.log 2 =
    Real.binEntropy (1 / 4 : ℝ) / Real.log 2 - 1 / 2
  rw [mutualInfo_channelJoint_eq_entropy_bind_sub_sum, entropy_bool, outputMass, meanRowEntropy]
  field_simp [logTwo]

end SC07Step01Caller
