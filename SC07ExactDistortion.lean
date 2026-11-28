import SC07FairBitFidelity
import LeanInfoTheory.Shannon.StandardChannelCapacity

/-! # Least mutual information at exact distortion for a fair bit -/

namespace ShannonCaseStudy.FairBitFidelity

open LeanInfoTheory.Shannon

/-- The mismatch event consists of the two off-diagonal atoms of the joint law. -/
theorem distortion_offDiagonal (W : Bool → PMF Bool) :
    distortion W =
      (fairJoint W (false, true)).toReal + (fairJoint W (true, false)).toReal := by
  rw [distortion, decodingErrorProbability_eq_sum, Fintype.sum_prod_type]
  simp [add_comm]

/-- Among all binary reconstructions with exact distortion `d`, the binary
symmetric channel attains the least mutual information in bits per source symbol. -/
theorem attainedMinimum (d : NNReal) (hd : d ≤ 1) :
    let B := PMF.binarySymmetricChannel d hd
    let m := 1 - natsToBits (Real.binEntropy (d : ℝ))
    distortion B = (d : ℝ) ∧ informationBits B = m ∧
      IsLeast {r : ℝ | ∃ W : Bool → PMF Bool,
        distortion W = (d : ℝ) ∧ informationBits W = r} m := by
  let B := PMF.binarySymmetricChannel d hd
  have mismatchAtom (x : Bool) : (fairJoint B (x, !x)).toReal = (d : ℝ) / 2 := by
    cases x <;>
      norm_num [B, fairJoint, PMF.channelJoint_apply, PMF.uniformOfFintype_apply,
        PMF.binarySymmetricChannel, PMF.binaryMixture_apply, PMF.pure_apply,
        ENNReal.toReal_mul] <;> ring
  have hdist : distortion B = (d : ℝ) := calc
    distortion B = (fairJoint B (false, true)).toReal + (fairJoint B (true, false)).toReal :=
      distortion_offDiagonal B
    _ = (d : ℝ) / 2 + (d : ℝ) / 2 :=
      congrArg₂ (· + ·) (mismatchAtom false) (mismatchAtom true)
    _ = (d : ℝ) := by ring
  have hinfo : informationBits B = 1 - natsToBits (Real.binEntropy (d : ℝ)) := by
    rw [informationBits, fairJoint, mutualInfo_channelJoint_binarySymmetricChannel_uniformOfFintype,
      channelCapacity_binarySymmetricChannel_bits]
  refine ⟨hdist, hinfo, ⟨B, hdist, hinfo⟩, ?_⟩
  rintro r ⟨W, hW, rfl⟩
  exact lowerBound d hd W hW

end ShannonCaseStudy.FairBitFidelity
