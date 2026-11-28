import LeanInfoTheory.Probability.FiniteChannel
import LeanInfoTheory.Shannon.Fano
import LeanInfoTheory.Shannon.Units

/-! # A fair bit at exact distortion

Shannon's discrete fidelity example counts the fraction of mismatched symbols.
SC07 specializes the fixed valuation in corrected Part V §§27–28 (pp. 49–50,
October §§26–27, pp. 648–649) to a single fair source bit and a binary reconstruction.
-/

namespace ShannonCaseStudy.FairBitFidelity

open LeanInfoTheory.Shannon

/-- Sample the fair source bit first, then its reconstruction from the selected row. -/
noncomputable def fairJoint (W : Bool → PMF Bool) : PMF (Bool × Bool) :=
  PMF.channelJoint (PMF.uniformOfFintype Bool) W

/-- The probability that the reconstructed bit differs from the source bit. -/
noncomputable def distortion (W : Bool → PMF Bool) : ℝ :=
  decodingErrorProbability (fairJoint W) (id : Bool → Bool)

/-- Mutual information in bits per source symbol under the fixed fair input. -/
noncomputable def informationBits (W : Bool → PMF Bool) : ℝ :=
  natsToBits (mutualInfo (fairJoint W))

/-- At exact mismatch probability `d`, every reconstruction carries at least
`1 - h₂(d)` bits per fair source symbol, including both deterministic endpoints. -/
theorem lowerBound (d : NNReal) (_hd : d ≤ 1) (W : Bool → PMF Bool)
    (hW : distortion W = (d : ℝ)) :
    1 - natsToBits (Real.binEntropy (d : ℝ)) ≤ informationBits W := by
  have hfano := condEntropy_fano (fairJoint W) (id : Bool → Bool)
  change decodingErrorProbability (fairJoint W) id = (d : ℝ) at hW
  rw [hW] at hfano
  norm_num [Fintype.card_bool] at hfano
  have hsource : entropy (fstMarginal (fairJoint W)) = Real.log 2 := by
    simp only [fstMarginal, fairJoint, PMF.channelJoint_map_fst, entropy_uniformOfFintype,
      Fintype.card_bool, Nat.cast_ofNat]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change 1 - Real.binEntropy (d : ℝ) / Real.log 2 ≤ mutualInfo (fairJoint W) / Real.log 2
  rw [mutualInfo_eq_entropy_fstMarginal_sub_condEntropy, hsource, sub_div, div_self hlog.ne']
  exact sub_le_sub_left (div_le_div_of_nonneg_right hfano hlog.le) 1

end ShannonCaseStudy.FairBitFidelity
