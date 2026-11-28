import SC07FidelityChecks

open LeanInfoTheory.Shannon
open ShannonCaseStudy.FairBitFidelity
open ShannonCaseStudy.Checks.FairBitFidelity

namespace SC07Step02Caller

private abbrev exactValues (d : ℝ) : Set ℝ :=
  {r | ∃ W : Bool → PMF Bool, distortion W = d ∧ informationBits W = r}

-- Obtain feasibility, the objective and the least-element property from a single witness.
example (d : NNReal) (hd : d ≤ 1) (W : Bool → PMF Bool)
    (hW : distortion W = (d : ℝ)) :
    let B := PMF.binarySymmetricChannel d hd
    let m := 1 - natsToBits (Real.binEntropy (d : ℝ))
    distortion B = (d : ℝ) ∧ informationBits B = m ∧
      IsLeast (exactValues d) m ∧ m ≤ informationBits W := by
  obtain ⟨hD, hI, least⟩ := attainedMinimum d hd
  exact ⟨hD, hI, least, least.2 ⟨W, hW, rfl⟩⟩

example : IsLeast (exactValues 0) 1 ∧ IsLeast (exactValues (1 / 2)) 0 ∧
    IsLeast (exactValues 1) 1 :=
  ⟨minimumAtZero.2.2, minimumAtHalf.2.2, minimumAtOne.2.2⟩

example (W : Bool → PMF Bool) (hW : distortion W = 1) :
    ∀ x, W x = PMF.pure (!x) :=
  complement_of_distortion_one W hW

example :
    let C := fun _ : Bool => PMF.pure false
    informationBits C = 0 ∧ distortion C ≤ 1 ∧ distortion C ≠ 1 := by
  obtain ⟨hD, hI⟩ := constantFalse_distortion_information
  exact ⟨hI, hD.trans_le (by norm_num), fun h => by linarith [hD, h]⟩

-- Compare the two exact minima and the upper-budget witness in the same units.
example :
    let m := 1 - natsToBits (Real.binEntropy (1 / 4 : ℝ))
    IsLeast (exactValues (1 / 4)) m ∧ IsLeast (exactValues (3 / 4)) m ∧
      0 < m ∧ ∃ C : Bool → PMF Bool,
        distortion C = 1 / 2 ∧ distortion C ≤ 3 / 4 ∧ informationBits C = 0 := by
  have hquarter : (1 / 4 : NNReal) ≤ 1 := by
    change (1 / 4 : ℝ) ≤ 1
    norm_num
  have hthree : (3 / 4 : NNReal) ≤ 1 := by
    change (3 / 4 : ℝ) ≤ 1
    norm_num
  have symmetry : Real.binEntropy (3 / 4 : ℝ) = Real.binEntropy (1 / 4 : ℝ) := by
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.binEntropy_one_sub]
  have strict : Real.binEntropy (3 / 4 : ℝ) < Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr (by norm_num)
  have positive : 0 < 1 - natsToBits (Real.binEntropy (1 / 4 : ℝ)) := by
    rw [← symmetry]
    exact sub_pos.mpr ((div_lt_one (Real.log_pos (by norm_num))).mpr strict)
  obtain ⟨hD, hI⟩ := constantFalse_distortion_information
  refine ⟨?_, ?_, positive, (fun _ : Bool => PMF.pure false), hD, hD.trans_le (by norm_num), hI⟩
  · simpa using (attainedMinimum (1 / 4) hquarter).2.2
  · simpa [symmetry] using (attainedMinimum (3 / 4) hthree).2.2

end SC07Step02Caller
