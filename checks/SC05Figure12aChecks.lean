import SC05Figure12aCapacity
import Mathlib.Data.Fin.VecNotation

/-! Downstream checks of the transition law, entropy and attaining priors in Shannon's Figure 12a. -/

namespace ShannonCaseStudy.Checks

open LeanInfoTheory.Shannon ShannonCaseStudy.Figure12a
open scoped BigOperators ENNReal

local notation "halfMass" => (2 : ℝ≥0∞)⁻¹

/-- Rows are inputs and columns are outputs, both in top-to-bottom figure order. -/
theorem figure12aMatrix :
    (fun (x y : Fin 4) => channel x y) =
      (![![halfMass, halfMass, 0, 0], ![0, halfMass, halfMass, 0],
         ![0, 0, halfMass, halfMass], ![halfMass, 0, 0, halfMass]] :
        Fin 4 → Fin 4 → ℝ≥0∞) := by
  funext x y
  rw [channel_apply]
  fin_cases x <;> fin_cases y <;> rfl

example :
    (∑ y, channel 0 y) = 1 ∧ (∑ y, channel 1 y) = 1 ∧
    (∑ y, channel 2 y) = 1 ∧ (∑ y, channel 3 y) = 1 :=
  ⟨row_sum 0, row_sum 1, row_sum 2, row_sum 3⟩

/-- For a fixed bottom input the output is uncertain by one bit, and the input is known. -/
theorem figure12aBottomInput :
    let p := PMF.pure (3 : Fin 4)
    let J := PMF.channelJoint p channel
    (fun y => (p.bind channel) y) = ![halfMass, 0, 0, halfMass] ∧
      natsToBits (condEntropy (J.map Prod.swap)) = 1 ∧
      natsToBits (condEntropy J) = 0 ∧ natsToBits (mutualInfo J) = 0 := by
  dsimp only
  have hMI : mutualInfo (PMF.channelJoint (PMF.pure (3 : Fin 4)) channel) = 0 := by
    rw [mutualInfo_eq_outputEntropy_sub_log_two, PMF.pure_bind, row_entropy, sub_self]
  have hReverse := mutualInfo_eq_entropy_fstMarginal_sub_condEntropy
    (PMF.channelJoint (PMF.pure (3 : Fin 4)) channel)
  rw [hMI, fstMarginal, PMF.channelJoint_map_fst, entropy_pure, zero_sub] at hReverse
  refine ⟨?_, condEntropyBits _, ?_, ?_⟩
  · rw [PMF.pure_bind]
    exact congrFun figure12aMatrix (3 : Fin 4)
  · have hc : condEntropy (PMF.channelJoint (PMF.pure (3 : Fin 4)) channel) = 0 := by
      linarith only [hReverse]
    rw [hc]
    exact zero_div _
  · rw [hMI]
    exact zero_div _

local notation "quarterMass" => (4 : ℝ≥0∞)⁻¹

private theorem uniformMasses :
    (fun y => PMF.uniformOfFintype (Fin 4) y) =
      ![quarterMass, quarterMass, quarterMass, quarterMass] := by
  funext y
  rw [PMF.uniformOfFintype_apply]
  fin_cases y <;> rfl

-- Uniform input and its output have four quarter-mass atoms.
example :
    let p := PMF.uniformOfFintype (Fin 4)
    (fun x => p x) = ![quarterMass, quarterMass, quarterMass, quarterMass] ∧
      (fun y => (p.bind channel) y) = ![quarterMass, quarterMass, quarterMass, quarterMass] ∧
      mutualInfo (PMF.channelJoint p channel) = channelCapacity channel ∧
      natsToBits (mutualInfo (PMF.channelJoint p channel)) = 1 := by
  dsimp only
  refine ⟨uniformMasses, ?_, uniform_attains⟩
  rw [uniform_output]
  exact uniformMasses

-- Shannon's other attaining prior uses the first and third inputs only.
example :
    (fun x => firstThird x) = ![halfMass, 0, halfMass, 0] ∧
      (fun y => (firstThird.bind channel) y) = ![quarterMass, quarterMass, quarterMass, quarterMass] ∧
      mutualInfo (PMF.channelJoint firstThird channel) = channelCapacity channel ∧
      natsToBits (mutualInfo (PMF.channelJoint firstThird channel)) = 1 := by
  refine ⟨?_, ?_, firstThird_attains⟩
  · funext x
    rw [firstThird_apply]
    fin_cases x <;> rfl
  · rw [firstThird_output]
    exact uniformMasses

/-- Equal weights on the first two inputs give half a bit per use. -/
theorem figure12aAdjacentInputs :
    ∃ p : PMF (Fin 4),
      (fun x => p x) = ![halfMass, halfMass, 0, 0] ∧
      (fun y => (p.bind channel) y) = ![quarterMass, halfMass, quarterMass, 0] ∧
      natsToBits (entropy (p.bind channel)) = (3 : ℝ) / 2 ∧
      natsToBits (mutualInfo (PMF.channelJoint p channel)) = (1 : ℝ) / 2 := by
  -- Row zero is itself the desired law on the four input labels.
  let p := channel 0
  have input : (fun x => p x) = ![halfMass, halfMass, 0, 0] :=
    congrFun figure12aMatrix (0 : Fin 4)
  have quarter : halfMass * halfMass = quarterMass := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have shared : halfMass * halfMass + halfMass * halfMass = halfMass := by
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have output : (fun y => (p.bind channel) y) = ![quarterMass, halfMass, quarterMass, 0] := by
    funext y
    rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_four]
    have cell := fun (i j : Fin 4) => congrFun (congrFun figure12aMatrix i) j
    simp only [congrFun input, cell]
    change halfMass * _ + halfMass * _ + 0 * _ + 0 * _ = _
    rw [zero_mul, zero_mul, add_zero, add_zero]
    fin_cases y
    · change halfMass * halfMass + halfMass * 0 = quarterMass
      simpa only [mul_zero, add_zero] using quarter
    · exact shared
    · change halfMass * 0 + halfMass * halfMass = quarterMass
      simpa only [mul_zero, zero_add] using quarter
    · change halfMass * 0 + halfMass * 0 = 0
      simp
  have logFour : Real.log 4 = 2 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num at h
    exact h
  have entropyNats : entropy (p.bind channel) = 3 / 2 * Real.log 2 := by
    rw [entropy_eq_sum, Fin.sum_univ_four]
    simp only [congrFun output]
    change Real.negMulLog (quarterMass).toReal + Real.negMulLog (halfMass).toReal +
      Real.negMulLog (quarterMass).toReal + Real.negMulLog (0 : ℝ≥0∞).toReal = _
    simp only [ENNReal.toReal_zero, Real.negMulLog_zero, add_zero, ENNReal.toReal_inv]
    simp only [show (4 : ℝ≥0∞).toReal = 4 by norm_num,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.negMulLog, Real.log_inv, logFour]
    ring
  have logTwo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine ⟨p, input, output, ?_, ?_⟩
  · change entropy (p.bind channel) / Real.log 2 = _
    rw [entropyNats]
    exact mul_div_cancel_right₀ _ logTwo
  · change mutualInfo (PMF.channelJoint p channel) / Real.log 2 = _
    rw [mutualInfo_eq_outputEntropy_sub_log_two, entropyNats]
    apply (div_eq_iff logTwo).2
    ring

end ShannonCaseStudy.Checks
