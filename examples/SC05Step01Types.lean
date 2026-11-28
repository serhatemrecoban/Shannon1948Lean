import SC05Figure12aChecks

open LeanInfoTheory.Shannon ShannonCaseStudy.Figure12a ShannonCaseStudy.Checks
open scoped BigOperators ENNReal

local notation "halfMass" => (2 : ℝ≥0∞)⁻¹

-- Check both the general atom law and the independently written matrix from the picture.
example (x y : Fin 4) :
    channel x y = if y = x ∨ y = x + 1 then halfMass else 0 :=
  channel_apply x y

example (x : Fin 4) : (∑ y, channel x y) = (1 : ℝ≥0∞) := row_sum x
example (x : Fin 4) : entropy (channel x) = Real.log 2 := row_entropy x

example :
    (fun (x y : Fin 4) => channel x y) =
      (![![halfMass, halfMass, 0, 0], ![0, halfMass, halfMass, 0],
         ![0, 0, halfMass, halfMass], ![halfMass, 0, 0, halfMass]] :
        Fin 4 → Fin 4 → ℝ≥0∞) :=
  figure12aMatrix

-- Specialize the permanent point-mass check to the top output and both conditioning directions.
example :
    let p := PMF.pure (3 : Fin 4)
    let J := PMF.channelJoint p channel
    (p.bind channel) 0 = halfMass ∧ natsToBits (condEntropy (J.map Prod.swap)) = 1 ∧
      natsToBits (condEntropy J) = 0 ∧ natsToBits (mutualInfo J) = 0 := by
  obtain ⟨hrow, hforward, hreverse, hMI⟩ := figure12aBottomInput
  exact ⟨congrFun hrow (0 : Fin 4), hforward, hreverse, hMI⟩

example (p : PMF (Fin 4)) :
    natsToBits (condEntropy ((PMF.channelJoint p channel).map Prod.swap)) = 1 ∧
      natsToBits (entropy (p.bind channel)) ≤ 2 ∧
      mutualInfo (PMF.channelJoint p channel) ≤ Real.log 2 ∧
      natsToBits (mutualInfo (PMF.channelJoint p channel)) ≤ 1 :=
  ⟨condEntropyBits p, outputEntropyBits_le p, mutualInfo_le_log_two p, mutualInfoBits_le p⟩

-- Divide the nats identity by log 2 to recover Shannon's exact bit difference for any prior.
example (p : PMF (Fin 4)) :
    natsToBits (mutualInfo (PMF.channelJoint p channel)) =
      natsToBits (entropy (p.bind channel)) - 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  change mutualInfo (PMF.channelJoint p channel) / Real.log 2 =
    entropy (p.bind channel) / Real.log 2 - 1
  rw [mutualInfo_eq_outputEntropy_sub_log_two, sub_div, div_self hlog]
