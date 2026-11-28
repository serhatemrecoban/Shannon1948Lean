import SC05Figure12aChecks

open LeanInfoTheory.Shannon ShannonCaseStudy.Figure12a ShannonCaseStudy.Checks
open scoped ENNReal

local notation "U" => PMF.uniformOfFintype (Fin 4)
local notation "h" => (2 : ℝ≥0∞)⁻¹
local notation "q" => (4 : ℝ≥0∞)⁻¹

example (x : Fin 4) : firstThird x = if x = 0 ∨ x = 2 then h else 0 :=
  firstThird_apply x

-- Both induced laws are the same four-symbol uniform PMF.
example : (PMF.uniformOfFintype (Fin 4)).bind channel = U ∧ firstThird.bind channel = U :=
  ⟨uniform_output, firstThird_output⟩

example : channelCapacity channel = Real.log 2 := capacity_nats
example : channelCapacity channel / Real.log 2 = 1 := capacity_bits

example :
    (mutualInfo (PMF.channelJoint U channel) = channelCapacity channel ∧
      natsToBits (mutualInfo (PMF.channelJoint U channel)) = 1) ∧
    (mutualInfo (PMF.channelJoint firstThird channel) = channelCapacity channel ∧
      natsToBits (mutualInfo (PMF.channelJoint firstThird channel)) = 1) :=
  ⟨uniform_attains, firstThird_attains⟩

-- The adjacent pair transmits strictly less than the capacity.
example : ∃ p : PMF (Fin 4),
    (fun x => p x) = ![h,h,0,0] ∧
    (fun y => (p.bind channel) y) = ![q,h,q,0] ∧
    natsToBits (entropy (p.bind channel)) = (3 : ℝ) / 2 ∧
    natsToBits (mutualInfo (PMF.channelJoint p channel)) < natsToBits (channelCapacity channel) := by
  obtain ⟨p, hp, hout, hEntropy, hMI⟩ := figure12aAdjacentInputs
  refine ⟨p, hp, hout, hEntropy, ?_⟩
  rw [hMI, capacity_bits]
  norm_num
