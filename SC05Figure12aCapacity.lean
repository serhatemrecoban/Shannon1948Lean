import SC05Figure12aChannel
import LeanInfoTheory.Shannon.ChannelCapacity

/-! Shannon's Figure 12a has one bit of capacity per channel use.
Section 16 (corrected p. 27, July p. 417) gives the uniform input and identifies
the first and third symbols as another choice. Giving those two inputs equal
mass makes the four outputs equiprobable. -/

namespace ShannonCaseStudy.Figure12a

open LeanInfoTheory.Shannon
open scoped BigOperators ENNReal

local notation "uniformFour" => PMF.uniformOfFintype (Fin 4)

/-- Equal mass on the first and third inputs in the top-to-bottom figure order. -/
noncomputable def firstThird : PMF (Fin 4) :=
  PMF.ofFintype (fun x => if x = 0 ∨ x = 2 then (2 : ℝ≥0∞)⁻¹ else 0) (by
    simpa +decide [Fin.sum_univ_four] using ENNReal.inv_two_add_inv_two)

/-- The input masses are one half, zero, one half and zero, respectively. -/
theorem firstThird_apply (x : Fin 4) :
    firstThird x = if x = 0 ∨ x = 2 then (2 : ℝ≥0∞)⁻¹ else 0 := rfl

/-- Each output receives half of the mass from each of two equiprobable inputs. -/
theorem uniform_output : (PMF.uniformOfFintype (Fin 4)).bind channel = uniformFour := by
  apply PMF.ext
  intro y
  rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_four]
  fin_cases y <;> simp +decide [PMF.uniformOfFintype_apply, channel_apply,
    ← mul_add, ENNReal.inv_two_add_inv_two]

/-- Each output receives half the mass of exactly one of the two active inputs. -/
theorem firstThird_output : firstThird.bind channel = uniformFour := by
  have quarter : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
    calc
      _ = ((2 : ℝ≥0∞) * 2)⁻¹ := (ENNReal.mul_inv (by norm_num) (by norm_num)).symm
      _ = _ := by norm_num
  apply PMF.ext
  intro y
  rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_four]
  fin_cases y <;> simp +decide [firstThird_apply, channel_apply,
    PMF.uniformOfFintype_apply, quarter]

private theorem information_of_uniform_output (p : PMF (Fin 4)) (hout : p.bind channel = uniformFour) :
    mutualInfo (PMF.channelJoint p channel) = Real.log 2 := by
  rw [mutualInfo_eq_outputEntropy_sub_log_two, hout, entropy_uniformOfFintype,
    Fintype.card_fin, Nat.cast_ofNat]
  have logFour := Real.log_pow (2 : ℝ) 2
  norm_num at logFour
  linarith

private theorem uniform_information :
    mutualInfo (PMF.channelJoint uniformFour channel) = Real.log 2 :=
  information_of_uniform_output _ uniform_output

private theorem firstThird_information :
    mutualInfo (PMF.channelJoint firstThird channel) = Real.log 2 :=
  information_of_uniform_output _ firstThird_output

/-- The supremum over all input PMFs is exactly `log 2` nats per use. -/
theorem capacity_nats : channelCapacity channel = Real.log 2 := by
  apply le_antisymm ((channelCapacity_le_iff channel _).2 mutualInfo_le_log_two)
  rw [← uniform_information]
  exact mutualInfo_channelJoint_le_channelCapacity uniformFour channel

/-- Figure 12a has capacity one bit per channel use. -/
theorem capacity_bits : natsToBits (channelCapacity channel) = 1 := by
  rw [capacity_nats]
  exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- The uniform input attains capacity at one bit per channel use. -/
theorem uniform_attains :
    mutualInfo (PMF.channelJoint uniformFour channel) = channelCapacity channel ∧
    natsToBits (mutualInfo (PMF.channelJoint uniformFour channel)) = 1 := by
  rw [uniform_information, ← capacity_nats]
  exact ⟨rfl, capacity_bits⟩

/-- The equal first-and-third mixture attains the same one bit per channel use. -/
theorem firstThird_attains :
    mutualInfo (PMF.channelJoint firstThird channel) = channelCapacity channel ∧
    natsToBits (mutualInfo (PMF.channelJoint firstThird channel)) = 1 := by
  rw [firstThird_information, ← capacity_nats]
  exact ⟨rfl, capacity_bits⟩

end ShannonCaseStudy.Figure12a
