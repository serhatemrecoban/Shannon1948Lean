import LeanInfoTheory.Shannon.SemanticBridge.Convexity
import LeanInfoTheory.Shannon.EntropyBounds
import LeanInfoTheory.Shannon.Units

/-! Shannon's Figure 12a in §16 (corrected p. 27, July p. 417).
On each side of the figure, indices 0 through 3 run from top to bottom.
The two edges from the bottom input reach outputs 3 and 0. -/

namespace ShannonCaseStudy.Figure12a

open LeanInfoTheory.Shannon
open scoped BigOperators ENNReal

private theorem sum_on_row {M : Type*} [AddCommMonoid M] (x : Fin 4) (a : M) :
    (∑ y : Fin 4, if y = x ∨ y = x + 1 then a else 0) = a + a := by
  fin_cases x <;> simp +decide [Fin.sum_univ_four]

/-- Each input splits its mass equally between its horizontal and cyclic successor edges. -/
noncomputable def channel (x : Fin 4) : PMF (Fin 4) :=
  PMF.ofFintype (fun y => if y = x ∨ y = x + 1 then (2 : ℝ≥0∞)⁻¹ else 0)
    ((sum_on_row x _).trans ENNReal.inv_two_add_inv_two)

/-- All four output probabilities of any row, including the two absent edges. -/
theorem channel_apply (x y : Fin 4) :
    channel x y = if y = x ∨ y = x + 1 then (2 : ℝ≥0∞)⁻¹ else 0 := rfl

/-- Every row has total mass one. -/
theorem row_sum (x : Fin 4) : (∑ y, channel x y) = (1 : ℝ≥0∞) := by
  simpa only [tsum_fintype] using (channel x).tsum_coe

/-- Each row has entropy `log 2` in nats. -/
theorem row_entropy (x : Fin 4) : entropy (channel x) = Real.log 2 := by
  have halfEntropy : Real.negMulLog ((2 : ℝ≥0∞)⁻¹).toReal = Real.log 2 / 2 := by
    rw [ENNReal.toReal_inv, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      Real.negMulLog, Real.log_inv]
    ring
  rw [entropy_eq_sum]
  calc
    _ = ∑ y : Fin 4, if y = x ∨ y = x + 1 then Real.log 2 / 2 else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y = x ∨ y = x + 1
      · simpa only [channel_apply, if_pos hy] using halfEntropy
      · simp [channel_apply, hy]
    _ = Real.log 2 / 2 + Real.log 2 / 2 := sum_on_row x _
    _ = Real.log 2 := by ring

/-- For every prior the channel subtracts exactly one bit's worth of row entropy, in nats. -/
theorem mutualInfo_eq_outputEntropy_sub_log_two (p : PMF (Fin 4)) :
    mutualInfo (PMF.channelJoint p channel) = entropy (p.bind channel) - Real.log 2 := by
  rw [mutualInfo_channelJoint_eq_entropy_bind_sub_sum]
  simp_rw [row_entropy]
  rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Swapping the input-output joint puts the unknown output first. Inputs of mass zero
contribute zero to the weighted row entropy. -/
theorem condEntropyBits (p : PMF (Fin 4)) :
    natsToBits (condEntropy ((PMF.channelJoint p channel).map Prod.swap)) = 1 := by
  have h := mutualInfo_eq_outputEntropy_sub_log_two p
  rw [mutualInfo_eq_entropy_sndMarginal_sub_condEntropy_swap, sndMarginal,
    PMF.channelJoint_map_snd] at h
  have hcond : condEntropy ((PMF.channelJoint p channel).map Prod.swap) = Real.log 2 := by
    linarith
  rw [hcond]
  exact div_self log_two_pos.ne'

private theorem outputEntropy_le (p : PMF (Fin 4)) :
    entropy (p.bind channel) ≤ 2 * Real.log 2 := by
  have logFour := Real.log_pow (2 : ℝ) 2
  norm_num at logFour
  simpa only [Fintype.card_fin, Nat.cast_ofNat, logFour] using entropy_le_log_card (p.bind channel)

/-- A four-symbol output carries at most two bits of entropy per channel use. -/
theorem outputEntropyBits_le (p : PMF (Fin 4)) :
    natsToBits (entropy (p.bind channel)) ≤ 2 :=
  (div_le_iff₀ log_two_pos).2 (outputEntropy_le p)

/-- The one-use mutual information is at most `log 2` nats. -/
theorem mutualInfo_le_log_two (p : PMF (Fin 4)) :
    mutualInfo (PMF.channelJoint p channel) ≤ Real.log 2 := by
  rw [mutualInfo_eq_outputEntropy_sub_log_two]
  linarith [outputEntropy_le p]

/-- Every input prior gives at most one bit of mutual information per channel use. -/
theorem mutualInfoBits_le (p : PMF (Fin 4)) :
    natsToBits (mutualInfo (PMF.channelJoint p channel)) ≤ 1 :=
  (div_le_iff₀ log_two_pos).2 (by simpa only [one_mul] using mutualInfo_le_log_two p)

end ShannonCaseStudy.Figure12a
