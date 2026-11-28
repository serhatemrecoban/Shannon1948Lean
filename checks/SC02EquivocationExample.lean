import SC02Equivocation
import LeanInfoTheory.Shannon.EntropyBounds
import LeanInfoTheory.Shannon.SemanticBridge.Conditional

/-! Shannon's weighted equivocation for finite observations and for a fair bit
sent to a receiver that always observes `false`. -/

namespace ShannonCaseStudy.Checks

open LeanInfoTheory.Shannon
open scoped BigOperators

universe u v w

-- In §6 the weight is the probability of the observation known to the receiver.
example {Ω : Type u} {A : Type v} {B : Type w} [Fintype A] [Fintype B]
    (p : PMF Ω) (X : Ω → A) (Y : Ω → B) :
    let q := p.map (fun ω => (X ω, Y ω))
    condEntropyOf p X Y = ∑ y : B, ((p.map Y) y).toReal * condEntropyFstGivenSnd q y := by
  simpa only [condEntropyOf, sndMarginal_map_pair] using
    condEntropy_eq_sum_sndMarginal_mul_condEntropyFstGivenSnd (p.map fun ω => (X ω, Y ω))

local notation "fairBit" => PMF.uniformOfFintype Bool
local notation "sent" => (id : Bool → Bool)
local notation "received" => Function.const Bool false
local notation "jointLaw" => PMF.map (fun b : Bool => (sent b, received b)) fairBit

private theorem receiverMarginal : sndMarginal jointLaw = PMF.pure false :=
  (sndMarginal_map_pair fairBit sent received).trans (PMF.map_const fairBit false)

/-- Receiving `true` has probability zero, so its weighted contribution vanishes. -/
theorem unusedTrueContribution :
    sndMarginal jointLaw true = 0 ∧
      (sndMarginal jointLaw true).toReal * condEntropyFstGivenSnd jointLaw true = 0 := by
  have h : sndMarginal jointLaw true = 0 := by
    rw [receiverMarginal]
    exact PMF.pure_apply_of_ne _ _ (by decide)
  exact ⟨h, by rw [h, ENNReal.toReal_zero, zero_mul]⟩

-- Only the false fiber contributes to the Boolean weighted sum in nats.
example : condEntropyOf fairBit sent received = condEntropyFstGivenSnd jointLaw false := by
  have h : sndMarginal jointLaw false = 1 := by rw [receiverMarginal, PMF.pure_apply_self]
  change condEntropy jointLaw = _
  rw [condEntropy_eq_sum_sndMarginal_mul_condEntropyFstGivenSnd, Fintype.sum_bool,
    unusedTrueContribution.2, h, ENNReal.toReal_one, one_mul]
  simp

private theorem sentEntropy : entropyOf fairBit sent = Real.log 2 := by
  rw [entropyOf_id, entropy_uniformOfFintype, Fintype.card_bool, Nat.cast_ofNat]

private theorem receivedEntropy : entropyOf fairBit received = 0 := by
  rw [entropyOf, PMF.map_const, entropy_pure]

private theorem logTwoBits : natsToBits (Real.log 2) = 1 :=
  div_self (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

/-- Given the constant observation the sent bit has one bit of uncertainty.
Given the sent bit the observation has zero bits of uncertainty. -/
theorem fairBitConditionalBits :
    natsToBits (condEntropyOf fairBit sent received) = 1 ∧
    natsToBits (condEntropyOf fairBit received sent) = 0 := by
  have hjoint : jointEntropyOf fairBit sent received = entropyOf fairBit sent := by
    rw [entropyOf_id]
    exact entropy_map_injective fairBit (f := fun b : Bool => (b, false))
      (fun _ _ h => congrArg Prod.fst h)
  constructor
  · rw [condEntropyOf_eq, hjoint, receivedEntropy, sub_zero, sentEntropy, logTwoBits]
  · rw [condEntropyOf_eq, jointEntropyOf_swap fairBit sent received, hjoint, sub_self]
    exact zero_div _

-- The first projection counts the zero-bit observation and the one-bit equivocation.
example : natsToBits (jointEntropyOf fairBit sent received) = 1 := by
  rw [(equivocationIdentitiesBits fairBit sent received).1, receivedEntropy, fairBitConditionalBits.1]
  simp [natsToBits, natsToBase]

-- The second projection measures the information reaching the receiver.
example : natsToBits (mutualInfoOf fairBit sent received) = 0 := by
  rw [(equivocationIdentitiesBits fairBit sent received).2, sentEntropy, logTwoBits,
    fairBitConditionalBits.1, sub_self]

end ShannonCaseStudy.Checks
