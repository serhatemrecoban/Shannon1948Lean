import SC06SourceTransmission
import LeanInfoTheory.Shannon.SourceChannelConverse
import LeanInfoTheory.Shannon.StandardChannelCapacity
import SC01ChannelConsumer
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Two binary source–channel experiments for Theorem 11

A fair source exceeds the capacity of a constant channel. On a noiseless
channel, a decoder that flips one bit exhibits the difference between block
error and expected symbol-error fraction.
-/

namespace ShannonCaseStudy.Checks.Theorem11

open LeanInfoTheory.Shannon ShannonCaseStudy.Theorem11 Filter
open scoped BigOperators

/-- No deterministic family recovers fair source blocks with vanishing block
error across a channel whose output is always false. -/
theorem fairBit_constant_no_vanishing_block_error
    (E D : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool)) :
    ¬ Tendsto (fun n => sourceChannelErrorProbability (PMF.uniformOfFintype Bool)
      (fun _ : Bool => PMF.pure false) n (E n) (D n)) atTop (nhds 0) := by
  intro hBlock
  have hRate := entropy_le_channelCapacity_of_tendsto_sourceChannelErrorProbability
    (PMF.uniformOfFintype Bool) (fun _ : Bool => PMF.pure false) E D hBlock
  rw [entropy_uniformOfFintype, Fintype.card_bool, Nat.cast_ofNat, channelCapacity_const] at hRate
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).not_ge hRate

/-- Complement coordinate zero when it exists and copy every other bit. -/
def flipFirst (n : ℕ) (y : Fin n → Bool) (i : Fin n) : Bool :=
  if i.val = 0 then !(y i) else y i

/-- The mismatched coordinates form a singleton for every positive length. -/
theorem flipFirst_hammingDist (n : ℕ) (hn : 0 < n) (s : Fin n → Bool) :
    hammingDist s (flipFirst n s) = 1 := by
  let first : Fin n := ⟨0, hn⟩
  have mismatches : Finset.univ.filter (fun i => s i ≠ flipFirst n s i) = {first} := by
    ext i
    by_cases hi : i.val = 0
    · have heq : i = first := Fin.ext hi
      subst i
      simp [flipFirst, first]
    · have hne : i ≠ first := fun heq => hi (congrArg Fin.val heq)
      simp [flipFirst, hi, hne]
  change (Finset.univ.filter (fun i => s i ≠ flipFirst n s i)).card = 1
  rw [mismatches, Finset.card_singleton]

/-- On the binary identity channel exactly one of the source coordinates
is decoded incorrectly at every positive length. -/
theorem flipFirst_errors (n : ℕ) (hn : 0 < n) :
    expectedSymbolErrorFraction (PMF.uniformOfFintype Bool) binaryIdentityChannel n id
      (flipFirst n) = 1 / (n : ℝ) ∧
    sourceChannelErrorProbability (PMF.uniformOfFintype Bool) binaryIdentityChannel n id
      (flipFirst n) = 1 := by
  classical
  let q := PMF.iid (PMF.uniformOfFintype Bool) n
  let J := PMF.channelJoint q (PMF.memorylessChannel binaryIdentityChannel n)
  have wire : PMF.memorylessChannel binaryIdentityChannel n =
      PMF.deterministicChannel (id : (Fin n → Bool) → (Fin n → Bool)) :=
    PMF.productChannel_deterministicChannel (fun _ : Fin n => (id : Bool → Bool))
  have offDiagonal (s y : Fin n → Bool) (hy : y ≠ s) : J (s, y) = 0 := by
    change PMF.channelJoint q (PMF.memorylessChannel binaryIdentityChannel n) (s, y) = 0
    rw [PMF.channelJoint_apply, wire]
    change q s * (PMF.pure s) y = 0
    simp [PMF.pure_apply, hy]
  constructor
  · delta expectedSymbolErrorFraction
    calc
      _ = ∑ z, (J z).toReal * (1 / (n : ℝ)) := by
        apply Finset.sum_congr rfl
        rintro ⟨s, y⟩ _
        by_cases hy : y = s
        · subst y
          have hd (dec : ∀ _ : Fin n, DecidableEq Bool) :
              @hammingDist (Fin n) (fun _ => Bool) _ dec s (flipFirst n s) = 1 := by
            rw [Subsingleton.elim dec (fun _ => (inferInstance : DecidableEq Bool))]
            exact flipFirst_hammingDist n hn s
          rw [hd, Nat.cast_one]
          rfl
        · change (J (s, y)).toReal * _ = (J (s, y)).toReal * _
          simp [offDiagonal s y hy]
      _ = _ := by rw [← Finset.sum_mul, J.sum_toReal, one_mul]
  · change decodingErrorProbability J (flipFirst n) = 1
    rw [decodingErrorProbability_eq_sum, ← J.sum_toReal]
    apply Finset.sum_congr rfl
    rintro ⟨s, y⟩ _
    by_cases hy : y = s
    · subst y
      apply if_pos
      intro heq
      have hd := flipFirst_hammingDist n hn s
      simp [heq] at hd
    · simp [offDiagonal s y hy]

/-- The expected fraction tends to zero while the block error tends to one
for the same family. -/
theorem flipFirst_limits :
    Tendsto (fun n => expectedSymbolErrorFraction (PMF.uniformOfFintype Bool)
      binaryIdentityChannel n id (flipFirst n)) atTop (nhds 0) ∧
    Tendsto (fun n => sourceChannelErrorProbability (PMF.uniformOfFintype Bool)
      binaryIdentityChannel n id (flipFirst n)) atTop (nhds 1) := by
  constructor
  · apply tendsto_one_div_atTop_nhds_zero_nat.congr'
    exact (eventually_gt_atTop (0 : ℕ)).mono fun n hn => (flipFirst_errors n hn).1.symm
  · apply tendsto_const_nhds.congr'
    exact (eventually_gt_atTop (0 : ℕ)).mono fun n hn => (flipFirst_errors n hn).2.symm

end ShannonCaseStudy.Checks.Theorem11
