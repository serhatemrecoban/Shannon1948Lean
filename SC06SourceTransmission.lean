import LeanInfoTheory.Shannon.SourceChannelSeparation
import Mathlib.InformationTheory.Hamming

/-! # Strict-rate source transmission in Shannon's Theorem 11

One source symbol and one channel use occupy each slot. Below capacity, the
released iid source–channel theorem supplies a family with vanishing block
error. Counting mismatched coordinates gives an expected error frequency for
the same family and the same source/output law.
-/

namespace ShannonCaseStudy.Theorem11

open LeanInfoTheory.Shannon Filter
open scoped BigOperators

universe u v w

variable {S : Type u} {X : Type v} {Y : Type w} [Fintype S] [Fintype Y]

/-- Expected fraction of source coordinates decoded incorrectly. At length
zero the empty block contributes zero by total real division. -/
noncomputable def expectedSymbolErrorFraction (p : PMF S) (W : X → PMF Y) (n : ℕ)
    (e : (Fin n → S) → (Fin n → X)) (d : (Fin n → Y) → (Fin n → S)) : ℝ := by
  classical
  let J := PMF.channelJoint (PMF.iid p n) (fun s => PMF.memorylessChannel W n (e s))
  exact ∑ z : (Fin n → S) × (Fin n → Y),
    (J z).toReal * ((hammingDist z.1 (d z.2) : ℝ) / (n : ℝ))

/-- For each positive blocklength, the expected fraction of wrong symbols
lies between zero and the probability that the decoded block is wrong. -/
theorem expectedSymbolErrorFraction_bounds (p : PMF S) (W : X → PMF Y) (n : ℕ)
    (e : (Fin n → S) → (Fin n → X)) (d : (Fin n → Y) → (Fin n → S)) (hn : 0 < n) :
    0 ≤ expectedSymbolErrorFraction p W n e d ∧
      expectedSymbolErrorFraction p W n e d ≤ sourceChannelErrorProbability p W n e d := by
  classical
  let J := PMF.channelJoint (PMF.iid p n) (fun s => PMF.memorylessChannel W n (e s))
  delta expectedSymbolErrorFraction sourceChannelErrorProbability
  rw [decodingErrorProbability_eq_sum]
  constructor
  · exact Finset.sum_nonneg fun z _ => mul_nonneg (J.toReal_nonneg z)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · apply Finset.sum_le_sum
    intro z _
    by_cases correct : d z.2 = z.1
    · simp [correct]
    · rw [if_pos correct]
      apply mul_le_of_le_one_right (J.toReal_nonneg z)
      apply (div_le_one (Nat.cast_pos.mpr hn)).2
      exact Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using
        (hammingDist_le_card_fintype (x := z.1) (y := d z.2)))

/-- A length-zero source word is recovered by every decoder, and its expected
symbol-error fraction is zero. -/
theorem errors_at_zero (p : PMF S) (W : X → PMF Y)
    (e : (Fin 0 → S) → (Fin 0 → X)) (d : (Fin 0 → Y) → (Fin 0 → S)) :
    sourceChannelErrorProbability p W 0 e d = 0 ∧
      expectedSymbolErrorFraction p W 0 e d = 0 := by
  classical
  constructor
  · delta sourceChannelErrorProbability
    rw [decodingErrorProbability_eq_sum]
    exact Finset.sum_eq_zero fun z _ => if_neg fun h => h (Subsingleton.elim (d z.2) z.1)
  · simp [expectedSymbolErrorFraction]

/-- At strict rate, one deterministic family has vanishing block error and
vanishing expected symbol-error fraction as the blocklength tends to infinity. -/
theorem exists_codes_tendsto_block_and_symbol_error [Fintype X] [Nonempty X]
    (p : PMF S) (W : X → PMF Y) (h : entropy p < channelCapacity W) :
    ∃ (E : ∀ n : ℕ, (Fin n → S) → (Fin n → X)) (D : ∀ n : ℕ, (Fin n → Y) → (Fin n → S)),
      Tendsto (fun n => sourceChannelErrorProbability p W n (E n) (D n)) atTop (nhds 0) ∧
      Tendsto (fun n => expectedSymbolErrorFraction p W n (E n) (D n)) atTop (nhds 0) := by
  obtain ⟨E, D, hBlock⟩ := exists_sourceChannelCode_tendsto_errorProbability_zero p W h
  refine ⟨E, D, hBlock, ?_⟩
  have bounds := (eventually_gt_atTop (0 : ℕ)).mono fun n hn =>
    expectedSymbolErrorFraction_bounds p W n (E n) (D n) hn
  exact squeeze_zero' (bounds.mono fun _ hpair => hpair.1)
    (bounds.mono fun _ hpair => hpair.2) hBlock

end ShannonCaseStudy.Theorem11
