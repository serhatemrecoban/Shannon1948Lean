import SC08PrefixError
import SC08EndpointRates
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Lattice

/-! # Symbol-error achievability at channel capacity

In the finite iid and memoryless specialization of Shannon's Theorem 11,
one deterministic family makes the expected fraction of incorrect symbols
tend to zero even when source entropy equals channel capacity.
-/

namespace ShannonCaseStudy.Theorem11

open LeanInfoTheory.Shannon Filter
open scoped Topology

universe u v w

variable {S : Type u} {X : Type v} {Y : Type w}
variable [Fintype S] [Fintype X] [Nonempty X] [Fintype Y]

omit [Fintype X] [Nonempty X] in
private theorem pureSymbolError (s : S) (W : X → PMF Y) (n : ℕ)
    (e : (Fin n → S) → (Fin n → X)) :
    expectedSymbolErrorFraction (PMF.pure s) W n e (fun _ _ => s) = 0 := by
  classical
  have hlaw : PMF.iid (PMF.pure s) n = PMF.pure (fun _ : Fin n => s) :=
    PMF.finiteProduct_pure _
  unfold expectedSymbolErrorFraction
  apply Finset.sum_eq_zero
  rintro ⟨word, y⟩ _
  by_cases hw : word = fun _ : Fin n => s
  · simp [hw]
  · simp [PMF.channelJoint_apply, hlaw, PMF.pure_apply, hw]

/-- At equality, one deterministic code family makes the expected symbol-error
fraction tend to zero, with one channel use per source symbol. -/
theorem exists_codes_tendsto_symbol_error_of_eq (p : PMF S) (W : X → PMF Y)
    (h : entropy p = channelCapacity W) :
    ∃ (E : ∀ n : ℕ, (Fin n → S) → (Fin n → X)) (D : ∀ n : ℕ, (Fin n → Y) → (Fin n → S)),
      Tendsto (fun n => expectedSymbolErrorFraction p W n (E n) (D n)) atTop (𝓝 0) := by
  classical
  by_cases hz : entropy p = 0
  · obtain ⟨s, rfl⟩ := (entropy_eq_zero_iff p).1 hz
    refine ⟨fun _ _ _ => Classical.arbitrary X, fun _ _ _ => s, ?_⟩
    simpa only [pureSymbolError] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  have hpos := lt_of_le_of_ne (entropy_nonneg p) (Ne.symm hz)
  let : Nonempty S := ⟨p.support_nonempty.choose⟩
  -- Pick the minimizer independently of the tolerance used to bound its error.
  let Code (n : ℕ) := ((Fin n → S) → (Fin n → X)) × ((Fin n → Y) → (Fin n → S))
  let loss (n : ℕ) (c : Code n) := expectedSymbolErrorFraction p W n c.1 c.2
  have best (n : ℕ) : ∃ c : Code n, ∀ d, loss n c ≤ loss n d :=
    Finite.exists_min (loss n)
  choose c hc using best
  refine ⟨fun n => (c n).1, fun n => (c n).2, ?_⟩
  apply tendsto_order.2
  constructor
  · intro t ht
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact ht.trans_le (expectedSymbolErrorFraction_bounds p W n _ _ hn).1
  · intro t ht
    obtain ⟨ρ, hρlow, hρone⟩ := exists_between (show max 0 (1-t) < (1 : ℝ) by
      exact max_lt (by norm_num) (by linarith))
    have hρ : 0 < ρ := (le_max_left _ _).trans_lt hρlow
    have hgap : 1 - ρ < t := by
      have := (le_max_right _ _).trans_lt hρlow
      linarith
    obtain ⟨K, hK, a, b, hSource, hChannel⟩ := exists_prefix_code_families p W ρ hρ hρone hpos h
    have hratio : Tendsto (fun n : ℕ => (⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 ρ) :=
      (tendsto_nat_floor_mul_div_atTop hρ.le).comp tendsto_natCast_atTop_atTop
    have boundLimit := (((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).add hSource).add hChannel
    have near := boundLimit.eventually (gt_mem_nhds (show 1 - ρ + 0 + 0 < t by simpa using hgap))
    filter_upwards [near, eventually_gt_atTop (0 : ℕ)] with n hlt hn
    have hm : ⌊ρ * (n : ℝ)⌋₊ ≤ n := by
      calc
        _ ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_mono (by
          simpa using mul_le_mul_of_nonneg_right hρone.le (Nat.cast_nonneg n : 0 ≤ (n : ℝ)))
        _ = n := Nat.floor_natCast n
    obtain ⟨e, d, hed⟩ := exists_prefix_codes_le p W hm hn (hK n) (a n) (b n)
    exact ((hc n (e, d)).trans hed).trans_lt hlt

/-- At or below capacity the expected symbol-error fraction can be made to
tend to zero over all block lengths. -/
theorem exists_codes_tendsto_symbol_error_of_le (p : PMF S) (W : X → PMF Y)
    (h : entropy p ≤ channelCapacity W) :
    ∃ (E : ∀ n : ℕ, (Fin n → S) → (Fin n → X)) (D : ∀ n : ℕ, (Fin n → Y) → (Fin n → S)),
      Tendsto (fun n => expectedSymbolErrorFraction p W n (E n) (D n)) atTop (𝓝 0) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · obtain ⟨e, d, _, hSym⟩ := exists_codes_tendsto_block_and_symbol_error p W hlt
    exact ⟨e, d, hSym⟩
  · exact exists_codes_tendsto_symbol_error_of_eq p W heq

end ShannonCaseStudy.Theorem11
