import SC08CapacityBoundary
import SC05Figure12aCapacity
import LeanInfoTheory.Shannon.StandardChannelCapacity

open LeanInfoTheory.Shannon ShannonCaseStudy.Theorem11 Filter
open scoped Topology

universe u v w

-- Demand an actual sequence of total maps with the original symbol-error loss.
private abbrev Reliable {S : Type u} {X : Type v} {Y : Type w} [Fintype S] [Fintype Y]
    (p : PMF S) (W : X → PMF Y) :=
  ∃ (E : ∀ n : ℕ, (Fin n → S) → (Fin n → X)) (D : ∀ n : ℕ, (Fin n → Y) → (Fin n → S)),
    Tendsto (fun n => expectedSymbolErrorFraction p W n (E n) (D n)) atTop (𝓝 0)

example {S : Type u} {X : Type v} {Y : Type w} [Fintype S] [Fintype X] [Nonempty X] [Fintype Y]
    (p : PMF S) (W : X → PMF Y) (h : entropy p = channelCapacity W) :
    ∃ (E : ∀ n : ℕ, (Fin n → S) → (Fin n → X)) (D : ∀ n : ℕ, (Fin n → Y) → (Fin n → S)),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, expectedSymbolErrorFraction p W n (E n) (D n) < ε := by
  obtain ⟨E, D, tends⟩ := exists_codes_tendsto_symbol_error_of_eq p W h
  exact ⟨E, D, fun _ hε => tends.eventually (gt_mem_nhds hε)⟩

example {S : Type u} {X : Type v} {Y : Type w} [Fintype S] [Fintype X] [Nonempty X] [Fintype Y]
    (p : PMF S) (W : X → PMF Y) (h : entropy p ≤ channelCapacity W) : Reliable p W := by
  obtain ⟨E, D, tends⟩ := exists_codes_tendsto_symbol_error_of_le p W h
  exact ⟨E, D, tends⟩

-- The pure source and constant channel each have rate zero.
example : Reliable (PMF.pure true) (fun _ : Bool => PMF.pure false) := by
  apply exists_codes_tendsto_symbol_error_of_eq
  rw [channelCapacity_const]
  exact (entropy_eq_zero_iff _).2 ⟨true, rfl⟩

-- A fair bit and Figure 12a both have rate log 2, which is positive.
example : 0 < entropy (PMF.uniformOfFintype Bool) ∧
    Reliable (PMF.uniformOfFintype Bool) ShannonCaseStudy.Figure12a.channel := by
  have he : entropy (PMF.uniformOfFintype Bool) = Real.log 2 := by
    rw [entropy_uniformOfFintype, Fintype.card_bool, Nat.cast_ofNat]
  constructor
  · rw [he]
    exact Real.log_pos (by norm_num)
  · apply exists_codes_tendsto_symbol_error_of_eq
    rw [he, ShannonCaseStudy.Figure12a.capacity_nats]

-- Consume the corollary on the equality branch and on the strict branch.
example : Reliable (PMF.uniformOfFintype Bool) ShannonCaseStudy.Figure12a.channel := by
  apply exists_codes_tendsto_symbol_error_of_le
  apply le_of_eq
  rw [entropy_uniformOfFintype, Fintype.card_bool, Nat.cast_ofNat, ShannonCaseStudy.Figure12a.capacity_nats]

example : Reliable (PMF.pure false) ShannonCaseStudy.Figure12a.channel := by
  have hp : entropy (PMF.pure false) = 0 := (entropy_eq_zero_iff _).2 ⟨false, rfl⟩
  have hs : entropy (PMF.pure false) < channelCapacity ShannonCaseStudy.Figure12a.channel := by
    rw [hp, ShannonCaseStudy.Figure12a.capacity_nats]
    exact Real.log_pos (by norm_num)
  exact exists_codes_tendsto_symbol_error_of_le _ _ hs.le
