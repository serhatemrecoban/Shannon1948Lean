import SC03PrefixEstimate

open LeanInfoTheory.Shannon
open scoped BigOperators

universe u

#check (@ShannonCaseStudy.roundedPrefixLengthPerSymbol :
  ∀ {A : Type u} [Fintype A] (n : ℕ), 0 < n → ∀ P : PMF (Fin n → A),
    ∃ c : ↥P.supportFinset → List Bool, IsBinaryPrefixCode c ∧
      (∀ w, (c w).length = ⌈-Real.logb 2 (P w.val).toReal⌉₊) ∧
      natsToBits (entropy P) / (n : ℝ) ≤ expectedCodewordLength P c / (n : ℝ) ∧
      expectedCodewordLength P c / (n : ℝ) <
        natsToBits (entropy P) / (n : ℝ) + 1 / (n : ℝ))

-- Identify the very same encoder's mean with Shannon's weighted sum per symbol.
example {A : Type u} [Fintype A] (n : ℕ) (hn : 0 < n) (P : PMF (Fin n → A)) :
    ∃ c : ↥P.supportFinset → List Bool, IsBinaryPrefixCode c ∧
      (∀ w, (c w).length = ⌈-Real.logb 2 (P w.val).toReal⌉₊) ∧
      natsToBits (entropy P) / n ≤ expectedCodewordLength P c / n ∧
      expectedCodewordLength P c / n < natsToBits (entropy P) / n + 1 / (n : ℝ) ∧
      expectedCodewordLength P c / n =
        (1 / (n : ℝ)) * ∑ w : ↥P.supportFinset,
          (P w.val).toReal * (⌈-Real.logb 2 (P w.val).toReal⌉₊ : ℝ) := by
  obtain ⟨c, hc, hlength, hlower, hupper⟩ :=
    ShannonCaseStudy.roundedPrefixLengthPerSymbol n hn P
  refine ⟨c, hc, hlength, hlower, hupper, ?_⟩
  unfold expectedCodewordLength
  simp_rw [hlength]
  ring
