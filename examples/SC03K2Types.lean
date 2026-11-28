import SC03PrefixEstimate
import SC03PrefixExamples

open LeanInfoTheory.Shannon ShannonCaseStudy ShannonCaseStudy.Checks

universe u

#check (@optimalPrefixLengthPerSymbol :
  ∀ {A : Type u} [Fintype A] (n : ℕ), 0 < n → ∀ P : PMF (Fin n → A),
    (∃ d : ↥P.supportFinset → List Bool, IsBinaryPrefixCode d ∧
      expectedCodewordLength P d = optimalPrefixLength P) ∧
    natsToBits (entropy P) / (n : ℝ) ≤ optimalPrefixLength P / (n : ℝ) ∧
    optimalPrefixLength P / (n : ℝ) < natsToBits (entropy P) / (n : ℝ) + 1 / (n : ℝ))

-- Transfer both bounds to the mean of the particular minimizing encoder.
example {A : Type u} [Fintype A] (n : ℕ) (hn : 0 < n) (P : PMF (Fin n → A)) :
    ∃ d : ↥P.supportFinset → List Bool, IsBinaryPrefixCode d ∧
      expectedCodewordLength P d = optimalPrefixLength P ∧
      natsToBits (entropy P) / n ≤ expectedCodewordLength P d / n ∧
      expectedCodewordLength P d / n < natsToBits (entropy P) / n + 1 / (n : ℝ) := by
  obtain ⟨⟨d, hd, hcost⟩, hlower, hupper⟩ := optimalPrefixLengthPerSymbol n hn P
  refine ⟨d, hd, hcost, ?_⟩
  rw [hcost]
  exact ⟨hlower, hupper⟩

example :
    (∀ w : Fin 2 → Bool,
      w ∈ repeatedBit.supportFinset ↔ ∃ b : Bool, (fun _ : Fin 2 => b) = w) ∧
    (∀ b : Bool, (repeatedBit (fun _ : Fin 2 => b)).toReal = 1 / 2) ∧
    ∃ c : ↥repeatedBit.supportFinset → List Bool, IsBinaryPrefixCode c ∧
      (∀ w, (c w).length = 1) ∧ natsToBits (entropy repeatedBit) = 1 ∧
      expectedCodewordLength repeatedBit c = 1 ∧ optimalPrefixLength repeatedBit = 1 ∧
      natsToBits (entropy repeatedBit) / 2 = 1 / 2 ∧
      expectedCodewordLength repeatedBit c / 2 = 1 / 2 ∧
      optimalPrefixLength repeatedBit / 2 = 1 / 2 :=
  repeatedBitPrefixRates

-- Name the two positive-mass words and use the same rounded encoder on both.
example :
    ∃ c : ↥biasedOneBitBlock.supportFinset → List Bool,
      ∃ t f : ↥biasedOneBitBlock.supportFinset,
        t.val = (fun _ : Fin 1 => true) ∧ f.val = (fun _ : Fin 1 => false) ∧
        (biasedOneBitBlock t.val).toReal = 3 / 4 ∧ (biasedOneBitBlock f.val).toReal = 1 / 4 ∧
        IsBinaryPrefixCode c ∧ (c t).length = 1 ∧ (c f).length = 2 ∧
        expectedCodewordLength biasedOneBitBlock c = 5 / 4 ∧
        optimalPrefixLength biasedOneBitBlock = 1 ∧
        optimalPrefixLength biasedOneBitBlock < expectedCodewordLength biasedOneBitBlock c := by
  obtain ⟨hmass, hs, c, hc, hlength, hmean, hopt, hlt⟩ := biasedOneBlockPrefixCosts
  let t : ↥biasedOneBitBlock.supportFinset := ⟨fun _ => true, hs _⟩
  let f : ↥biasedOneBitBlock.supportFinset := ⟨fun _ => false, hs _⟩
  exact ⟨c, t, f, rfl, rfl, hmass t.val, hmass f.val, hc, hlength t, hlength f,
    hmean, hopt, hlt⟩

example {A : Type u} [Fintype A] (n : ℕ) (hn : 0 < n) (w : Fin n → A) :
    let P := PMF.pure w
    (∀ v, v ∈ P.supportFinset ↔ v = w) ∧
      ∃ c : ↥P.supportFinset → List Bool, IsBinaryPrefixCode c ∧ (∀ a, c a = []) ∧
        natsToBits (entropy P) = 0 ∧ expectedCodewordLength P c = 0 ∧
        optimalPrefixLength P = 0 :=
  pureBlockPrefixCosts n hn w
