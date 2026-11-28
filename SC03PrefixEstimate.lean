import LeanInfoTheory.Shannon.PrefixCodeLength

namespace ShannonCaseStudy

open LeanInfoTheory.Shannon

universe u

/-- The finite-block estimate in the second proof of Shannon's Theorem 9
(corrected p. 17, July pp. 402–403). For any law on length-`n` words, one
prefix code on its support realizes the rounded binary lengths. Its mean
in bits per source symbol lies within `1 / n` of the block entropy per symbol.
The Kraft construction realizes the lengths without fixing the bit strings. -/
theorem roundedPrefixLengthPerSymbol {A : Type u} [Fintype A]
    (n : ℕ) (hn : 0 < n) (P : PMF (Fin n → A)) :
    ∃ c : ↥P.supportFinset → List Bool, IsBinaryPrefixCode c ∧
      (∀ w, (c w).length = ⌈-Real.logb 2 (P w.val).toReal⌉₊) ∧
      natsToBits (entropy P) / (n : ℝ) ≤ expectedCodewordLength P c / (n : ℝ) ∧
      expectedCodewordLength P c / (n : ℝ) <
        natsToBits (entropy P) / (n : ℝ) + 1 / (n : ℝ) := by
  obtain ⟨c, hc, hlength, hupper⟩ := exists_isBinaryPrefixCode_length_eq_ceil P
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨c, hc, hlength, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (natsToBits_entropy_le_expectedCodewordLength P hc) hnReal.le
  · simpa only [add_div] using div_lt_div_of_pos_right hupper hnReal

/-- A minimizing binary prefix code attains the per-symbol bounds for an
arbitrary block law. Its upper bound follows by comparison with the code
realizing Shannon's rounded lengths. -/
theorem optimalPrefixLengthPerSymbol {A : Type u} [Fintype A]
    (n : ℕ) (hn : 0 < n) (P : PMF (Fin n → A)) :
    (∃ d : ↥P.supportFinset → List Bool, IsBinaryPrefixCode d ∧
      expectedCodewordLength P d = optimalPrefixLength P) ∧
    natsToBits (entropy P) / (n : ℝ) ≤ optimalPrefixLength P / (n : ℝ) ∧
    optimalPrefixLength P / (n : ℝ) <
      natsToBits (entropy P) / (n : ℝ) + 1 / (n : ℝ) := by
  have hleast := isLeast_optimalPrefixLength P
  obtain ⟨d, hd, hcost⟩ := hleast.1
  obtain ⟨c, hc, _, _, hupper⟩ := roundedPrefixLengthPerSymbol n hn P
  have hnReal : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  refine ⟨⟨d, hd, hcost⟩, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right
      ((natsToBits_entropy_le_expectedCodewordLength P hd).trans_eq hcost) hnReal
  · exact (div_le_div_of_nonneg_right (hleast.2 ⟨c, hc, rfl⟩) hnReal).trans_lt hupper

end ShannonCaseStudy
