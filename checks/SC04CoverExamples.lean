import SC04CoverCount
import SC03PrefixExamples
import LeanInfoTheory.Probability.Iid
import LeanInfoTheory.Shannon.EntropyBounds

/-! Exact covering counts for biased, deterministic and uniform binary sources. -/

namespace ShannonCaseStudy.Checks

private theorem biasedWordCard : Fintype.card (Fin 1 → Bool) = 2 := by simp

/-- Order the two one-bit words with the specified bit first. -/
def biasedWordOrder (first : Bool) : Fin (Fintype.card (Fin 1 → Bool)) ≃ (Fin 1 → Bool) :=
  (finCongr biasedWordCard).trans <| finTwoEquiv.trans <|
    (if first then Bool.involutive_not.toPerm else Equiv.refl Bool).trans
      (Equiv.funUnique (Fin 1) Bool).symm

/-- At threshold two thirds the heavy-first order attains the minimum of one word.
The light-first order crosses at two. Each assertion refers to the same block law. -/
theorem biasedCoverOvershoot :
    let P := biasedOneBitBlock
    let q : Set.Ioo (0 : ℝ) 1 := ⟨2 / 3, by constructor <;> norm_num⟩
    (∀ first : Bool,
      coverMass P (prefixWords (biasedWordOrder first) 0) = 0 ∧
      coverMass P (prefixWords (biasedWordOrder first) 1) = (if first then 3 / 4 else 1 / 4) ∧
      coverMass P (prefixWords (biasedWordOrder first) 2) = 1) ∧
      firstCoverCount P (biasedWordOrder true) q = 1 ∧
      firstCoverCount P (biasedWordOrder false) q = 2 ∧ minCoverCount P q = 1 := by
  let P := biasedOneBitBlock
  let q : Set.Ioo (0 : ℝ) 1 := ⟨2 / 3, by constructor <;> norm_num⟩
  have masses (first : Bool) :
      coverMass P (prefixWords (biasedWordOrder first) 0) = 0 ∧
      coverMass P (prefixWords (biasedWordOrder first) 1) = (if first then 3 / 4 else 1 / 4) ∧
      coverMass P (prefixWords (biasedWordOrder first) 2) = 1 := by
    have hsum (k : ℕ) (hk : k ≤ Fintype.card (Fin 1 → Bool)) :=
      coverMass_prefixWords P (biasedWordOrder first) k hk
    rw [hsum 0 (Nat.zero_le _), hsum 1 (by rw [biasedWordCard]; decide),
      hsum 2 biasedWordCard.ge]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one, Fin.sum_univ_two,
      P, biasedOneBlockPrefixCosts.1]
    cases first
    · change True ∧ (1 / 4 : ℝ) = 1 / 4 ∧ (1 / 4 : ℝ) + 3 / 4 = 1
      norm_num
    · change True ∧ (3 / 4 : ℝ) = 3 / 4 ∧ (3 / 4 : ℝ) + 1 / 4 = 1
      norm_num
  have heavy : firstCoverCount P (biasedWordOrder true) q = 1 := by
    obtain ⟨_, hcross, hbefore⟩ := firstCoverCount_spec P (biasedWordOrder true) q
    have hpos : firstCoverCount P (biasedWordOrder true) q ≠ 0 := by
      intro h
      rw [h, (masses true).1] at hcross
      exact (not_le_of_gt q.property.1) hcross
    by_contra h
    have hlt := hbefore 1 (by omega)
    rw [(masses true).2.1] at hlt
    norm_num [q] at hlt
  have light : firstCoverCount P (biasedWordOrder false) q = 2 := by
    obtain ⟨hle, hcross, _⟩ := firstCoverCount_spec P (biasedWordOrder false) q
    rw [biasedWordCard] at hle
    by_contra h
    have hc : firstCoverCount P (biasedWordOrder false) q = 0 ∨
        firstCoverCount P (biasedWordOrder false) q = 1 := by omega
    rcases hc with h0 | h1
    · rw [h0, (masses false).1] at hcross
      exact (not_le_of_gt q.property.1) hcross
    · rw [h1, (masses false).2.1] at hcross
      norm_num [q] at hcross
  have hmin : minCoverCount P q = 1 := by
    obtain ⟨hpos, _, hleast⟩ := minCoverCount_spec P q
    let high : Fin 1 → Bool := fun _ => true
    have hmass : (P high).toReal = 3 / 4 := biasedOneBlockPrefixCosts.1 high
    have hqual : (q : ℝ) ≤ coverMass P {high} := by
      simp only [coverMass, Finset.sum_singleton, hmass]
      norm_num [q]
    have hone := hleast {high} hqual
    rw [Finset.card_singleton] at hone
    omega
  exact ⟨masses, heavy, light, hmin⟩

/-- A deterministic iid law gives the constant word mass one at every blocklength. -/
theorem pureIidCoverCount {A : Type*} [Fintype A] (a : A) (n : ℕ)
    (q : Set.Ioo (0 : ℝ) 1) : minCoverCount (PMF.iid (PMF.pure a) n) q = 1 := by
  let w : Fin n → A := fun _ => a
  have hp : PMF.iid (PMF.pure a) n = PMF.pure w := PMF.finiteProduct_pure w
  obtain ⟨hpos, _, hleast⟩ := minCoverCount_spec (PMF.iid (PMF.pure a) n) q
  have hmass : (q : ℝ) ≤ coverMass (PMF.iid (PMF.pure a) n) {w} := by
    simpa only [hp, coverMass, Finset.sum_singleton, PMF.pure_apply_self, ENNReal.toReal_one]
      using q.property.2.le
  exact Nat.le_antisymm (by simpa using hleast {w} hmass) hpos

/-- Each length-`n` word has one of the `2^n` equal shares of the fair-bit mass. -/
theorem fairBitWordMass (n : ℕ) (w : Fin n → Bool) :
    (PMF.iid (PMF.uniformOfFintype Bool) n w).toReal = 1 / (2 : ℝ)^n := by
  change (PMF.finiteProduct (fun _ : Fin n => PMF.uniformOfFintype Bool) w).toReal = _
  simp [PMF.finiteProduct_apply, PMF.uniformOfFintype_apply, one_div]

/-- The inclusive mass threshold rounds the required number of fair-bit words upward. -/
theorem fairBitIidCoverCount (n : ℕ) (q : Set.Ioo (0 : ℝ) 1) :
    minCoverCount (PMF.iid (PMF.uniformOfFintype Bool) n) q = ⌈(q : ℝ) * (2 : ℝ)^n⌉₊ := by
  let P := PMF.iid (PMF.uniformOfFintype Bool) n
  let k := ⌈(q : ℝ) * (2 : ℝ)^n⌉₊
  have hqual (S : Finset (Fin n → Bool)) : (q : ℝ) ≤ coverMass P S ↔ k ≤ S.card := by
    have hmass : coverMass P S = (S.card : ℝ) / (2 : ℝ)^n := by
      simp [P, coverMass, fairBitWordMass, div_eq_mul_inv]
    rw [hmass, le_div_iff₀ (by positivity), Nat.ceil_le]
  have hk : k ≤ Fintype.card (Fin n → Bool) := by
    apply Nat.ceil_le.mpr
    simpa using mul_le_mul_of_nonneg_right q.property.2.le (by positivity : 0 ≤ (2 : ℝ)^n)
  obtain ⟨e, he⟩ := exists_massOrder P
  have hprefix := (prefixMass_max P e he k hk).1
  obtain ⟨_, ⟨T, hT, hmass⟩, hleast⟩ := minCoverCount_spec P q
  apply Nat.le_antisymm
  · exact (hleast _ ((hqual _).2 hprefix.ge)).trans_eq hprefix
  · exact ((hqual T).1 hmass).trans_eq hT

end ShannonCaseStudy.Checks
