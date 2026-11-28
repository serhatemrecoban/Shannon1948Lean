import SC04TypicalSequences
import SC04CoverExamples

open ShannonCaseStudy ShannonCaseStudy.Checks LeanInfoTheory.Shannon
open scoped BigOperators

universe u

-- K1. The arbitrary-set bridge identifies the real atom sum with event probability.
example {W : Type u} [Fintype W] (P : PMF W) (S : Finset W) :
    (∑ w ∈ S, (P w).toReal) = (P.toOuterMeasure (S : Set W)).toReal :=
  coverMass_eq_toOuterMeasure P S

-- Use the very same exceptional set for small probability, all impossible
-- words, and the information bound on each remaining word.
example {A : Type u} [Fintype A] (p : PMF A) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∃ B : Finset (Fin n → A),
      ((PMF.iid p n).toOuterMeasure (B : Set (Fin n → A))).toReal < ε ∧
      (∀ w, (PMF.iid p n) w = 0 → w ∈ B) ∧
      ∀ w ∉ B, |(-Real.log ((PMF.iid p n) w).toReal) / n - entropy p| < δ := by
  obtain ⟨N, hN, hB⟩ := iidTwoClasses p ε δ hε hδ
  refine ⟨N, hN, ?_⟩
  intro n hn
  obtain ⟨B, hmass, hgood⟩ := hB n hn
  rw [coverMass_eq_toOuterMeasure] at hmass
  refine ⟨B, hmass, ?_, fun w hw => (hgood w hw).2⟩
  intro w hzero
  by_contra hnot
  exact (hgood w hnot).1.ne' (by simp [hzero])

-- Extract the positive minimum, its attaining set and ordinary probability
-- leastness against every other set of sufficient mass.
example {W : Type u} [Fintype W] (P : PMF W) (q : Set.Ioo (0 : ℝ) 1) :
    0 < minCoverCount P q ∧ ∃ S : Finset W, S.card = minCoverCount P q ∧
      (q : ℝ) ≤ (P.toOuterMeasure (S : Set W)).toReal ∧
      ∀ U : Finset W, (q : ℝ) ≤ (P.toOuterMeasure (U : Set W)).toReal → S.card ≤ U.card := by
  obtain ⟨hpos, ⟨S, hS, hmass⟩, hleast⟩ := minCoverCount_spec P q
  rw [coverMass_eq_toOuterMeasure] at hmass
  refine ⟨hpos, S, hS, hmass, ?_⟩
  intro U hU
  rw [← coverMass_eq_toOuterMeasure] at hU
  exact hS.trans_le (hleast U hU)

-- K4. Read the crossing and every strict earlier inequality as a sum over
-- the ranks themselves. This accepts an arbitrary enumeration.
example {W : Type u} [Fintype W] (P : PMF W) (e : Fin (Fintype.card W) ≃ W)
    (q : Set.Ioo (0 : ℝ) 1) :
    let k := firstCoverCount P e q
    ∃ hk : k ≤ Fintype.card W,
      (q : ℝ) ≤ (∑ i : Fin k, (P (e (Fin.castLE hk i))).toReal) ∧
      ∀ j : ℕ, ∀ hj : j < k,
        (∑ i : Fin j, (P (e (Fin.castLE (hj.le.trans hk) i))).toReal) < (q : ℝ) := by
  obtain ⟨hk, hcross, hbefore⟩ := firstCoverCount_spec P e q
  rw [coverMass_prefixWords P e _ hk] at hcross
  refine ⟨hk, hcross, ?_⟩
  intro j hj
  rw [← coverMass_prefixWords P e j (hj.le.trans hk)]
  exact hbefore j hj

-- The empty and full prefixes have mass zero and one in any enumeration.
example {W : Type u} [Fintype W] (P : PMF W) (e : Fin (Fintype.card W) ≃ W) :
    coverMass P (prefixWords e 0) = 0 ∧ coverMass P (prefixWords e (Fintype.card W)) = 1 := by
  constructor
  · rw [coverMass_prefixWords P e 0 (Nat.zero_le _)]
    simp
  · rw [coverMass_prefixWords P e (Fintype.card W) le_rfl]
    exact (e.sum_comp (fun w => (P w).toReal)).trans P.sum_toReal

-- For an arbitrary law obtain a descending order and use it at a supplied budget.
example {W : Type u} [Fintype W] (P : PMF W) (k : ℕ) (hk : k ≤ Fintype.card W) :
    ∃ e : Fin (Fintype.card W) ≃ W, Antitone (fun i => (P (e i)).toReal) ∧
      (prefixWords e k).card = k ∧
      ∀ S : Finset W, S.card = k → coverMass P S ≤ coverMass P (prefixWords e k) := by
  obtain ⟨e, he⟩ := exists_massOrder P
  exact ⟨e, he, prefixMass_max P e he k hk⟩

-- Compare two arbitrary descending orders, allowing different choices among ties.
example {W : Type u} [Fintype W] (P : PMF W) (e f : Fin (Fintype.card W) ≃ W)
    (he : Antitone (fun i => (P (e i)).toReal))
    (hf : Antitone (fun i => (P (f i)).toReal)) (q : Set.Ioo (0 : ℝ) 1) :
    (∀ k : ℕ, k ≤ Fintype.card W →
      coverMass P (prefixWords e k) = coverMass P (prefixWords f k)) ∧
      firstCoverCount P e q = firstCoverCount P f q ∧ firstCoverCount P f q = minCoverCount P q := by
  refine ⟨?_, (firstCoverCount_eq_minCoverCount P e he q).trans
     (firstCoverCount_eq_minCoverCount P f hf q).symm, firstCoverCount_eq_minCoverCount P f hf q⟩
  intro k hk
  obtain ⟨hcE, hmaxE⟩ := prefixMass_max P e he k hk
  obtain ⟨hcF, hmaxF⟩ := prefixMass_max P f hf k hk
  exact le_antisymm (hmaxF _ hcE) (hmaxE _ hcF)

-- A first mass of 3/4 overshoots 2/3. Reversing that same pair requires a second word.
example :
    let P := biasedOneBitBlock
    let q : Set.Ioo (0 : ℝ) 1 := ⟨2 / 3, by constructor <;> norm_num⟩
    (q : ℝ) < coverMass P (prefixWords (biasedWordOrder true) 1) ∧
      firstCoverCount P (biasedWordOrder true) q = 1 ∧
      firstCoverCount P (biasedWordOrder false) q = 2 ∧ minCoverCount P q = 1 := by
  obtain ⟨hmasses, hheavy, hlight, hmin⟩ := biasedCoverOvershoot
  refine ⟨?_, hheavy, hlight, hmin⟩
  rw [(hmasses true).2.1]
  norm_num
