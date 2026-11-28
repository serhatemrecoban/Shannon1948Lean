import LeanInfoTheory.Probability.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Fin

/-! Finite covers by words and Shannon's ordered cumulative count. -/

namespace ShannonCaseStudy

open scoped BigOperators

variable {W : Type*}

/-- Total probability carried by a finite set of words, in real coordinates. -/
noncomputable def coverMass [Fintype W] (P : PMF W) (S : Finset W) : ℝ := ∑ w ∈ S, (P w).toReal

variable [Fintype W]

/-- The sum of the atom masses is the probability assigned to the same set. -/
theorem coverMass_eq_toOuterMeasure (P : PMF W) (S : Finset W) :
    coverMass P S = (P.toOuterMeasure (↑S : Set W)).toReal := by
  rw [P.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun w _ => P.apply_ne_top w)]
  rfl

private theorem existsCoverSize (P : PMF W) (q : Set.Ioo (0 : ℝ) 1) :
    ∃ k : ℕ, ∃ S : Finset W, S.card = k ∧ (q : ℝ) ≤ coverMass P S := by
  exact ⟨_, Finset.univ, rfl, by simpa only [coverMass, P.sum_toReal] using q.property.2.le⟩

/-- Minimum number of distinct words needed to cover at least the prescribed mass. -/
noncomputable def minCoverCount (P : PMF W) (q : Set.Ioo (0 : ℝ) 1) : ℕ := by
  classical
  exact Nat.find (existsCoverSize P q)

/-- Positive mass needs a nonempty cover, and the least size is achieved. -/
theorem minCoverCount_spec (P : PMF W) (q : Set.Ioo (0 : ℝ) 1) :
    0 < minCoverCount P q ∧
      (∃ S : Finset W, S.card = minCoverCount P q ∧ (q : ℝ) ≤ coverMass P S) ∧
      ∀ S : Finset W, (q : ℝ) ≤ coverMass P S → minCoverCount P q ≤ S.card := by
  classical
  obtain ⟨S, hcard, hmass⟩ := Nat.find_spec (existsCoverSize P q)
  have hpos : 0 < S.card := by
    by_contra! hempty
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hempty)
    exact (not_le_of_gt q.property.1) (by simpa [hS, coverMass] using hmass)
  exact ⟨hpos.trans_eq hcard, ⟨S, hcard, hmass⟩, fun T hT =>
    Nat.find_min' (existsCoverSize P q) ⟨T, rfl, hT⟩⟩

/-- The words in the first `k` positions of a finite enumeration. -/
def prefixWords (e : Fin (Fintype.card W) ≃ W) (k : ℕ) : Finset W :=
  Finset.univ.filter fun w => (e.symm w).val < k

/-- Some enumeration lists the words in nonincreasing order of probability. -/
theorem exists_massOrder (P : PMF W) :
    ∃ e : Fin (Fintype.card W) ≃ W, Antitone (fun i => (P (e i)).toReal) := by
  let base := (Fintype.equivFin W).symm
  let weights (i : Fin (Fintype.card W)) : ℝᵒᵈ := OrderDual.toDual (P (base i)).toReal
  exact ⟨(Tuple.sort weights).trans base, Tuple.monotone_sort weights⟩

private theorem prefixWords_eq_map (e : Fin (Fintype.card W) ≃ W) (k : ℕ)
    (hk : k ≤ Fintype.card W) :
    prefixWords e k = Finset.univ.map ((Fin.castLEEmb hk).trans e.toEmbedding) := by
  ext w
  simp only [prefixWords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.trans_apply, Fin.coe_castLEEmb, Equiv.coe_toEmbedding]
  constructor
  · intro h
    exact ⟨⟨(e.symm w).val, h⟩, e.apply_symm_apply w⟩
  · rintro ⟨i, rfl⟩
    simp

/-- The probability of a prefix is the cumulative sum of the masses at its ranks. -/
theorem coverMass_prefixWords (P : PMF W) (e : Fin (Fintype.card W) ≃ W) (k : ℕ)
    (hk : k ≤ Fintype.card W) :
    coverMass P (prefixWords e k) = ∑ i : Fin k, (P (e (Fin.castLE hk i))).toReal := by
  rw [coverMass, prefixWords_eq_map e k hk, Finset.sum_map]
  rfl

/-- Every descending prefix attains the largest mass among sets of the same size. -/
theorem prefixMass_max (P : PMF W) (e : Fin (Fintype.card W) ≃ W)
    (he : Antitone (fun i => (P (e i)).toReal)) (k : ℕ) (hk : k ≤ Fintype.card W) :
    (prefixWords e k).card = k ∧ ∀ S : Finset W, S.card = k →
      coverMass P S ≤ coverMass P (prefixWords e k) := by
  classical
  refine ⟨by simp [prefixWords_eq_map e k hk], ?_⟩
  intro S hS
  let ranks := S.map e.symm.toEmbedding
  have hranks : ranks.card = k := by simpa [ranks] using hS
  let j := ranks.orderEmbOfFin hranks
  have hpos (i : Fin k) : Fin.castLE hk i ≤ j i := by
    have h := Finset.card_le_card_of_injOn j
      (s := Finset.Iio i) (t := Finset.Iio (j i))
      (fun _ hx => Finset.mem_Iio.mpr (j.strictMono (Finset.mem_Iio.mp hx))) j.injective.injOn
    change i.val ≤ (j i).val
    simpa only [Fin.card_Iio] using h
  calc
    coverMass P S = ∑ a ∈ ranks, (P (e a)).toReal := by simp [ranks, coverMass]
    _ = ∑ i : Fin k, (P (e (j i))).toReal := by
      conv_lhs => rw [← ranks.map_orderEmbOfFin_univ hranks, Finset.sum_map]
      rfl
    _ ≤ ∑ i : Fin k, (P (e (Fin.castLE hk i))).toReal :=
      Finset.sum_le_sum fun i _ => he (hpos i)
    _ = coverMass P (prefixWords e k) := (coverMass_prefixWords P e k hk).symm

private theorem existsCrossing (P : PMF W) (e : Fin (Fintype.card W) ≃ W)
    (q : Set.Ioo (0 : ℝ) 1) : ∃ k : ℕ, k ≤ Fintype.card W ∧
      (q : ℝ) ≤ coverMass P (prefixWords e k) := by
  have hfull : prefixWords e (Fintype.card W) = Finset.univ := by
    ext w
    simp [prefixWords]
  exact ⟨_, le_rfl, by simpa only [hfull, coverMass, P.sum_toReal] using q.property.2.le⟩

/-- Number of words examined up to the first cumulative mass at least `q` in this order. -/
noncomputable def firstCoverCount (P : PMF W) (e : Fin (Fintype.card W) ≃ W)
    (q : Set.Ioo (0 : ℝ) 1) : ℕ := by
  classical
  exact Nat.find (existsCrossing P e q)

/-- In every enumeration the crossing prefix qualifies and all its predecessors fall short. -/
theorem firstCoverCount_spec (P : PMF W) (e : Fin (Fintype.card W) ≃ W)
    (q : Set.Ioo (0 : ℝ) 1) :
    let k := firstCoverCount P e q
    k ≤ Fintype.card W ∧ (q : ℝ) ≤ coverMass P (prefixWords e k) ∧
      ∀ j : ℕ, j < k → coverMass P (prefixWords e j) < (q : ℝ) := by
  classical
  obtain ⟨hle, hmass⟩ := Nat.find_spec (existsCrossing P e q)
  refine ⟨hle, hmass, fun j hj => lt_of_not_ge fun h => ?_⟩
  exact Nat.find_min (existsCrossing P e q) hj ⟨hj.le.trans hle, h⟩

/-- In any descending order the first crossing is an attained minimum over all covers. -/
theorem firstCoverCount_eq_minCoverCount (P : PMF W) (e : Fin (Fintype.card W) ≃ W)
    (he : Antitone (fun i => (P (e i)).toReal)) (q : Set.Ioo (0 : ℝ) 1) :
    firstCoverCount P e q = minCoverCount P q := by
  obtain ⟨hk, hcross, hbefore⟩ := firstCoverCount_spec P e q
  obtain ⟨_, ⟨S, hS, hmass⟩, hmin⟩ := minCoverCount_spec P q
  have hsize : minCoverCount P q ≤ Fintype.card W := hS ▸ S.card_le_univ
  apply Nat.le_antisymm
  · by_contra! h
    have hqual := hmass.trans ((prefixMass_max P e he _ hsize).2 S hS)
    exact (hbefore _ h).not_ge hqual
  · simpa only [(prefixMass_max P e he _ hk).1] using hmin _ hcross

end ShannonCaseStudy
