import SC06SourceTransmission

/-! Expected symbol error when a shorter source prefix is protected with all channel uses. -/

namespace ShannonCaseStudy.Theorem11

open LeanInfoTheory.Shannon
open scoped BigOperators

universe u v w

private theorem hammingDist_le_tail {S : Type*} [DecidableEq S] {m n : ℕ}
    (hmn : m ≤ n) (s t : Fin n → S)
    (h : ∀ i : Fin m, s (Fin.castLE hmn i) = t (Fin.castLE hmn i)) :
    hammingDist s t ≤ n - m := by
  classical
  let e := Fin.castLEEmb hmn
  have sub : (Finset.univ.filter fun i => s i ≠ t i) ⊆ (Finset.univ.map e)ᶜ := by
    intro i hi
    apply Finset.mem_compl.mpr
    intro hmem
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hmem
    exact (Finset.mem_filter.mp hi).2 (h j)
  apply (Finset.card_le_card sub).trans
  rw [Finset.compl_eq_univ_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

private theorem mean_le_const_add_event {A : Type*} [Fintype A] (q : PMF A)
    (f : A → ℝ) (bad : A → Prop) [DecidablePred bad] (c : ℝ)
    (h : ∀ i, f i ≤ c + (if bad i then 1 else 0)) :
    (∑ i, (q i).toReal * f i) ≤ c + ∑ i, if bad i then (q i).toReal else 0 := by
  calc
    _ ≤ ∑ i, (q i).toReal * (c + if bad i then 1 else 0) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (q.toReal_nonneg i)
    _ = _ := by simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, q.sum_toReal, mul_ite]

/-- Protecting the first m symbols with all n channel uses costs at most the omitted
fraction plus the source coding error and the maximal error of the channel code. -/
theorem exists_prefix_codes_le {S : Type u} {X : Type v} {Y : Type w} [Fintype S] [Fintype Y]
    (p : PMF S) (W : X → PMF Y) {m n M : ℕ} (hmn : m ≤ n) (hn : 0 < n) (hM : 1 ≤ M)
    (a : BlockSourceCode S m M) (b : BlockChannelCode X Y n M) :
    ∃ (E : (Fin n → S) → (Fin n → X)) (D : (Fin n → Y) → (Fin n → S)),
      expectedSymbolErrorFraction p W n E D ≤
        (1 - (m : ℝ) / n) + a.errorProbability (PMF.iid p m) + b.maximalErrorProbability W hM := by
  classical
  let take (s : Fin n → S) (i : Fin m) := s (Fin.castLE hmn i)
  let E (s : Fin n → S) := b.encoder (a.encoder (take s))
  let D (y : Fin n → Y) (i : Fin n) :=
    if hi : i.val < m then a.decoder (b.decoder y) ⟨i.val, hi⟩ else p.support_nonempty.choose
  let row (s : Fin n → S) := PMF.memorylessChannel W n (E s)
  let loss (s : Fin n → S) (y : Fin n → Y) := (hammingDist s (D y) : ℝ) / n
  let cost (s : Fin n → S) := ∑ y, ((row s) y).toReal * loss s y
  let bad (s : Fin n → S) := a.decoder (a.encoder (take s)) ≠ take s
  let tail := 1 - (m : ℝ) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htail : 0 ≤ tail := sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hmn))
  have loss_le_one (s : Fin n → S) (y : Fin n → Y) : loss s y ≤ 1 := by
    apply (div_le_one hn').mpr
    exact_mod_cast (show hammingDist s (D y) ≤ n by
      simpa only [Fintype.card_fin] using (hammingDist_le_card_fintype (x := s) (y := D y)))
  have perWord (s : Fin n → S) :
      cost s ≤ tail + b.maximalErrorProbability W hM + (if bad s then 1 else 0) := by
    let j := a.encoder (take s)
    have h := mean_le_const_add_event (row s) (loss s) (fun y => b.decoder y ≠ j)
      (tail + if bad s then 1 else 0) (by
        intro y
        by_cases hs : bad s
        · by_cases hy : b.decoder y ≠ j <;> simp [hs, hy] <;> linarith [loss_le_one s y]
        · by_cases hy : b.decoder y = j
          · simp [hs, hy]
            have recovered : a.decoder j = take s := by simpa [bad, j] using hs
            have hdist := hammingDist_le_tail hmn s (D y) (fun i => by
              simp [D, Fin.castLE, i.isLt, hy, recovered, take])
            change (hammingDist s (D y) : ℝ) / n ≤ 1 - (m : ℝ) / n
            rw [← div_self hn'.ne', ← sub_div]
            have hreal : (hammingDist s (D y) : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast hdist
            rw [Nat.cast_sub hmn] at hreal
            exact div_le_div_of_nonneg_right hreal hn'.le
          · simp [hs, hy]
            linarith [loss_le_one s y])
    change cost s ≤ (tail + _) + b.messageErrorProbability W j at h
    have hm := (b.maximalErrorProbability_le_iff W hM _).mp le_rfl j
    linarith
  have prefixLaw : (PMF.iid p n).map take = PMF.iid p m :=
    PMF.finiteProduct_map_restrict (fun _ : Fin n => p) (Fin.castLEEmb hmn)
  have sourceErr : a.errorProbability (PMF.iid p m) =
      ∑ s, if bad s then (PMF.iid p n s).toReal else 0 := by
    rw [← prefixLaw, SourceCode.errorProbability, decodingErrorProbabilityOf_eq_toOuterMeasure,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro s _
      by_cases hs : bad s <;> simp_all [bad]
    · intro s _
      rw [Set.indicator_apply]
      split
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
  refine ⟨E, D, ?_⟩
  have avg := mean_le_const_add_event (PMF.iid p n) cost bad
    (tail + b.maximalErrorProbability W hM) perWord
  rw [← sourceErr] at avg
  calc
    expectedSymbolErrorFraction p W n E D = ∑ s, (PMF.iid p n s).toReal * cost s := by
      simp [expectedSymbolErrorFraction, cost, loss, row, Fintype.sum_prod_type,
        PMF.channelJoint_apply, ENNReal.toReal_mul, Finset.mul_sum, mul_assoc]
    _ ≤ _ := by dsimp [tail] at avg; linarith

end ShannonCaseStudy.Theorem11
