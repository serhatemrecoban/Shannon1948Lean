import SC04TypicalSequences
import SC04CoverExamples
import LeanInfoTheory.Shannon.CodingRate
import LeanInfoTheory.Shannon.EntropyBounds

open Filter LeanInfoTheory.Shannon ShannonCaseStudy ShannonCaseStudy.Checks

noncomputable section

-- The same typical set supplies the feasible upper bound and the word budget.
example {A : Type*} [Fintype A] (p : PMF A) (q : Set.Ioo (0 : ℝ) 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, let T := weakTypicalSet p n δ
      (q : ℝ) ≤ ((PMF.iid p n).toOuterMeasure (T : Set (Fin n → A))).toReal ∧
      (T.card : ℝ) ≤ Real.exp ((n : ℝ) * (entropy p + δ)) := by
  filter_upwards [iidCoverBounds p q δ hδ] with n hn
  exact ⟨hn.1.trans_eq (coverMass_eq_toOuterMeasure _ _), hn.2.1⟩

-- Supply an independently chosen cover at each length, possibly changing with n.
example {A : Type*} [Fintype A] (p : PMF A) (q : Set.Ioo (0 : ℝ) 1)
    (δ : ℝ) (hδ : 0 < δ) (S : (n : ℕ) → Finset (Fin n → A))
    (hq : ∀ᶠ n in atTop, (q : ℝ) ≤ coverMass (PMF.iid p n) (S n)) :
    ∀ᶠ n : ℕ in atTop,
      ((q : ℝ) / 2) * Real.exp ((n : ℝ) * (entropy p - δ)) ≤ ((S n).card : ℝ) := by
  filter_upwards [iidCoverBounds p q δ hδ, hq] with n hn hs
  exact hn.2.2 (S n) hs

-- Both public limits elaborate as literal nats-per-symbol log quotients.
example {A : Type*} [Fintype A] (p : PMF A) (q : Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => Real.log (minCoverCount (PMF.iid p n) q : ℝ) / n)
      atTop (nhds (entropy p)) := tendsto_minCoverRate p q

example {A : Type*} [Fintype A] (p : PMF A) (q : Set.Ioo (0 : ℝ) 1)
    (e : (n : ℕ) → Fin (Fintype.card (Fin n → A)) ≃ (Fin n → A))
    (he : ∀ n, Antitone (fun i => (PMF.iid p n (e n i)).toReal)) :
    Tendsto (fun n : ℕ => Real.log (firstCoverCount (PMF.iid p n) (e n) q : ℝ) / n)
      atTop (nhds (entropy p)) := tendsto_firstCoverRate p q e he

example {A : Type*} [Fintype A] (a : A) (q : Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    minCoverCount (PMF.iid (PMF.pure a) n) q = 1 ∧
    codeRate n (minCoverCount (PMF.iid (PMF.pure a) n) q) = 0 ∧ entropy (PMF.pure a) = 0 := by
  exact ⟨pureIidCoverCount a n q, by rw [pureIidCoverCount, codeRate_one], entropy_pure a⟩

private abbrev Word₂ := Fin 2 → Bool
private abbrev fair := PMF.uniformOfFintype Bool
private def half : Set.Ioo (0 : ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩

-- The first order lists 00, 01, 10, 11; the second lists 10, 11, 00, 01.
private def pairOrder (flip : Bool) : Fin (Fintype.card Word₂) ≃ Word₂ :=
  (finCongr (show Fintype.card Word₂ = 4 by decide)).trans {
    toFun := fun i j => if j = 0 then xor flip (decide (2 ≤ i.val)) else decide (i.val % 2 = 1)
    invFun := fun w => ⟨(if xor flip (w 0) then 2 else 0) + (if w 1 then 1 else 0), by
      split <;> split <;> decide⟩
    left_inv := by cases flip <;> decide
    right_inv := by cases flip <;> decide }

private theorem fairDescending (n : ℕ)
    (e : Fin (Fintype.card (Fin n → Bool)) ≃ (Fin n → Bool)) :
    Antitone (fun i => (PMF.iid fair n (e i)).toReal) := by
  intro i j _
  simp only [fairBitWordMass, le_refl]

-- An exact hit at two words in either order, with disjoint qualifying pairs.
-- All four words nevertheless belong to the weak typical set for every positive width.
example (δ : ℝ) (hδ : 0 < δ) :
    (Disjoint (prefixWords (pairOrder false) 2) (prefixWords (pairOrder true) 2)) ∧
    (∀ flip, coverMass (PMF.iid fair 2) (prefixWords (pairOrder flip) 1) = 1/4 ∧
      coverMass (PMF.iid fair 2) (prefixWords (pairOrder flip) 2) = 1/2 ∧
      firstCoverCount (PMF.iid fair 2) (pairOrder flip) half = 2) ∧
    minCoverCount (PMF.iid fair 2) half = 2 ∧ weakTypicalSet fair 2 δ = Finset.univ ∧
      (weakTypicalSet fair 2 δ).card = 4 := by
  classical
  have hmin : minCoverCount (PMF.iid fair 2) half = 2 := by
    rw [fairBitIidCoverCount]
    norm_num [half]
  have hall : weakTypicalSet fair 2 δ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    have hm := fairBitWordMass 2 w
    have hp : (PMF.iid fair 2 w).toReal ≠ 0 := by rw [hm]; norm_num
    apply (mem_weakTypicalSet fair).2
    refine ⟨by decide, (PMF.mem_support_iff _ _).2 (fun hz => hp (by simp [hz])), ?_⟩
    rw [selfInfo_of_toReal_ne_zero _ hp, hm, one_div, Real.log_inv, Real.log_pow,
      entropy_uniformOfFintype, Fintype.card_bool]
    simpa only [Nat.cast_ofNat, neg_neg, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
      sub_self, abs_zero] using hδ
  refine ⟨?_, ?_, hmin, hall, by rw [hall]; decide⟩
  · exact (by decide : Disjoint (prefixWords (pairOrder false) 2) (prefixWords (pairOrder true) 2))
  · intro flip
    have small (k : ℕ) (hk : k ≤ Fintype.card Word₂) :
        coverMass (PMF.iid fair 2) (prefixWords (pairOrder flip) k) = (k : ℝ)/4 := by
      rw [coverMass_prefixWords _ _ _ hk]
      simp [fairBitWordMass]
      ring
    refine ⟨by simpa using small 1 (by decide), ?_, ?_⟩
    · convert small 2 (by decide) using 1
      norm_num
    · exact (firstCoverCount_eq_minCoverCount _ _ (fairDescending 2 _) half).trans hmin

-- Every enumeration of fair words is descending; the identity holds even at n = 0.
example (q : Set.Ioo (0 : ℝ) 1) (n : ℕ)
    (e : Fin (Fintype.card (Fin n → Bool)) ≃ (Fin n → Bool)) :
    firstCoverCount (PMF.iid fair n) e q = ⌈(q : ℝ) * (2 : ℝ)^n⌉₊ :=
  (firstCoverCount_eq_minCoverCount _ e (fairDescending n e) q).trans (fairBitIidCoverCount n q)

-- The fair-bit rate converges to log 2 nats, or one bit per symbol.
example (q : Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => codeRate n (minCoverCount (PMF.iid fair n) q)) atTop (nhds (Real.log 2)) ∧
    Tendsto (fun n => natsToBits (codeRate n (minCoverCount (PMF.iid fair n) q))) atTop (nhds 1) := by
  have h : Tendsto (fun n => codeRate n (minCoverCount (PMF.iid fair n) q))
      atTop (nhds (Real.log 2)) := by
    simpa only [fair, entropy_uniformOfFintype, Fintype.card_bool, Nat.cast_ofNat] using
      tendsto_minCoverRate fair q
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  exact ⟨h, by simpa only [natsToBits, natsToBase, div_self hlog] using h.div_const (Real.log 2)⟩

end
