import SC06SourceTransmission
import LeanInfoTheory.Examples.StochasticChannels
import SC05Figure12aCapacity

open LeanInfoTheory.Shannon LeanInfoTheory.Examples.StochasticChannels Filter
open ShannonCaseStudy.Theorem11
open scoped BigOperators ENNReal

namespace SC06Caller

universe u v w

section FixedLength

variable {S : Type u} {X : Type v} {Y : Type w} [Fintype S] [Fintype Y]

example (p : PMF S) (W : X → PMF Y) (n : ℕ)
    (e : (Fin n → S) → (Fin n → X)) (d : (Fin n → Y) → (Fin n → S)) (hn : 0 < n) :
    0 ≤ expectedSymbolErrorFraction p W n e d ∧
      expectedSymbolErrorFraction p W n e d ≤ sourceChannelErrorProbability p W n e d :=
  expectedSymbolErrorFraction_bounds p W n e d hn

example (p : PMF S) (W : X → PMF Y)
    (e : (Fin 0 → S) → (Fin 0 → X)) (d : (Fin 0 → Y) → (Fin 0 → S)) :
    sourceChannelErrorProbability p W 0 e d = 0 ∧ expectedSymbolErrorFraction p W 0 e d = 0 :=
  errors_at_zero p W e d

end FixedLength

-- The same witnesses work for all pairs of tolerances and all lengths beyond one threshold.
example {S : Type u} {X : Type v} {Y : Type w} [Fintype S] [Fintype X] [Nonempty X] [Fintype Y]
    (p : PMF S) (W : X → PMF Y) (h : entropy p < channelCapacity W) :
    ∃ (E : ∀ n : ℕ, (Fin n → S) → (Fin n → X)) (D : ∀ n : ℕ, (Fin n → Y) → (Fin n → S)),
      Tendsto (fun n => sourceChannelErrorProbability p W n (E n) (D n)) atTop (nhds 0) ∧
      Tendsto (fun n => expectedSymbolErrorFraction p W n (E n) (D n)) atTop (nhds 0) ∧
      ∀ εb εs : ℝ, 0 < εb → 0 < εs → ∃ N : ℕ, ∀ n ≥ N,
        sourceChannelErrorProbability p W n (E n) (D n) < εb ∧
        expectedSymbolErrorFraction p W n (E n) (D n) < εs := by
  obtain ⟨E, D, hblock, hsymbol⟩ := exists_codes_tendsto_block_and_symbol_error p W h
  refine ⟨E, D, hblock, hsymbol, ?_⟩
  intro εb εs hb hs
  exact eventually_atTop.mp ((hblock.eventually (gt_mem_nhds hb)).and
    (hsymbol.eventually (gt_mem_nhds hs)))

-- A full-support nonuniform Boolean source fits strictly below Figure 12a's capacity.
example :
    ∃ (E : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Fin 4))
      (D : ∀ n : ℕ, (Fin n → Fin 4) → (Fin n → Bool)),
      Tendsto (fun n => sourceChannelErrorProbability biasedLaw ShannonCaseStudy.Figure12a.channel n
        (E n) (D n)) atTop (nhds 0) ∧
      Tendsto (fun n => expectedSymbolErrorFraction biasedLaw ShannonCaseStudy.Figure12a.channel n
        (E n) (D n)) atTop (nhds 0) := by
  have hlt := lt_of_le_of_ne (entropy_le_log_card biasedLaw)
    (fun h => biasedLaw_ne_uniform ((entropy_eq_log_card_iff_eq_uniformOfFintype biasedLaw).1 h))
  have hrate : entropy biasedLaw < channelCapacity ShannonCaseStudy.Figure12a.channel := by
    simpa only [ShannonCaseStudy.Figure12a.capacity_nats, Fintype.card_bool, Nat.cast_ofNat] using hlt
  obtain ⟨E, D, hblock, hsymbol⟩ :=
    exists_codes_tendsto_block_and_symbol_error biasedLaw ShannonCaseStudy.Figure12a.channel hrate
  exact ⟨E, D, hblock, hsymbol⟩

namespace LengthTwo

private abbrev Word := Fin 2 → Bool

private noncomputable def channel (x : Bool) : PMF Bool :=
  if x then PMF.uniformOfFintype Bool else PMF.pure false

private def complement (s : Word) : Word := fun i => !(s i)

private noncomputable abbrev joint :=
  PMF.channelJoint (PMF.iid biasedLaw 2) (fun s => PMF.memorylessChannel channel 2 (complement s))

-- Real mass of one source/output atom after the bit is complemented.
private noncomputable def mass (s y : Bool) : ℝ := if s then (if y then 0 else 3 / 4) else 1 / 8

private theorem oneAtom (s y : Bool) :
    (biasedLaw s).toReal * (channel (!s) y).toReal = mass s y := by
  have ht : (biasedLaw true).toReal = 3 / 4 := by
    norm_num [biasedLaw, PMF.ofFintype_apply]
  have hs := PMF.sum_toReal biasedLaw
  rw [Fintype.sum_bool, ht] at hs
  have hf : (biasedLaw false).toReal = 1 / 4 := by linarith
  cases s <;> cases y <;>
    norm_num [channel, mass, ht, hf, PMF.uniformOfFintype_apply, PMF.pure_apply]

private theorem wordAtom (s y : Word) :
    (joint (s, y)).toReal = mass (s 0) (y 0) * mass (s 1) (y 1) := by
  rw [← oneAtom, ← oneAtom]
  simp only [joint, PMF.channelJoint_apply, PMF.iid, PMF.finiteProduct_apply,
    PMF.memorylessChannel, PMF.productChannel_apply, Fin.prod_univ_two, ENNReal.toReal_mul,
    complement]
  ring

private theorem sumWords (f : Word → ℝ) :
    (∑ s, f s) = ∑ a : Bool, ∑ b : Bool, f ![a, b] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem mismatch (a b c d : Bool) :
    (![c, d] : Word) ≠ ![a, b] ↔ c ≠ a ∨ d ≠ b := by
  by_cases ha : c = a <;> by_cases hb : d = b
  · simp [ha, hb]
  · exact ⟨fun _ => Or.inr hb, fun _ he => hb (congrFun he 1)⟩
  · exact ⟨fun _ => Or.inl ha, fun _ he => ha (congrFun he 0)⟩
  · exact ⟨fun _ => Or.inl ha, fun _ he => ha (congrFun he 0)⟩

private theorem distance (dec : ∀ _ : Fin 2, DecidableEq Bool) (a b c d : Bool) :
    @hammingDist (Fin 2) (fun _ => Bool) _ dec (![a, b] : Word) ![c, d] =
      (if a = c then 0 else 1) + (if b = d then 0 else 1) := by
  rw [show dec = (fun _ => (inferInstance : DecidableEq Bool)) from Subsingleton.elim _ _]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

example : expectedSymbolErrorFraction biasedLaw channel 2 complement id = 7 / 8 ∧
    sourceChannelErrorProbability biasedLaw channel 2 complement id = 63 / 64 := by
  classical
  constructor
  · rw [expectedSymbolErrorFraction, Fintype.sum_prod_type]
    simp_rw [wordAtom, id_eq, sumWords]
    norm_num [Fintype.sum_bool, distance, mass]
  · rw [sourceChannelErrorProbability, decodingErrorProbability_eq_sum, Fintype.sum_prod_type]
    simp_rw [wordAtom, id_eq, sumWords]
    norm_num [Fintype.sum_bool, mismatch, mass]

end LengthTwo

end SC06Caller
