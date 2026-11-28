import SC06TransmissionExamples

open LeanInfoTheory.Shannon Filter
open ShannonCaseStudy.Theorem11 ShannonCaseStudy.Checks ShannonCaseStudy.Checks.Theorem11

universe u v w

-- The converse consumes the block-error limit of the supplied maps.
example {S : Type u} {X : Type v} {Y : Type w} [Fintype S] [Fintype X] [Nonempty X] [Fintype Y]
    (p : PMF S) (W : X → PMF Y)
    (E : ∀ n : ℕ, (Fin n → S) → (Fin n → X)) (D : ∀ n : ℕ, (Fin n → Y) → (Fin n → S))
    (h : Tendsto (fun n => sourceChannelErrorProbability p W n (E n) (D n)) atTop (nhds 0)) :
    entropy p ≤ channelCapacity W :=
  entropy_le_channelCapacity_of_tendsto_sourceChannelErrorProbability p W E D h

local notation "fairBit" => PMF.uniformOfFintype Bool

-- The constant-channel obstruction covers every family of Boolean encoders and decoders.
example (E D : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool)) :
    ¬ Tendsto (fun n => sourceChannelErrorProbability fairBit
      (fun _ : Bool => PMF.pure false) n (E n) (D n)) atTop (nhds 0) :=
  fairBit_constant_no_vanishing_block_error E D

-- Check which coordinate changes in addition to the total count.
example : flipFirst 2 ![false, true] = ![true, true] := by
  funext i
  fin_cases i <;> rfl

example (n : ℕ) (hn : 0 < n) (s : Fin n → Bool) :
    hammingDist s (flipFirst n s) = 1 :=
  flipFirst_hammingDist n hn s

example (n : ℕ) (hn : 0 < n) :
    expectedSymbolErrorFraction fairBit binaryIdentityChannel n id (flipFirst n) = 1 / (n : ℝ) ∧
    sourceChannelErrorProbability fairBit binaryIdentityChannel n id (flipFirst n) = 1 :=
  flipFirst_errors n hn

example :
    expectedSymbolErrorFraction fairBit binaryIdentityChannel 2 id (flipFirst 2) = 1 / 2 ∧
    sourceChannelErrorProbability fairBit binaryIdentityChannel 2 id (flipFirst 2) = 1 := by
  simpa only [Nat.cast_ofNat] using flipFirst_errors 2 (by decide)

example :
    sourceChannelErrorProbability fairBit binaryIdentityChannel 0 id (flipFirst 0) = 0 ∧
    expectedSymbolErrorFraction fairBit binaryIdentityChannel 0 id (flipFirst 0) = 0 :=
  errors_at_zero fairBit binaryIdentityChannel id (flipFirst 0)

-- On this same family the block probability tends to one, which excludes a zero limit.
example :
    Tendsto (fun n => expectedSymbolErrorFraction fairBit binaryIdentityChannel n id (flipFirst n))
      atTop (nhds 0) ∧
    ¬ Tendsto (fun n => sourceChannelErrorProbability fairBit binaryIdentityChannel n id (flipFirst n))
      atTop (nhds 0) := by
  obtain ⟨hsymbol, hblock⟩ := flipFirst_limits
  exact ⟨hsymbol, fun hzero => one_ne_zero (tendsto_nhds_unique hblock hzero)⟩
