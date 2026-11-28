import SC01PrefixConsumer
import SC01ChannelConsumer

open ShannonCaseStudy.Checks LeanInfoTheory.Shannon

#check (ShannonCaseStudy.Checks.repeatedBit : PMF (Fin 2 → Bool))

#check (ShannonCaseStudy.Checks.repeatedBitMixedWordMass :
  repeatedBit (fun i : Fin 2 => decide (i = 1)) = 0)

#check (ShannonCaseStudy.Checks.repeatedBitRoundedCode :
  ∃ c : ↥repeatedBit.supportFinset → List Bool, IsBinaryPrefixCode c ∧
    (∀ a, (c a).length = ⌈-Real.logb 2 (repeatedBit a.val).toReal⌉₊) ∧
    expectedCodewordLength repeatedBit c < natsToBits (entropy repeatedBit) + 1)

#check (ShannonCaseStudy.Checks.repeatedBitOptimalBounds :
  natsToBits (entropy repeatedBit) ≤ optimalPrefixLength repeatedBit ∧
    optimalPrefixLength repeatedBit < natsToBits (entropy repeatedBit) + 1)

#check (ShannonCaseStudy.Checks.binaryIdentityChannel : Bool → PMF Bool)

#check (ShannonCaseStudy.Checks.binaryIdentityCapacity :
  IsLUB {R : ℝ | IsAchievableRate binaryIdentityChannel R}
    (channelCapacity binaryIdentityChannel))

universe u v

#check (@LeanInfoTheory.Shannon.exists_isBinaryPrefixCode_length_eq_ceil :
  ∀ {A : Type u} [Fintype A] (p : PMF A),
    ∃ c : ↥p.supportFinset → List Bool, IsBinaryPrefixCode c ∧
      (∀ a, (c a).length = ⌈-Real.logb 2 (p a.val).toReal⌉₊) ∧
      expectedCodewordLength p c < natsToBits (entropy p) + 1)

#check (@LeanInfoTheory.Shannon.optimalPrefixLength_bounds :
  ∀ {A : Type u} [Fintype A] (p : PMF A),
    natsToBits (entropy p) ≤ optimalPrefixLength p ∧
      optimalPrefixLength p < natsToBits (entropy p) + 1)

#check (@LeanInfoTheory.Shannon.isLUB_isAchievableRate :
  ∀ {X : Type u} {Y : Type v} [Fintype X] [Nonempty X] [Fintype Y]
    (W : X → PMF Y), IsLUB {R : ℝ | IsAchievableRate W R} (channelCapacity W))
