import SC02Equivocation

open LeanInfoTheory.Shannon
open ShannonCaseStudy

universe u v w

#check (@equivocationIdentitiesBits :
  ∀ {Ω : Type u} {A : Type v} {B : Type w} [Fintype A] [Fintype B]
    (p : PMF Ω) (X : Ω → A) (Y : Ω → B),
    (natsToBits (jointEntropyOf p X Y) =
      natsToBits (entropyOf p Y) + natsToBits (condEntropyOf p X Y)) ∧
    (natsToBits (mutualInfoOf p X Y) =
      natsToBits (entropyOf p X) - natsToBits (condEntropyOf p X Y)))

variable {Ω : Type u} {A : Type v} {B : Type w} [Fintype A] [Fintype B]
variable (p : PMF Ω) (X : Ω → A) (Y : Ω → B)

#check ((equivocationIdentitiesBits p X Y).1 :
  natsToBits (jointEntropyOf p X Y) =
    natsToBits (entropyOf p Y) + natsToBits (condEntropyOf p X Y))

#check ((equivocationIdentitiesBits p X Y).2 :
  natsToBits (mutualInfoOf p X Y) =
    natsToBits (entropyOf p X) - natsToBits (condEntropyOf p X Y))
