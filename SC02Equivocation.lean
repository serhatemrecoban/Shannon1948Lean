import LeanInfoTheory.Shannon.Units

namespace ShannonCaseStudy

open LeanInfoTheory.Shannon

universe u v w

/-- Shannon's `H_y(x)` is the equivocation about the sent observation `X` given
the received observation `Y`. Both identities use bits per observation.

In the corrected edition, §6 (p. 12) gives the chain rule, §11 (p. 19) gives
both conditioning directions, and §12 (pp. 20–21) subtracts equivocation from
source entropy. The corresponding July passages are on pp. 395–396 and 406–409.
The second identity expresses the §12 balance for one draw of the pair. -/
theorem equivocationIdentitiesBits
    {Ω : Type u} {A : Type v} {B : Type w} [Fintype A] [Fintype B]
    (p : PMF Ω) (X : Ω → A) (Y : Ω → B) :
    (natsToBits (jointEntropyOf p X Y) =
      natsToBits (entropyOf p Y) + natsToBits (condEntropyOf p X Y)) ∧
    (natsToBits (mutualInfoOf p X Y) =
      natsToBits (entropyOf p X) - natsToBits (condEntropyOf p X Y)) := by
  constructor
  · rw [jointEntropyOf_chain_rule_right p X Y]
    exact add_div (entropyOf p Y) (condEntropyOf p X Y) (Real.log 2)
  · rw [mutualInfoOf_eq_entropyOf_sub_condEntropyOf p X Y]
    exact sub_div (entropyOf p X) (condEntropyOf p X Y) (Real.log 2)

end ShannonCaseStudy
