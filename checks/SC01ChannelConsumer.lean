import LeanInfoTheory.Shannon.OperationalCapacity

/-! Operational capacity of a noiseless binary channel. -/

namespace ShannonCaseStudy.Checks

open LeanInfoTheory.Shannon

/-- The output equals the input bit with probability one. -/
noncomputable def binaryIdentityChannel : Bool → PMF Bool := fun x => PMF.pure x

/-- The channel capacity in nats per use is the least upper bound of achievable rates. -/
theorem binaryIdentityCapacity :
    IsLUB {R : ℝ | IsAchievableRate binaryIdentityChannel R}
      (channelCapacity binaryIdentityChannel) :=
  isLUB_isAchievableRate binaryIdentityChannel

end ShannonCaseStudy.Checks
