import ShannonCaseStudy
import SC01PrefixConsumer
import SC01ChannelConsumer
import SC02Equivocation
import SC02EquivocationExample
import SC03PrefixEstimate
import SC03PrefixExamples
import SC04CoverCount
import SC04TypicalSequences
import SC04CoverExamples
import SC05Figure12aChannel
import SC05Figure12aCapacity
import SC05Figure12aChecks
import SC06SourceTransmission
import SC06TransmissionExamples
import SC07FairBitFidelity
import SC07ExactDistortion
import SC07FidelityChecks
import SC08PrefixError
import SC08EndpointRates
import SC08CapacityBoundary
import Lean.Util.CollectAxioms

#print axioms LeanInfoTheory.Shannon.exists_isBinaryPrefixCode_length_eq_ceil
#print axioms LeanInfoTheory.Shannon.optimalPrefixLength_bounds
#print axioms LeanInfoTheory.Shannon.isLUB_isAchievableRate
#print axioms ShannonCaseStudy.Checks.repeatedBit
#print axioms ShannonCaseStudy.Checks.repeatedBitRoundedCode
#print axioms ShannonCaseStudy.Checks.repeatedBitOptimalBounds
#print axioms ShannonCaseStudy.Checks.repeatedBitMixedWordMass
#print axioms ShannonCaseStudy.Checks.binaryIdentityChannel
#print axioms ShannonCaseStudy.Checks.binaryIdentityCapacity
#print axioms LeanInfoTheory.Shannon.jointEntropyOf_chain_rule_right
#print axioms LeanInfoTheory.Shannon.mutualInfoOf_eq_entropyOf_sub_condEntropyOf
#print axioms ShannonCaseStudy.equivocationIdentitiesBits
#print axioms ShannonCaseStudy.Checks.fairBitConditionalBits
#print axioms ShannonCaseStudy.Checks.unusedTrueContribution
#print axioms LeanInfoTheory.Shannon.condEntropy_eq_sum_sndMarginal_mul_condEntropyFstGivenSnd
#print axioms ShannonCaseStudy.roundedPrefixLengthPerSymbol
#print axioms LeanInfoTheory.Shannon.natsToBits_entropy_le_expectedCodewordLength
#print axioms ShannonCaseStudy.optimalPrefixLengthPerSymbol
#print axioms ShannonCaseStudy.Checks.repeatedBitPrefixRates
#print axioms ShannonCaseStudy.Checks.biasedOneBitBlock
#print axioms ShannonCaseStudy.Checks.biasedOneBlockPrefixCosts
#print axioms ShannonCaseStudy.Checks.pureBlockPrefixCosts
#print axioms LeanInfoTheory.Shannon.isLeast_optimalPrefixLength
#print axioms LeanInfoTheory.Shannon.optimalPrefixLength_iid_div_bounds
#print axioms LeanInfoTheory.Shannon.entropy_iid

#print axioms ShannonCaseStudy.coverMass
#print axioms ShannonCaseStudy.coverMass_eq_toOuterMeasure
#print axioms ShannonCaseStudy.minCoverCount
#print axioms ShannonCaseStudy.minCoverCount_spec
#print axioms ShannonCaseStudy.prefixWords
#print axioms ShannonCaseStudy.exists_massOrder
#print axioms ShannonCaseStudy.coverMass_prefixWords
#print axioms ShannonCaseStudy.prefixMass_max
#print axioms ShannonCaseStudy.firstCoverCount
#print axioms ShannonCaseStudy.firstCoverCount_spec
#print axioms ShannonCaseStudy.firstCoverCount_eq_minCoverCount
#print axioms ShannonCaseStudy.iidTwoClasses
#print axioms ShannonCaseStudy.Checks.biasedWordOrder
#print axioms ShannonCaseStudy.Checks.biasedCoverOvershoot
#print axioms LeanInfoTheory.Shannon.tendsto_prob_weakTypicalSet
#print axioms LeanInfoTheory.Shannon.weakTypicalSet_mass_bounds
#print axioms LeanInfoTheory.Shannon.card_weakTypicalSet_le
#print axioms ShannonCaseStudy.iidCoverBounds
#print axioms ShannonCaseStudy.tendsto_minCoverRate
#print axioms ShannonCaseStudy.tendsto_firstCoverRate
#print axioms ShannonCaseStudy.Checks.fairBitWordMass
#print axioms ShannonCaseStudy.Checks.pureIidCoverCount
#print axioms ShannonCaseStudy.Checks.fairBitIidCoverCount

#print axioms ShannonCaseStudy.Figure12a.channel
#print axioms ShannonCaseStudy.Figure12a.channel_apply
#print axioms ShannonCaseStudy.Figure12a.row_sum
#print axioms ShannonCaseStudy.Figure12a.row_entropy
#print axioms ShannonCaseStudy.Figure12a.mutualInfo_eq_outputEntropy_sub_log_two
#print axioms ShannonCaseStudy.Figure12a.condEntropyBits
#print axioms ShannonCaseStudy.Figure12a.outputEntropyBits_le
#print axioms ShannonCaseStudy.Figure12a.mutualInfo_le_log_two
#print axioms ShannonCaseStudy.Figure12a.mutualInfoBits_le
#print axioms ShannonCaseStudy.Checks.figure12aMatrix
#print axioms ShannonCaseStudy.Checks.figure12aBottomInput
#print axioms LeanInfoTheory.Shannon.mutualInfo_channelJoint_eq_entropy_bind_sub_sum
#print axioms LeanInfoTheory.Shannon.mutualInfo_eq_entropy_sndMarginal_sub_condEntropy_swap
#print axioms LeanInfoTheory.Shannon.entropy_le_log_card
#print axioms ShannonCaseStudy.Figure12a.firstThird
#print axioms ShannonCaseStudy.Figure12a.firstThird_apply
#print axioms ShannonCaseStudy.Figure12a.uniform_output
#print axioms ShannonCaseStudy.Figure12a.firstThird_output
#print axioms ShannonCaseStudy.Figure12a.capacity_nats
#print axioms ShannonCaseStudy.Figure12a.capacity_bits
#print axioms ShannonCaseStudy.Figure12a.uniform_attains
#print axioms ShannonCaseStudy.Figure12a.firstThird_attains
#print axioms ShannonCaseStudy.Checks.figure12aAdjacentInputs
#print axioms LeanInfoTheory.Shannon.channelCapacity_le_iff
#print axioms LeanInfoTheory.Shannon.mutualInfo_channelJoint_le_channelCapacity
#print axioms LeanInfoTheory.Shannon.entropy_uniformOfFintype

#print axioms ShannonCaseStudy.Theorem11.expectedSymbolErrorFraction
#print axioms ShannonCaseStudy.Theorem11.expectedSymbolErrorFraction_bounds
#print axioms ShannonCaseStudy.Theorem11.errors_at_zero
#print axioms ShannonCaseStudy.Theorem11.exists_codes_tendsto_block_and_symbol_error
#print axioms LeanInfoTheory.Shannon.sourceChannelErrorProbability
#print axioms LeanInfoTheory.Shannon.decodingErrorProbability_eq_sum
#print axioms LeanInfoTheory.Shannon.exists_sourceChannelCode_tendsto_errorProbability_zero

#print axioms ShannonCaseStudy.Checks.Theorem11.fairBit_constant_no_vanishing_block_error
#print axioms ShannonCaseStudy.Checks.Theorem11.flipFirst
#print axioms ShannonCaseStudy.Checks.Theorem11.flipFirst_hammingDist
#print axioms ShannonCaseStudy.Checks.Theorem11.flipFirst_errors
#print axioms ShannonCaseStudy.Checks.Theorem11.flipFirst_limits
#print axioms LeanInfoTheory.Shannon.entropy_le_channelCapacity_of_tendsto_sourceChannelErrorProbability
#print axioms LeanInfoTheory.Shannon.channelCapacity_const

#print axioms ShannonCaseStudy.FairBitFidelity.fairJoint
#print axioms ShannonCaseStudy.FairBitFidelity.distortion
#print axioms ShannonCaseStudy.FairBitFidelity.informationBits
#print axioms ShannonCaseStudy.FairBitFidelity.lowerBound
#print axioms LeanInfoTheory.Shannon.condEntropy_fano
#print axioms LeanInfoTheory.Shannon.mutualInfo_eq_entropy_fstMarginal_sub_condEntropy

#print axioms ShannonCaseStudy.FairBitFidelity.distortion_offDiagonal
#print axioms ShannonCaseStudy.FairBitFidelity.attainedMinimum
#print axioms ShannonCaseStudy.Checks.FairBitFidelity.minimumAtZero
#print axioms ShannonCaseStudy.Checks.FairBitFidelity.minimumAtHalf
#print axioms ShannonCaseStudy.Checks.FairBitFidelity.minimumAtOne
#print axioms ShannonCaseStudy.Checks.FairBitFidelity.complement_of_distortion_one
#print axioms ShannonCaseStudy.Checks.FairBitFidelity.constantFalse_distortion_information
#print axioms LeanInfoTheory.Shannon.mutualInfo_channelJoint_binarySymmetricChannel_uniformOfFintype
#print axioms LeanInfoTheory.Shannon.channelCapacity_binarySymmetricChannel_bits
#print axioms ShannonCaseStudy.Theorem11.exists_prefix_codes_le
#print axioms ShannonCaseStudy.Theorem11.exists_prefix_code_families
#print axioms ShannonCaseStudy.Theorem11.exists_codes_tendsto_symbol_error_of_eq
#print axioms ShannonCaseStudy.Theorem11.exists_codes_tendsto_symbol_error_of_le

open Lean Elab Command

private def auditRow (fields : List (String × Json)) : CommandElabM Unit :=
  IO.println ("SC01_AUDIT " ++ (Json.mkObj fields).compress)

private def auditDecl (kind : String) (name : Name)
    (expectedOwner : Option Name := none) : CommandElabM Unit := do
  let env ← getEnv
  unless env.contains name do
    throwError "missing declaration {name}"
  let some idx := env.getModuleIdxFor? name
    | throwError "missing defining module for {name}"
  let owner := env.allImportedModuleNames[idx]!
  if let some expected := expectedOwner then
    unless owner == expected do
      throwError "expected {name} in {expected}, found it in {owner}"
  let axioms ← collectAxioms name
  auditRow [("kind", toJson kind), ("module", toJson owner.toString),
    ("name", toJson name.toString), ("axioms", toJson (axioms.map fun ax => ax.toString))]
  for ax in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      logError m!"unapproved axiom {ax} in {name}"

run_cmd do
  for name in #[`LeanInfoTheory.Shannon.exists_isBinaryPrefixCode_length_eq_ceil,
      `LeanInfoTheory.Shannon.optimalPrefixLength_bounds,
      `LeanInfoTheory.Shannon.isLUB_isAchievableRate,
      `ShannonCaseStudy.Checks.repeatedBit, `ShannonCaseStudy.Checks.repeatedBitRoundedCode,
      `ShannonCaseStudy.Checks.repeatedBitOptimalBounds, `ShannonCaseStudy.Checks.repeatedBitMixedWordMass,
      `ShannonCaseStudy.Checks.binaryIdentityChannel, `ShannonCaseStudy.Checks.binaryIdentityCapacity,
      `LeanInfoTheory.Shannon.jointEntropyOf_chain_rule_right,
      `LeanInfoTheory.Shannon.mutualInfoOf_eq_entropyOf_sub_condEntropyOf,
      `ShannonCaseStudy.equivocationIdentitiesBits,
      `ShannonCaseStudy.Checks.fairBitConditionalBits, `ShannonCaseStudy.Checks.unusedTrueContribution,
      `LeanInfoTheory.Shannon.condEntropy_eq_sum_sndMarginal_mul_condEntropyFstGivenSnd,
      `ShannonCaseStudy.roundedPrefixLengthPerSymbol,
      `LeanInfoTheory.Shannon.natsToBits_entropy_le_expectedCodewordLength,
      `ShannonCaseStudy.optimalPrefixLengthPerSymbol,
      `ShannonCaseStudy.Checks.repeatedBitPrefixRates, `ShannonCaseStudy.Checks.biasedOneBitBlock,
      `ShannonCaseStudy.Checks.biasedOneBlockPrefixCosts, `ShannonCaseStudy.Checks.pureBlockPrefixCosts,
      `LeanInfoTheory.Shannon.isLeast_optimalPrefixLength,
      `LeanInfoTheory.Shannon.optimalPrefixLength_iid_div_bounds,
      `LeanInfoTheory.Shannon.entropy_iid,
      `ShannonCaseStudy.coverMass,
      `ShannonCaseStudy.coverMass_eq_toOuterMeasure,
      `ShannonCaseStudy.minCoverCount,
      `ShannonCaseStudy.minCoverCount_spec,
      `ShannonCaseStudy.prefixWords,
      `ShannonCaseStudy.exists_massOrder,
      `ShannonCaseStudy.coverMass_prefixWords,
      `ShannonCaseStudy.prefixMass_max,
      `ShannonCaseStudy.firstCoverCount,
      `ShannonCaseStudy.firstCoverCount_spec,
      `ShannonCaseStudy.firstCoverCount_eq_minCoverCount,
      `ShannonCaseStudy.iidTwoClasses,
      `ShannonCaseStudy.Checks.biasedWordOrder,
      `ShannonCaseStudy.Checks.biasedCoverOvershoot,
      `LeanInfoTheory.Shannon.tendsto_prob_weakTypicalSet,
      `LeanInfoTheory.Shannon.weakTypicalSet_mass_bounds,
      `LeanInfoTheory.Shannon.card_weakTypicalSet_le,
      `ShannonCaseStudy.iidCoverBounds,
      `ShannonCaseStudy.tendsto_minCoverRate,
      `ShannonCaseStudy.tendsto_firstCoverRate,
      `ShannonCaseStudy.Checks.fairBitWordMass,
      `ShannonCaseStudy.Checks.pureIidCoverCount,
      `ShannonCaseStudy.Checks.fairBitIidCoverCount,
      `ShannonCaseStudy.Figure12a.channel,
      `ShannonCaseStudy.Figure12a.channel_apply,
      `ShannonCaseStudy.Figure12a.row_sum,
      `ShannonCaseStudy.Figure12a.row_entropy,
      `ShannonCaseStudy.Figure12a.mutualInfo_eq_outputEntropy_sub_log_two,
      `ShannonCaseStudy.Figure12a.condEntropyBits,
      `ShannonCaseStudy.Figure12a.outputEntropyBits_le,
      `ShannonCaseStudy.Figure12a.mutualInfo_le_log_two,
      `ShannonCaseStudy.Figure12a.mutualInfoBits_le,
      `ShannonCaseStudy.Checks.figure12aMatrix,
      `ShannonCaseStudy.Checks.figure12aBottomInput,
      `LeanInfoTheory.Shannon.mutualInfo_channelJoint_eq_entropy_bind_sub_sum,
      `LeanInfoTheory.Shannon.mutualInfo_eq_entropy_sndMarginal_sub_condEntropy_swap,
      `LeanInfoTheory.Shannon.entropy_le_log_card,
      `ShannonCaseStudy.Figure12a.firstThird,
      `ShannonCaseStudy.Figure12a.firstThird_apply,
      `ShannonCaseStudy.Figure12a.uniform_output,
      `ShannonCaseStudy.Figure12a.firstThird_output,
      `ShannonCaseStudy.Figure12a.capacity_nats,
      `ShannonCaseStudy.Figure12a.capacity_bits,
      `ShannonCaseStudy.Figure12a.uniform_attains,
      `ShannonCaseStudy.Figure12a.firstThird_attains,
      `ShannonCaseStudy.Checks.figure12aAdjacentInputs,
      `LeanInfoTheory.Shannon.channelCapacity_le_iff,
      `LeanInfoTheory.Shannon.mutualInfo_channelJoint_le_channelCapacity,
      `LeanInfoTheory.Shannon.entropy_uniformOfFintype,
      `ShannonCaseStudy.Theorem11.expectedSymbolErrorFraction,
      `ShannonCaseStudy.Theorem11.expectedSymbolErrorFraction_bounds,
      `ShannonCaseStudy.Theorem11.errors_at_zero,
      `ShannonCaseStudy.Theorem11.exists_codes_tendsto_block_and_symbol_error,
      `LeanInfoTheory.Shannon.sourceChannelErrorProbability,
      `LeanInfoTheory.Shannon.decodingErrorProbability_eq_sum,
      `LeanInfoTheory.Shannon.exists_sourceChannelCode_tendsto_errorProbability_zero,
      `ShannonCaseStudy.Checks.Theorem11.fairBit_constant_no_vanishing_block_error,
      `ShannonCaseStudy.Checks.Theorem11.flipFirst,
      `ShannonCaseStudy.Checks.Theorem11.flipFirst_hammingDist,
      `ShannonCaseStudy.Checks.Theorem11.flipFirst_errors,
      `ShannonCaseStudy.Checks.Theorem11.flipFirst_limits,
      `LeanInfoTheory.Shannon.entropy_le_channelCapacity_of_tendsto_sourceChannelErrorProbability,
      `LeanInfoTheory.Shannon.channelCapacity_const,
      `ShannonCaseStudy.FairBitFidelity.fairJoint,
      `ShannonCaseStudy.FairBitFidelity.distortion,
      `ShannonCaseStudy.FairBitFidelity.informationBits,
      `ShannonCaseStudy.FairBitFidelity.lowerBound,
      `LeanInfoTheory.Shannon.condEntropy_fano,
      `LeanInfoTheory.Shannon.mutualInfo_eq_entropy_fstMarginal_sub_condEntropy,
      `ShannonCaseStudy.FairBitFidelity.distortion_offDiagonal,
      `ShannonCaseStudy.FairBitFidelity.attainedMinimum,
      `ShannonCaseStudy.Checks.FairBitFidelity.minimumAtZero,
      `ShannonCaseStudy.Checks.FairBitFidelity.minimumAtHalf,
      `ShannonCaseStudy.Checks.FairBitFidelity.minimumAtOne,
      `ShannonCaseStudy.Checks.FairBitFidelity.complement_of_distortion_one,
      `ShannonCaseStudy.Checks.FairBitFidelity.constantFalse_distortion_information,
      `LeanInfoTheory.Shannon.mutualInfo_channelJoint_binarySymmetricChannel_uniformOfFintype,
      `LeanInfoTheory.Shannon.channelCapacity_binarySymmetricChannel_bits,
      `ShannonCaseStudy.Theorem11.exists_prefix_codes_le,
      `ShannonCaseStudy.Theorem11.exists_prefix_code_families,
      `ShannonCaseStudy.Theorem11.exists_codes_tendsto_symbol_error_of_eq,
      `ShannonCaseStudy.Theorem11.exists_codes_tendsto_symbol_error_of_le] do
    auditDecl "named" name
  let env ← getEnv
  for modName in #[`ShannonCaseStudy, `SC01PrefixConsumer, `SC01ChannelConsumer,
      `SC02Equivocation, `SC02EquivocationExample, `SC03PrefixEstimate, `SC03PrefixExamples,
      `SC04CoverCount, `SC04TypicalSequences, `SC04CoverExamples,
      `SC05Figure12aChannel, `SC05Figure12aCapacity, `SC05Figure12aChecks,
      `SC06SourceTransmission, `SC06TransmissionExamples, `SC07FairBitFidelity,
      `SC07ExactDistortion, `SC07FidelityChecks,
      `SC08PrefixError, `SC08EndpointRates, `SC08CapacityBoundary] do
    let some idx := env.getModuleIdx? modName
      | throwError "missing project module {modName}"
    let imp := env.header.modules[idx]!
    let data := env.header.moduleData[idx]!
    -- A legacy .olean contains all kernel constants. A module-system import needs private data too.
    unless imp.hasData && (!data.isModule || imp.importAll) do
      throwError "incomplete kernel data for {modName}, audit in its defining module"
    auditRow [("kind", toJson "module"), ("module", toJson imp.module.toString)]
    for name in data.constNames.qsort Name.lt do
      auditDecl "project" name (some modName)
