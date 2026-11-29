"""Curated statements, proof ingredients and layout of the Shannon blueprint."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Entry:
    key: str
    group: str
    title: str
    passage: str
    statement: str
    proof: str
    declarations: tuple[str, ...]
    column: int
    row: int
    dependencies: tuple[str, ...] = ()


GROUPS = {
    "information": "Entropy and equivocation",
    "coding": "Binary source coding",
    "counting": "Typical sequences and covering",
    "capacity": "Channel capacity",
    "transmission": "Reliable transmission",
    "fidelity": "Reproduction at fixed fidelity",
}

# Module and line for selected declarations in the immutable v0.3.0 release.
UPSTREAM = {
    "equivocation": [("InfoMeasures", 902, "jointEntropyOf_chain_rule_right"),
                     ("InfoMeasures", 1100, "mutualInfoOf_eq_entropyOf_sub_condEntropyOf")],
    "rounded": [("PrefixCodeLength", 83, "exists_isBinaryPrefixCode_length_eq_ceil"),
                ("PrefixCodeLength", 64, "natsToBits_entropy_le_expectedCodewordLength")],
    "optimal": [("PrefixCodeLength", 129, "isLeast_optimalPrefixLength")],
    "typicality": [("SemanticBridge/AEP", 262, "tendsto_prob_weakTypicalSet")],
    "cover-rate": [("TypicalSet", 60, "weakTypicalSet_mass_bounds"),
                   ("TypicalSet", 83, "card_weakTypicalSet_le")],
    "rows": [("SemanticBridge/Convexity", 949, "mutualInfo_channelJoint_eq_entropy_bind_sub_sum")],
    "figure-capacity": [("ChannelCapacity", 61, "channelCapacity_le_iff")],
    "reliable": [("SourceChannelSeparation", 35, "exists_sourceChannelCode_tendsto_errorProbability_zero"),
                 ("SourceChannelConverse", 76, "entropy_le_channelCapacity_of_tendsto_sourceChannelErrorProbability")],
    "capacity-boundary": [("SourceCodingAsymptotic", 150, "exists_blockSourceCode_tendsto_errorProbability_zero"),
                          ("OperationalCapacity", 66, "isAchievableRate_of_lt_channelCapacity"),
                          ("OperationalExpurgation", 33, "exists_expurgated_family_of_tendsto_errorProbability"),
                          ("Entropy", 137, "entropy_eq_zero_iff")],
    "fano": [("Fano", 570, "condEntropy_fano")],
    "minimum": [("StandardChannelCapacity", 174, "mutualInfo_channelJoint_binarySymmetricChannel_uniformOfFintype"),
                ("StandardChannelCapacity", 291, "channelCapacity_binarySymmetricChannel_bits")],
}

# A reference gives the public module and the name after ShannonCaseStudy.
ENTRIES = [
    Entry("equivocation", "information", "Information in one observation",
          "Part I §6 and Part II §§11–12 · corrected pp. 12, 19–21",
          "For two finite-valued observations, joint entropy is H(Y) + H(X | Y), and the information about X in Y is H(X) − H(X | Y). Both identities are in bits per observation. The underlying sample space may be infinite and carries a discrete probability mass function.",
          "Apply the released chain rule and mutual-information identity to the pushforward law of (X, Y). Divide each term by ln 2. When X is a fair bit and Y always equals zero, the received value has zero entropy and leaves one bit of uncertainty about X. The unused output has probability zero.",
          ("SC02Equivocation equivocationIdentitiesBits", "SC02EquivocationExample Checks.fairBitConditionalBits"), 0, 0),
    Entry("rounded", "coding", "Rounded prefix lengths",
          "Part I §9 · Theorem 9, second proof · corrected p. 17",
          "Let P be a distribution on length-n words over a finite alphabet, with n > 0. There exists a binary prefix code on the support of P that assigns each word w the length ⌈−log₂ P(w)⌉. The mean length of this code per source symbol lies in [H(P)/n, H(P)/n + 1/n), where H(P) is measured in bits per block.",
          "LeanInfoTheory constructs a code with these lengths via Kraft’s inequality and supplies the entropy lower bound for any prefix code. Dividing its mean length and both bounds by n puts the whole estimate in bits per symbol. Dependence between coordinates is allowed.",
          ("SC03PrefixEstimate roundedPrefixLengthPerSymbol",), 0, 0),
    Entry("repeated", "coding", "One fair bit repeated twice",
          "Finite example for the §9 estimate",
          "The words 00 and 11 each have probability one half. The rounded code and the optimal code both use one bit per block, or one half bit per source symbol.",
          "Push the fair-bit law through the map that repeats its input. Injectivity preserves entropy. Both supported words have rounded length one, and the released entropy lower bound shows a cheaper code is impossible.",
          ("SC01PrefixConsumer Checks.repeatedBitOptimalBounds", "SC03PrefixExamples Checks.repeatedBitPrefixRates"), 1, 1, ("rounded",)),
    Entry("optimal", "coding", "An attained optimum",
          "Finite-block consequence of the §9 estimate",
          "For a distribution P on length-n words over a finite alphabet, with n > 0, a binary prefix code on its support attains the minimum mean length. Per source symbol, this minimum lies in [H(P)/n, H(P)/n + 1/n) bits.",
          "Take the minimizer supplied by the released least-element theorem. Its cost is at most that of the rounded code. For a single bit with masses ¾ and ¼, rounded lengths have mean 5/4 bits, while one digit for each outcome gives the optimum of one bit.",
          ("SC03PrefixEstimate optimalPrefixLengthPerSymbol", "SC03PrefixExamples Checks.biasedOneBlockPrefixCosts"), 1, 0, ("rounded",)),
    Entry("ordering", "counting", "First crossing of a mass threshold",
          "Part I §7 · ordering before Theorem 4 · corrected pp. 13–14",
          "For a finite word law and 0 < q < 1, sort words by decreasing probability. The first prefix whose mass reaches or exceeds q contains the fewest words possible. Any ordering of ties gives the same count.",
          "At a fixed size k, the first k masses in descending order sum to at least as much as any k selected masses. Compare the sorted ranks of the competing set to the first k ranks. Applying this extremal inequality at the first crossing proves minimality.",
          ("SC04CoverCount prefixMass_max", "SC04CoverCount firstCoverCount_eq_minCoverCount"), 0, 0),
    Entry("typicality", "counting", "Two classes of words",
          "Part I §7 · finite iid version of Theorem 3 · corrected p. 13",
          "Draw each symbol independently from the same finite law p. For any ε > 0 and δ > 0, at every sufficiently large length n there is an exceptional set of probability less than ε. Every word w outside it has positive probability Pₙ(w), and −ln Pₙ(w)/n differs from H(p) by less than δ nats per symbol.",
          "Take the exceptional words to be the complement of the typical set. LeanInfoTheory’s finite iid asymptotic equipartition theorem says that, for the chosen δ, the probability of this typical set tends to one. Its complement therefore has probability below ε at every sufficiently large length.",
          ("SC04TypicalSequences iidTwoClasses",), 0, 1),
    Entry("cover-rate", "counting", "Growth of the covering count",
          "Part I §7 and Appendix 3 · finite iid version of Theorem 4 · corrected pp. 14, 30",
          "Fix 0 < q < 1. Let Mₙ(q) be the least number of length-n words whose total mass is at least q. For an iid source with symbol law p on a finite alphabet, ln Mₙ(q)/n tends to the one-symbol entropy H(p) in nats. At each length n, the first-crossing count in descending probability order equals Mₙ(q), so its natural logarithm divided by n also tends to H(p).",
          "Fix a typicality tolerance δ > 0. At all sufficiently large block lengths, the typical set has mass at least q, and every set of mass at least q contains typical words of total mass at least q/2. The upper bound on the probability of each typical word then gives an exponential lower bound on the number of words in any such cover. Each typical word has probability at least exp(−n(H(p) + δ)), so there are at most exp(n(H(p) + δ)) typical words. Since the typical set is itself a cover, the same upper bound holds for Mₙ(q). Take logarithms, divide by n and shrink the typicality tolerance. Shannon’s broader setting permits sources with memory.",
          ("SC04TypicalSequences iidCoverBounds", "SC04TypicalSequences tendsto_minCoverRate", "SC04TypicalSequences tendsto_firstCoverRate"), 1, 0, ("ordering", "typicality")),
    Entry("rows", "capacity", "Four channel rows",
          "Part II §16 · Figure 12a · corrected pp. 26–27",
          "Each of the four input symbols has two equiprobable outputs. Every row has entropy one bit. Under any input distribution, the mutual information in bits equals the output entropy in bits minus one.",
          "Write the transition law from the eight edges in the figure. Each row has entropy one bit. For an input prior p, the row at x contributes p(x) bits to the conditional output entropy, including zero when its input has zero mass. Summing gives one bit for any prior.",
          ("SC05Figure12aChannel Figure12a.row_entropy", "SC05Figure12aChannel Figure12a.mutualInfo_eq_outputEntropy_sub_log_two"), 0, 0),
    Entry("figure-capacity", "capacity", "Two capacity-achieving priors",
          "Part II §16 · Figure 12a · corrected p. 27",
          "The channel has capacity one bit per use. Uniform input attains it. Giving probability one half to each of the first and third inputs also attains it.",
          "A four-symbol output has entropy at most two bits. Subtract the one bit contributed by the rows to bound every prior by one bit. Both proposed priors give a uniform output, so each attains this bound.",
          ("SC05Figure12aCapacity Figure12a.capacity_bits", "SC05Figure12aCapacity Figure12a.uniform_attains", "SC05Figure12aCapacity Figure12a.firstThird_attains"), 1, 0, ("rows",)),
    Entry("symbol-error", "transmission", "Two error criteria",
          "Part II §13 · finite-block quantities for Theorem 11",
          "Block-error probability is the chance that at least one decoded symbol is wrong. At every positive block length, the expected fraction of incorrectly decoded symbols is at most the block-error probability. This comparison holds for any joint distribution of the source and decoded words. The Lean theorem proves it for the iid source and memoryless channel used here.",
          "Average the normalized Hamming distance over the source and channel outputs. It is zero for a correct block and at most one for any incorrect block. Summing this pointwise comparison under the same joint law bounds the expected fraction.",
          ("SC06SourceTransmission Theorem11.expectedSymbolErrorFraction", "SC06SourceTransmission Theorem11.expectedSymbolErrorFraction_bounds"), 0, 0),
    Entry("reliable", "transmission", "Transmission below capacity",
          "Part II §13 · strict-rate specialization of Theorem 11 · corrected pp. 22–24",
          "For a finite iid source and a finite memoryless channel with one use per source symbol, H < C gives one deterministic code family for which block error and expected symbol-error fraction both tend to zero. Vanishing block error implies H ≤ C.",
          "Use the released source–channel separation theorem to choose a single code family with vanishing block error. Squeeze the expected fraction for that same family between zero and the block error. Applying the released converse to a fair source and a constant channel rules out vanishing block error.",
          ("SC06SourceTransmission Theorem11.exists_codes_tendsto_block_and_symbol_error", "SC06TransmissionExamples Checks.Theorem11.fairBit_constant_no_vanishing_block_error"), 1, 0, ("symbol-error",)),
    Entry("capacity-boundary", "transmission", "Symbol error at capacity",
          "Part II §13, Theorem 11 · corrected pp. 22–24 · Part V §27, item 5, p. 49",
          "For a finite iid source and a finite memoryless channel with one use per source symbol, H = C admits one deterministic code family whose expected fraction of wrong symbols tends to zero along all block lengths. Together with the strict-rate result this gives symbol-error achievability whenever H ≤ C.",
          "For H = C > 0, use the whole channel block to protect a prefix. For each error tolerance, choose the protected fraction close enough to one that the omitted fraction leaves room for the coding errors. The source and channel codes for that prefix operate with a strict rate margin, so their errors tend to zero. Choosing a deterministic code of minimum expected symbol-error fraction at each length gives one family that meets every tolerance. At H = C = 0, the source is deterministic.",
          ("SC08CapacityBoundary Theorem11.exists_codes_tendsto_symbol_error_of_eq",
           "SC08CapacityBoundary Theorem11.exists_codes_tendsto_symbol_error_of_le"),
          2, 0, ("reliable",)),
    Entry("flip-first", "transmission", "A single wrong coordinate",
          "Worked example for the two error criteria",
          "Send fair iid bits through a noiseless binary channel, use the identity encoder, and flip the first decoded symbol. For n > 0 the expected fraction of errors is 1/n and the probability of a block error is one.",
          "The source and channel output words coincide before decoding. Flipping the first coordinate changes exactly one position in every word. The finite formulas give the limits zero for the expected fraction and one for block error.",
          ("SC01ChannelConsumer Checks.binaryIdentityChannel", "SC06TransmissionExamples Checks.Theorem11.flipFirst_errors", "SC06TransmissionExamples Checks.Theorem11.flipFirst_limits"), 1, 1, ("symbol-error",)),
    Entry("fano", "fidelity", "A lower bound at exact distortion",
          "Part V §§27–28 · mismatch loss and fixed fidelity · corrected pp. 49–50",
          "Fix a fair source bit X. For any binary reconstruction Y with Pr[X ≠ Y] = d, the mutual information in bits is at least 1 − h₂(d). Here h₂ is binary entropy in bits.",
          "Use Y itself to estimate X. Its error probability is d, so the binary Fano inequality gives H(X | Y) ≤ h₂(d) in bits. Since H(X) = 1, subtracting the conditional entropy from H(X) gives the information bound.",
          ("SC07FairBitFidelity FairBitFidelity.distortion", "SC07FairBitFidelity FairBitFidelity.lowerBound"), 0, 0),
    Entry("minimum", "fidelity", "Attainment by symmetric flips",
          "Part V §28 · one-symbol evaluation of the fixed-fidelity minimum",
          "Fix 0 ≤ d ≤ 1. Among all binary reconstructions of a fair bit with mismatch probability exactly d, the least mutual information is 1 − h₂(d) bits per source symbol. Flipping the input with probability d independently of its value attains the minimum.",
          "The channel flips either input with probability d. Since the input is fair, the mismatched pairs (0, 1) and (1, 0) each have joint probability d/2. Their probabilities sum to the required distortion d. The released uniform-input information formula yields 1 − h₂(d), and the lower bound applies to every competing reconstruction.",
          ("SC07ExactDistortion FairBitFidelity.distortion_offDiagonal", "SC07ExactDistortion FairBitFidelity.attainedMinimum"), 1, 0, ("fano",)),
    Entry("endpoints", "fidelity", "Copy, output zero or complement",
          "Evaluations at d = 0, ½ and 1",
          "At exact mismatch probability 0, copying the fair input bit attains the one-bit minimum. At ½, a constant output attains the minimum of zero bits. At 1, every admissible binary reproduction complements the input and carries one bit.",
          "Evaluate the exact minimum using the endpoint and midpoint values of binary entropy. At distortion one, the two off-diagonal masses must exhaust the fair source law. Each row therefore flips with probability one. A constant output is independent of the source and misses exactly half the time.",
          ("SC07FidelityChecks Checks.FairBitFidelity.minimumAtZero", "SC07FidelityChecks Checks.FairBitFidelity.minimumAtHalf", "SC07FidelityChecks Checks.FairBitFidelity.minimumAtOne", "SC07FidelityChecks Checks.FairBitFidelity.complement_of_distortion_one", "SC07FidelityChecks Checks.FairBitFidelity.constantFalse_distortion_information"), 2, 0, ("minimum",)),
]
