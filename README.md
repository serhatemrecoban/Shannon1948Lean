# A Mathematical Theory of Communication in Lean

Selected results from Claude E. Shannon’s 1948 paper, formalized in Lean 4 by a project led by Serhat Emre Coban. The project builds on [LeanInfoTheory v0.3.0](https://github.com/serhatemrecoban/LeanInfoTheory/releases/tag/v0.3.0). The [project website](https://serhatemrecoban.github.io/Shannon1948Lean/) includes a [proof blueprint](https://serhatemrecoban.github.io/Shannon1948Lean/blueprint/), a [searchable Lean API](https://serhatemrecoban.github.io/Shannon1948Lean/api/), and [notes on the editions](https://serhatemrecoban.github.io/Shannon1948Lean/discussion.html).

## What is formalized

| Passage | Formal result |
| --- | --- |
| §§6, 11–12 · Equivocation | The chain rule and the mutual-information identity for two finite observations, including an observation with zero probability. [Lean source](SC02Equivocation.lean) |
| §9 · Second proof of Theorem 9 | For an arbitrary finite block law of length *n* > 0, a binary prefix code realizes the rounded lengths on the support. Its overhead above entropy per symbol is at least zero and strictly less than 1/*n* bits per symbol. The attained optimum obeys the same bounds. [Lean source](SC03PrefixEstimate.lean) |
| §7 · Theorems 3–4 | For finite iid symbols, typical words carry nearly all probability and the logarithm of the smallest count covering a fixed mass, divided by block length, tends to entropy. At each finite length, sorting words by probability attains the minimum. [Typicality](SC04TypicalSequences.lean) · [Finite ordering](SC04CoverCount.lean) |
| §16 · Figure 12a | The four-input channel has capacity one bit per use. Uniform input and an equal mixture of the first and third inputs both attain it. [Lean source](SC05Figure12aCapacity.lean) |
| §13 · Theorem 11 | With one use of a finite memoryless channel per iid source symbol, the expected fraction of wrong symbols can tend to zero whenever entropy is at most capacity. Strictly below capacity one family also achieves vanishing whole-block error. [Equality and H ≤ C](SC08CapacityBoundary.lean) · [Strict-rate theorem](SC06SourceTransmission.lean) · [Converse and examples](checks/SC06TransmissionExamples.lean) |
| Corrected §§27–28 · Fidelity | For a fair source bit, the minimum mutual information at exact mismatch probability *d* is 1 − *h*₂(*d*) bits per symbol. The binary symmetric channel with crossover probability *d* attains it for every *d* from zero to one. [Lean source](SC07ExactDistortion.lean) |

Historical source and channel models can have memory. The [results index](https://serhatemrecoban.github.io/Shannon1948Lean/results.html) gives the assumptions and units for each selection. The fidelity result evaluates Shannon’s minimum for one symbol. His operational fidelity theorem and continuous Gaussian results lie outside this selection.

## Build and check

Install [elan](https://github.com/leanprover/elan) and run these commands from a clone of this repository. The committed toolchain selects Lean 4.33.1. The Lake manifest pins LeanInfoTheory to `d12af2d34d49ee493f55c8924cebff815b2953be` and mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
git clone https://github.com/serhatemrecoban/Shannon1948Lean.git
cd Shannon1948Lean
lake exe cache get --cache-from=master,legacy
lake --wfail build
lake --wfail lean tools/validation/SC01Axioms.lean -- -DwarningAsError=true
```

The default build compiles all project modules, including the worked examples in [checks](checks). The axiom audit examines every project-owned constant in those modules. The [standalone examples](examples) exercise the public statements, including equality at zero and positive capacity.

```sh
lake --wfail lean examples/SC08Step01Types.lean -- -DwarningAsError=true
```

The website is static HTML in [site](site). After building Lean, use Python 3.11 or later to compare the API with the compiler, reproduce the blueprint, and check the site links.

```sh
python3 -B tools/public_api.py --check
python3 -B tools/public_blueprint/generate.py --check
python3 -B tools/check_site.py
```

## Sources and citation

Claude E. Shannon. “A Mathematical Theory of Communication.” *Bell System Technical Journal*, vol. 27 (1948). The formalization follows the combined corrected edition. The publisher records below give the original journal pagination and provide access through subscribing institutions. [July, no. 3, pp. 379–423](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x) · [October, no. 4, pp. 623–656](https://doi.org/10.1002/j.1538-7305.1948.tb00917.x)

Cite Shannon for the paper and cite this repository with its commit for the software. [Software citation](CITATION.cff) · [Authorship and attribution](AUTHORS.md)
