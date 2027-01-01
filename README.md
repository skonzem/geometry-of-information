# Geometry of Information

This library contains Lean 4 proofs accompanying Scott R. Konzem’s work on
the geometry of information. The modules are organized by mathematical
subject. Each paper has a guide to the results proved here and to any
differences between the paper and the formal statements.

## Papers

**[On a Multiplication Tensor Associated with a Probability Space](Papers/Multiplication/README.md)**

The real functions of a finite-valued statistic form a linear space that
contains the constants and is closed under multiplication. Conversely,
every finite-dimensional subspace of real $L^2$ with these properties
consists of all functions of such a statistic, up to almost sure equality.
Applied to a span of likelihood ratios, this gives a criterion for the
existence of a finite-valued complete sufficient statistic. A separate
result characterizes conditional expectation by subadditivity of the
mean squared prediction error on disjoint events.

## Library

| Subject | Contents |
| --- | --- |
| [Multiplication](GeometryOfInformation/Multiplication) | Products of random variables, functions of an observation, finite partitions |
| [Conditional expectation](GeometryOfInformation/ConditionalExpectation) | Orthogonal projections, positivity, prediction errors, averaging |
| [Likelihood](GeometryOfInformation/Likelihood) | Likelihood ratios, sufficiency, completeness, ancillarity |
| [Examples](GeometryOfInformation/Examples) | Two signs under different probability laws |

Import `GeometryOfInformation` for the full library or select an individual
module. For example, the following displays the statistical multiplication
tensor, the condition for closure under multiplication and the criterion
for recognizing conditional expectation from prediction errors.

```lean
import GeometryOfInformation.Multiplication.Products
import GeometryOfInformation.ConditionalExpectation.Recognition

open GeometryOfInformation

#check Multiplication.statisticalMultiplicationTensor
#check Multiplication.mul_closed_iff
#check ConditionalExpectation.isConditional_iff_subadditive
```

## Building and checking the proofs

With Git and elan installed, run `lake build` from the repository root.
[lean-toolchain](lean-toolchain) selects the Lean version and
[lake-manifest.json](lake-manifest.json) pins Mathlib and its dependencies.

The default build includes the [library](GeometryOfInformation.lean)
and [Solution.lean](Solution.lean). The latter proves the statements in
[Challenge.lean](Challenge.lean), which uses only Mathlib and leaves the
proofs as intentional `sorry` placeholders. The default build excludes
the challenge.

To run the [CI checks](.github/workflows/check.yml) locally, install
Python 3 and PyYAML and run `python3 scripts/check_targets.py`. This
checks that [formalization.yaml](formalization.yaml) and
[comparator.json](comparator.json) list the same results, compares the
theorem types in Lean, and audits the axioms used by the library and
solution.

## Citation and license

To cite the software, use [CITATION.cff](CITATION.cff) and identify the
release or commit you used. The code is available under the
[Apache License 2.0](LICENSE).

The author developed the statistical formulation and directed the
investigation. Generative AI, including OpenAI’s Codex, contributed
substantially to the mathematics, proof development, Lean formalization
and writing.
