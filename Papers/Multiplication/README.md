# On a Multiplication Tensor Associated with a Probability Space

Scott R. Konzem · [Geometry of Information](../../README.md)

## Two signs

Let $P$ give probability $1/4$ to each of the four possible values
$(+,+),(+,-),(-,+),(-,-)$ of a pair of signs $(X,Y)$. Consider two
further laws with likelihood ratios

$$
\frac{dL}{dP}=1-\frac{XY}{2},\qquad
\frac{dQ_\varepsilon}{dP}=1+\frac{XY}{2}+\varepsilon(2X-Y).
$$

At $\varepsilon=0$, both ratios depend only on $XY$. Knowing $X+Y$ or
$X-Y$ suffices to recover $XY$, so either statistic is sufficient for the
three laws. Neither is complete. For $0<\varepsilon\le 1/50$, both are
complete and neither is sufficient. In fact a statistic is complete
exactly when it gives the same value to at least two outcomes, and
sufficient exactly when it distinguishes all four.

Take $Q=Q_{1/50}$. The values of $dQ/dP$ in the order above are
$1.52,0.56,0.44,1.48$. Since they are distinct, conditioning on this ratio
recovers the indicator of $(+,+)$ exactly. Projecting the same indicator
onto the linear span of $1,dL/dP,dQ/dP$ gives

$$
1_{\{(+,+)\}}-\frac{3}{20}(X+2Y).
$$

At $(-,+)$ this is $-3/20$, where the conditional probability is zero.

Suppose instead that we want to predict $dQ/dP$ from a statistic with at
most three values. The difference $X-Y$ groups the two equal-sign
outcomes together. Predicting $1.50$ there and keeping $0.56$ and $0.44$
on the other outcomes gives mean squared error $1/5000$ under $P$.
Among all such statistics and all decoders this prediction is uniquely
optimal. The labels of the three values are immaterial.

[TwoSigns.lean](../../GeometryOfInformation/Examples/TwoSigns.lean)
uses direct finite definitions of expectation, completeness and sufficiency.
Its proofs are independent of the general measure-theoretic results.

## The statistical multiplication tensor

In [Products.lean](../../GeometryOfInformation/Multiplication/Products.lean),
`Multiplication.statisticalMultiplicationTensor μ X Y Z` denotes
$\mathcal S_\mu(X,Y,Z)=\int XYZ\,d\mu$ for an integrable product.
For the two independent fair signs above, taking the third argument
to be $1$ gives $0$. Taking it to be $XY$ gives $1$, since $(XY)^2=1$.

The product criteria pair $XY\in L^2$ with a test function $Z\in L^2$.
This ensures that the integral exists. The two statements in
`Challenge.lean` and `Solution.lean` that use the tensor spell out the
integral so that the statements can be read independently of the library.

## Appendix B

[Challenge.lean](../../Challenge.lean) states the three results using
only Mathlib definitions and leaves the proofs as placeholders.
[Solution.lean](../../Solution.lean) proves them by the following library
theorems. Names are relative to `GeometryOfInformation`.

| Statement in `Solution.lean` | Library proof |
| --- | --- |
| `ConditionalExpectation.event_indicator_criteria` | [`ConditionalExpectation.recognition_operator`](../../GeometryOfInformation/ConditionalExpectation/Recognition.lean) |
| `Multiplication.finite_partition_criterion` | [`Multiplication.finite_partition_iff`](../../GeometryOfInformation/Multiplication/FinitePartitions.lean) |
| `Likelihood.finite_complete_sufficiency_criterion` | [`Likelihood.exists_complete_sufficient_iff`](../../GeometryOfInformation/Likelihood/FiniteStatistics.lean) |

### Recognizing conditional expectation

Let $\Pi$ be an orthogonal projection on real $L^2(P)$ fixing $1$, with
range $V$. For each event $A$ put $p_A=\Pi 1_A$, $v_A=p_A-p_A^2$ and
$e(A)=\lVert 1_A-p_A\rVert_2^2$. On any probability space,
there is a sub-σ-algebra $\mathcal G$ for which
$\Pi X=\mathbb E[X\mid\mathcal G]$ almost surely for every $X\in L^2(P)$
exactly when any one of the following tests holds for all events.

- $v_A\ge 0$, equivalently $0\le p_A\le 1$.
- $v_A\in V$.
- $e(A\cup B)\le e(A)+e(B)$ whenever $A$ and $B$ are disjoint.
- $(1_A-p_A)^2\in L^2(P)$ and $\Pi((1_A-p_A)^2)=v_A$.

In Proposition 1, condition (1) is the operator identity, called `C` in
Lean. The first two equivalences in `event_indicator_criteria` give the
two forms of (2). The others give (3), (4) and (5) in order.

For disjoint events $e(A)+e(B)-e(A\cup B)=2\langle 1_A,p_B\rangle$.
Splitting overlapping events extends the sign test to all pairs.
For the step from $v_A\in V$ to positivity, the paper appeals to Rota's
averaging theorem. Lean derives $p_Ap_B\in V$ and tests against events
to show that $p_A U=\Pi(1_A U)$ for $U\in V$. Hence multiplication by
$p_A$ is contractive on $V$. Iteration from $1$ bounds every power in
$L^2$, giving $p_A\le 1$. Applying this to the complement gives $p_A\ge 0$.
Lean then deduces the averaging criterion as a corollary.

The proof first identifies the range as $L^2(\mathcal G)$.
The lemma `isConditional_iff_operator` gives the equivalence with the
operator statement in Proposition 1. In particular, if even one pair
$X,Y\in V$ has $XY\in L^2(P)$ outside $V$, some projected indicator is
negative on a set of positive probability.

### Finite partitions

Let $V$ be a $k$-dimensional subspace of $L^2(P)$ containing $1$.
If $V$ is closed under multiplication, it consists of all functions of
a statistic with exactly $k$ cells of positive probability. When
$V\subset L^4(P)$, closure is equivalent to $\mathbb E_P[XYW]=0$
for all $X,Y\in V$ and $W\in V^\perp$.

Appendix B uses the linear dependence of $1,W,\ldots,W^k$ to show
that each basis function $W$ takes only finitely many values almost
surely. Section 13 then gives the cell indicators by interpolation.

The Lean proof uses an orthogonality argument of
[Attal and Émery (1994), pp. 261 and 268–269](https://www.numdam.org/item/SPS_1994__28__256_0.pdf#page=7).
Evaluate an orthonormal basis $f_1,\ldots,f_k$ at each outcome to
obtain a vector $r$. Since $1$ belongs to $V$, the vector is nonzero
almost surely. Multiplication by $f_i$ maps $V$ into itself
and has a symmetric matrix in this basis. Expanding each $f_i f_j$
in the basis shows that, almost surely, $r$ is an eigenvector
with eigenvalue $f_i$. Two distinct rows differ in some coordinate
$i$, so they are orthogonal.

For each row $a$ outside the exceptional null set,
the indicator of its cell is $\langle a,r\rangle/\lVert a\rVert^2$ almost
surely. Its squared $L^2$ norm is $1/\lVert a\rVert^2$ by orthonormality.
This is the probability of the cell.

For example, the functions of $X+Y$ under the uniform law above have
orthonormal basis $1,(X+Y)/\sqrt{2},XY$. At $X+Y=2,0,-2$ the squared
row lengths are $4,2,4$, giving cell probabilities $1/4,1/2,1/4$.

### Finite complete sufficiency

Let $P$ belong to a family of probability laws $P_\theta$. The paper
assumes common null sets. The formal result requires only that
$P_\theta\ll P$ for each $\theta$. Assume the ratios $dP_\theta/dP$
belong to $L^2(P)$ and their linear span $R$ is finite dimensional
and lies in $L^4(P)$. A finite-valued complete sufficient statistic exists exactly when

$$
\mathbb E_P[XYW]=0 \qquad (X,Y\in R,\ W\in R^\perp).
$$

For a finite statistic $T$, sufficiency means that the reference
conditional probabilities given $T$ work under every law. Completeness
means that any function of $T$ with mean zero under every law vanishes
$P$-almost surely. Together these say that the functions of $T$ span
exactly $R$. The partition criterion then gives exactly $\dim R$ cells
of positive $P$-probability.

## Proof modules

| Namespace within `GeometryOfInformation` | Module | Selected results |
| --- | --- | --- |
| `Examples.TwoSigns` | [TwoSigns](../../GeometryOfInformation/Examples/TwoSigns.lean) | `classify_statistics`, `sum_difference_criteria`, `both_eq_polynomial`, `projection_negative`, `loss_difference`, `optimal_three_values` |
| `Multiplication` | [Products](../../GeometryOfInformation/Multiplication/Products.lean) | `mem_closure_iff`, `mul_closed_iff` |
| | [Observations](../../GeometryOfInformation/Multiplication/Observations.lean) | `factors_iff`, `eq_condExp_iff`, `independent_iff` |
| | [FinitePartitions](../../GeometryOfInformation/Multiplication/FinitePartitions.lean) | `exists_finite_partition`, `finite_partition_iff`, `row_indicator_and_probability` |
| `ConditionalExpectation` | [Lattice](../../GeometryOfInformation/ConditionalExpectation/Lattice.lean) | `exists_lpMeas_iff_closed_unital_sup` |
| | [Positive](../../GeometryOfInformation/ConditionalExpectation/Positive.lean) | `exists_lpMeas_iff_nonneg_indicators`, `exists_negative_projection_of_missing_product` |
| | [Recognition](../../GeometryOfInformation/ConditionalExpectation/Recognition.lean) | `isConditional_iff_subadditive`, `multiplier_le_one`, `recognition`, `isConditional_iff_operator`, `recognition_operator` |
| | [Averaging](../../GeometryOfInformation/ConditionalExpectation/Averaging.lean) | `isConditional_of_averaging`, `squaredError_eq_integral_eventVariance` |
| `Likelihood` | [Ratios](../../GeometryOfInformation/Likelihood/Ratios.lean) | `observed_ratio_eq_condExp`, `pearson_loss_eq_integral_sq` |
| | [Sufficiency](../../GeometryOfInformation/Likelihood/Sufficiency.lean) | `sufficiency_iff` |
| | [Completeness](../../GeometryOfInformation/Likelihood/Completeness.lean) | `complete_sufficient_iff`, `common_condExp_iff` |
| | [Ancillarity](../../GeometryOfInformation/Likelihood/Ancillarity.lean) | `ancillary_iff`, `basu` |
| | [FiniteStatistics](../../GeometryOfInformation/Likelihood/FiniteStatistics.lean) | `finite_complete_sufficient_iff`, `exists_complete_sufficient_iff` |
