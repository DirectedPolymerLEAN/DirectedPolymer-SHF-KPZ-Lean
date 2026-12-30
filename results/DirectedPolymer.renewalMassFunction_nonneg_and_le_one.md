# Theorem 9.12 · Renewal mass bounds for kernels with row sums at most one

[Numbered index](../numbers.html#n9.12) · [DP, Theorem 9.12]

Reader’s guide · Renewal equations and second moments · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalMassFunction_nonneg_and_le_one
```

[Dependency map](../maps/DirectedPolymer.renewalMassFunction_nonneg_and_le_one.html) · [Text](../maps/DirectedPolymer.renewalMassFunction_nonneg_and_le_one.md) · [Data](../maps/DirectedPolymer.renewalMassFunction_nonneg_and_le_one.json)

## Mathematical statement

**Assumptions**

Assume that each row of the renewal kernel is nonnegative and summable, with sum at most one.

The renewal mass lies between zero and one for every starting time and every nonnegative duration.

## Comparison with the literature

**Deduction**

The total masses follow from normalization, a geometric series for a defective kernel or a first-gap bound for row sums at most one.

[Compare by topic](../comparisons.html#n9.12)

## Setting and notation

- A positive gap r takes the starting time m to m + r. Homogeneous weights depend only on r. Renewal mass includes the empty sequence at zero elapsed time.

## Scope

- The weights may depend on the starting time. A row sum of one is allowed. At zero elapsed time the renewal mass is one.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.BasicRenewalEstimates.RenewalMassBound

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Renewal.BasicEstimates
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem renewalMassFunction_nonneg_and_le_one : (
∀ (K : ℕ → ℕ+ → ℝ),
  (∀ i r, 0 ≤ K i r) → (∀ i, Summable (K i)) →
  (∀ i, (∑' r : ℕ+, K i r) ≤ 1) →
  ∀ (m n : ℕ) (hmn : m ≤ n),
    0 ≤ renewalMassFunction K m n hmn ∧ renewalMassFunction K m n hmn ≤ 1
)
```

## Related results

- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · Renewal equations and second moments
- [Theorem 4.20 · Tail of a defective renewal measure](../results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md) · Second moments and convergence
- [Theorem 9.25 · Renewal mass at the starting time](../results/DirectedPolymer.renewalMassFunction_self.md) · Renewal equations and second moments
- [Theorem 9.11 · Total mass of the normalized tilted kernel](../results/DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum.md) · Renewal equations and second moments
- [Theorem 9.2 · Total renewal mass for a defective renewal law](../results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md) · Renewal equations and second moments

## Cite this result

[DP, Theorem 9.12] · `\cite[Theorem~9.12]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 9.12 in the bibliography](../bibliography.html?q=9.12)

- [Matthias Birkner, Rongfeng Sun · (4.8)–(4.9), p. 429, and Proposition A.1, p. 440 (BS10)](../bibliography.html#BS10-sc)
- [S. P. Lalley · §1 and §4.1, equation (13), PDF pp. 1 and 6 (Lal)](../bibliography.html#Lal-sa)

For a normalized tilt divide by the finite positive total mass. For a defective homogeneous kernel the total weights of successive powers form a geometric series, including the zeroth power. The first-gap decomposition also treats row sums at most one.

**Comparison** · S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf)

§1 and §4.1, equation (13), PDF pp. 1 and 6

The starting comparison uses an ordinary renewal law. A kernel of total mass below one requires a separate bound.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

(4.8)–(4.9), p. 429, and Proposition A.1, p. 440

The paper uses a renewal estimate in a pinning model. The present convolution or mass identity uses its own gap weights and includes the empty sequence at the starting time.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. P. Lalley**. Renewal Theory. University of Chicago notes · §1 and §4.1, equation (13), PDF pp. 1 and 6. Passage checked. The scalar renewal equation convolves a forcing term and a homogeneous interarrival law on positive gaps. Compare the first-gap decomposition. The library also admits dependence on the starting time, defective kernels, comparison inequalities and an explicit finite partial-sum bound. These require additional arguments.

- S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [Passage](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf#page=6)

**M. Birkner and R. Sun**. Annealed vs Quenched Critical Points for a Random Walk Pinning Model. Journal, (4.8)–(4.9), p. 429, (4.14), p. 430, (4.16)–(4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441. Passage checked. Birkner and Sun use a change of law in (4.14). Formula (4.17) counts positive renewal times. Proposition A.1 counts the renewal at zero too. For penalty a this multiplies the transform by exp(−a). That factor tends to one for the decreasing penalties in the proposition. The library also gives explicit finite-time bounds. The paper assumes mass asymptotic to a constant times r⁻². The library also handles a quadratic upper bound. The continuous version is outside this comparison.

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

## Proof idea

Induct on the duration using the first-gap decomposition. Each remaining mass is at most one by induction, so the sum is bounded by the row sum at the starting time. Nonnegativity follows from the convolution expansion.

## Lean implementation

Several convolution and tilt arguments adapt Google DeepMind’s formal-papers project. The source notes distinguish adaptations from later uses.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/renewals.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.renewalMassFunction_nonneg_and_le_one.json)
