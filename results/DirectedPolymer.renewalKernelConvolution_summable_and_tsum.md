# Theorem 9.9 · Total mass of a convolution power

[Numbered index](../numbers.html#n9.9) · [DP, Theorem 9.9]

Reader’s guide · Renewal equations and second moments · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalKernelConvolution_summable_and_tsum
```

[Dependency map](../maps/DirectedPolymer.renewalKernelConvolution_summable_and_tsum.html) · [Text](../maps/DirectedPolymer.renewalKernelConvolution_summable_and_tsum.md) · [Data](../maps/DirectedPolymer.renewalKernelConvolution_summable_and_tsum.json)

## Mathematical statement

**Assumptions**

A positive gap advances the time by at least one. Homogeneous weights are independent of the starting time. Defective weights here are nonnegative with sum strictly less than one.

For summable real gap weights independent of the starting time, the convolution of order k is summable over all lengths. Its sum is the kth power of the sum of the gap weights.

## Comparison with the literature

**Deduction**

Positive gaps make the exponential factors multiply under convolution. For a comparison of products use nonnegative factors, and for signed sums check absolute summability.

[Compare by topic](../comparisons.html#n9.9)

## Setting and notation

- A positive gap r takes the starting time m to m + r. Homogeneous weights depend only on r. Renewal mass includes the empty sequence at zero elapsed time.

## Scope

- The mass at zero elapsed time includes the empty sequence. A normalized exponential tilt requires a finite positive normalizing sum.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.BasicRenewalEstimates.ConvolutionTotal

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Renewal.BasicEstimates
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem renewalKernelConvolution_summable_and_tsum : (
∀ (p : ℕ+ → ℝ), Summable p → ∀ (k m : ℕ),
  Summable (fun ℓ : ℕ =>
    renewalKernelConvolution (fun _ r => p r) k m (m + ℓ) (Nat.le_add_right m ℓ)) ∧
  (∑' ℓ : ℕ,
    renewalKernelConvolution (fun _ r => p r) k m (m + ℓ) (Nat.le_add_right m ℓ)) =
      (∑' r : ℕ+, p r) ^ k
)
```

## Related results

- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · Renewal equations and second moments
- [Theorem 4.20 · Tail of a defective renewal measure](../results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md) · Second moments and convergence
- [Theorem 9.25 · Renewal mass at the starting time](../results/DirectedPolymer.renewalMassFunction_self.md) · Renewal equations and second moments
- [Theorem 9.8 · Comparison of convolution powers](../results/DirectedPolymer.renewalKernelConvolution_mono.md) · Renewal equations and second moments
- [Theorem 9.10 · Summability under a nonpositive tilt](../results/DirectedPolymer.summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos.md) · Renewal equations and second moments

## Cite this result

[DP, Theorem 9.9] · `\cite[Theorem~9.9]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 9.9 in the bibliography](../bibliography.html?q=9.9)

- [Matthias Birkner, Rongfeng Sun · (4.8)–(4.9), p. 429, and Proposition A.1, p. 440 (BS10)](../bibliography.html#BS10-sc)
- [S. P. Lalley · §1 and §4.1, equation (13), PDF pp. 1 and 6 (Lal)](../bibliography.html#Lal-sa)

These are identities and comparisons for sums over gap sequences. Exponential factors combine by adding gap lengths. Nonnegative products preserve order. For signed weights, summability is needed when summing the convolution over all lengths.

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

Homogeneity removes the starting time. Absolute summability permits summing first over the added gap and then over the remaining duration. Each convolution multiplies the previous total by the sum of the gap weights.

## Lean implementation

Several convolution and tilt arguments adapt Google DeepMind’s formal-papers project. The source notes distinguish adaptations from later uses.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/renewals.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.renewalKernelConvolution_summable_and_tsum.json)
