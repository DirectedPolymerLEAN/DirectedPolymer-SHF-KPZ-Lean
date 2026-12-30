# Theorem 9.2 · Total renewal mass for a defective renewal law

[Numbered index](../numbers.html#n9.2) · [DP, Theorem 9.2]

Reader’s guide · Renewal equations and second moments · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one
```

[Dependency map](../maps/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.html) · [Text](../maps/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md) · [Data](../maps/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.json)

## Mathematical statement

**Assumptions**

A positive gap advances the time by at least one. Homogeneous weights are independent of the starting time. Defective weights here are nonnegative with sum strictly less than one.

For homogeneous nonnegative weights with total mass strictly less than one, the total renewal mass is the reciprocal of one minus that mass.

## Comparison with the literature

**Deduction**

The total masses follow from normalization, a geometric series for a defective kernel or a first-gap bound for row sums at most one.

[Compare by topic](../comparisons.html#n9.2)

## Setting and notation

- A positive gap r takes the starting time m to m + r. Homogeneous weights depend only on r. Renewal mass includes the empty sequence at zero elapsed time.

## Scope

- The mass at zero elapsed time includes the empty sequence. A normalized exponential tilt requires a finite positive normalizing sum.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.BasicRenewalEstimates.DefectiveRenewalTotal

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Renewal.BasicEstimates
```

## Sum renewal masses from any initial time

Use the homogeneous gap weights at every time. The sum over elapsed time includes zero. Keep both summability and the value of the sum.

```lean
import DirectedPolymer.Renewal.BasicEstimates

open DirectedPolymer

example (q : ℕ+ → ℝ) (hq : ∀ j, 0 ≤ q j) (hs : Summable q)
    (h : (∑' j : ℕ+, q j) < 1) (m : ℕ) :
    let u := fun n : ℕ =>
      renewalMassFunction (fun _ j => q j) m (m + n) (Nat.le_add_right m n)
    Summable u ∧ (∑' n : ℕ, u n) = 1 / (1 - ∑' j : ℕ+, q j) := by
  exact renewalMassFunction_summable_and_tsum_of_tsum_lt_one q hq hs h m
```

## Sum all renewal masses from the origin

Take a defective gap law and a starting time of zero. Keep the atom of mass one at the origin.

```lean
import DirectedPolymer.Renewal.BasicEstimates

open DirectedPolymer

example (q : ℕ+ → ℝ) (hq : ∀ j, 0 ≤ q j) (hs : Summable q)
    (h : (∑' j : ℕ+, q j) < 1) :
    (∑' n : ℕ, renewalMassFunction (fun _ j => q j) 0 n (Nat.zero_le n)) =
      1 / (1 - ∑' j : ℕ+, q j) := by
  simpa only [Nat.zero_add] using
    (renewalMassFunction_summable_and_tsum_of_tsum_lt_one q hq hs h 0).2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem renewalMassFunction_summable_and_tsum_of_tsum_lt_one : (
∀ (p : ℕ+ → ℝ), (∀ r, 0 ≤ p r) → Summable p →
  (∑' r : ℕ+, p r) < 1 → ∀ m : ℕ,
    Summable (fun ℓ : ℕ =>
      renewalMassFunction (fun _ r => p r) m (m + ℓ) (Nat.le_add_right m ℓ)) ∧
    (∑' ℓ : ℕ,
      renewalMassFunction (fun _ r => p r) m (m + ℓ) (Nat.le_add_right m ℓ)) =
        1 / (1 - ∑' r : ℕ+, p r)
)
```

## Related results

- [Theorem 4.20 · Tail of a defective renewal measure](../results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md) · Second moments and convergence
- [Theorem 9.31 · Summability from a renewal inequality](../results/DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality.md) · Renewal equations and second moments
- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · Renewal equations and second moments
- [Theorem 9.25 · Renewal mass at the starting time](../results/DirectedPolymer.renewalMassFunction_self.md) · Renewal equations and second moments
- [Theorem 9.12 · Renewal mass bounds for kernels with row sums at most one](../results/DirectedPolymer.renewalMassFunction_nonneg_and_le_one.md) · Renewal equations and second moments

## Cite this result

[DP, Theorem 9.2] · `\cite[Theorem~9.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 9.2 in the bibliography](../bibliography.html?q=9.2)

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

Sum first over durations for each number of gaps. Nonnegativity permits the interchange of sums. The total mass for a fixed number of gaps is the corresponding power of the gap mass, so the remaining series is geometric and includes the empty sequence.

## Lean implementation

Several convolution and tilt arguments adapt Google DeepMind’s formal-papers project. The source notes distinguish adaptations from later uses.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/renewals.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.json)
