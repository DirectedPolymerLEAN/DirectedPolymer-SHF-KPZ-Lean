# Theorem 9.16 · Bounds on the renewal count transform

[Numbered index](../numbers.html#n9.16) · [DP, Theorem 9.16]

Reader’s guide · Renewal equations and second moments · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one
```

[Dependency map](../maps/DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one.html) · [Text](../maps/DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one.md) · [Data](../maps/DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one.json)

## Mathematical statement

**Assumptions**

Let the gaps be independent with a common law K on the positive integers. The count excludes the initial time and includes renewals exactly at the horizon.

The transform is strictly positive at every finite horizon for any real penalty. It is at most one for a nonnegative penalty.

## Comparison with the literature

**Choice of convention**

Birkner and Sun count positive renewals in (4.17) but include time zero in the appendix. Including zero multiplies the transform by the exponential of minus the penalty.

[Compare by topic](../comparisons.html#n9.16)

## Setting and notation

- A renewal occurs at each successive sum of the positive gaps. The count at horizon n includes a renewal at n and omits the starting time.

## Scope

- Birkner and Sun count the initial time as well. For penalty a their discrete transform is exp(−a) times this one.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.RenewalCounts.PositiveAndBounded

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Renewal.Counts
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem renewalCountLaplaceTransform_pos_and_le_one : (
∀ (K : PMF ℕ+) (a : ℝ) (n : ℕ),
  0 < renewalCountLaplaceTransform K a n ∧
    (0 ≤ a → renewalCountLaplaceTransform K a n ≤ 1)
)
```

## Related results

- [Theorem 9.21 · Transform bound from a fractional gap moment](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md) · Renewal equations and second moments
- [Theorem 9.22 · Transform bound from a truncated gap mean](../results/DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.md) · Renewal equations and second moments
- [Theorem 9.24 · Transform decay under power-law gap asymptotics](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md) · Renewal equations and second moments
- [Theorem 9.15 · Renewal count transform at zero time or zero penalty](../results/DirectedPolymer.renewalCountLaplaceTransform_initial_values.md) · Renewal equations and second moments
- [Theorem 9.17 · Monotonicity of the renewal count transform in time](../results/DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon.md) · Renewal equations and second moments

## Cite this result

[DP, Theorem 9.16] · `\cite[Theorem~9.16]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 9.16 in the bibliography](../bibliography.html?q=9.16)

- [Matthias Birkner, Rongfeng Sun · Discussion before (4.16) and (4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441 (BS10)](../bibliography.html#BS10-sd)
- [S. P. Lalley · §1, (2), p. 1, and §4.1, (13), p. 6 (Lal)](../bibliography.html#Lal-sb)

The positive renewal count here agrees with (4.17) of Birkner and Sun. Their appendix includes time zero, multiplying the transform by exp(−a) for penalty a. This factor tends to one for the decreasing penalties of Proposition A.1.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

Discussion before (4.16) and (4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441

The library uses positive renewal times and states the exact finite-horizon conventions. Formula (4.17) counts positive renewals. Proposition A.1 also counts time zero.

**Comparison** · S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf)

§1, (2), p. 1, and §4.1, (13), p. 6

Lalley excludes the initial renewal in the counting process. The ordinary renewal equation gives the background for splitting at the first gap.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**M. Birkner and R. Sun**. Annealed vs Quenched Critical Points for a Random Walk Pinning Model. Journal, (4.8)–(4.9), p. 429, (4.14), p. 430, (4.16)–(4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441. Passage checked. Birkner and Sun use a change of law in (4.14). Formula (4.17) counts positive renewal times. Proposition A.1 counts the renewal at zero too. For penalty a this multiplies the transform by exp(−a). That factor tends to one for the decreasing penalties in the proposition. The library also gives explicit finite-time bounds. The paper assumes mass asymptotic to a constant times r⁻². The library also handles a quadratic upper bound. The continuous version is outside this comparison.

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

**S. P. Lalley**. Renewal Theory. University of Chicago notes · §1 and §4.1, equation (13), PDF pp. 1 and 6. Passage checked. The scalar renewal equation convolves a forcing term and a homogeneous interarrival law on positive gaps. Compare the first-gap decomposition. The library also admits dependence on the starting time, defective kernels, comparison inequalities and an explicit finite partial-sum bound. These require additional arguments.

- S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [Passage](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf#page=6)

## Proof idea

At a finite horizon the count is bounded. Its exponential weight is therefore integrable and strictly positive for every real penalty, so its expectation is positive. For nonnegative penalty the weight is at most one.

## Lean implementation

Earlier proofs from the Path Overlap companion were adapted for the library’s positive renewal count.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/renewals.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one.json)
