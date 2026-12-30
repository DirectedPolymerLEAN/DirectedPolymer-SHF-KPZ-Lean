# Theorem 9.20 · Comparison of renewal count transforms by gap tails

[Numbered index](../numbers.html#n9.20) · [DP, Theorem 9.20]

Reader’s guide · Renewal equations and second moments · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le
```

[Dependency map](../maps/DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le.html) · [Text](../maps/DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le.md) · [Data](../maps/DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le.json)

## Mathematical statement

**Assumptions**

Let the gaps be independent with a common law K on the positive integers. The count excludes the initial time and includes renewals exactly at the horizon.

If the first gap law has no larger tail probability than the second at every positive threshold, its transform is no larger for any horizon and nonnegative penalty.

## Comparison with the literature

**Choice of convention**

Birkner and Sun count positive renewals in (4.17) but include time zero in the appendix. Including zero multiplies the transform by the exponential of minus the penalty.

[Compare by topic](../comparisons.html#n9.20)

## Setting and notation

- A renewal occurs at each successive sum of the positive gaps. The count at horizon n includes a renewal at n and omits the starting time.

## Scope

- Birkner and Sun count the initial time as well. For penalty a their discrete transform is exp(−a) times this one.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.RenewalCounts.SurvivalComparison

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Renewal.Counts
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem renewalCountLaplaceTransform_le_of_survival_le : (
∀ (K J : PMF ℕ+),
  (∀ m : ℕ+, (∑' r : ℕ+, if m ≤ r then (K r).toReal else 0) ≤
    ∑' r : ℕ+, if m ≤ r then (J r).toReal else 0) →
  ∀ (a : ℝ), 0 ≤ a → ∀ n : ℕ,
    renewalCountLaplaceTransform K a n ≤ renewalCountLaplaceTransform J a n
)
```

## Related results

- [Theorem 9.21 · Transform bound from a fractional gap moment](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md) · Renewal equations and second moments
- [Theorem 9.22 · Transform bound from a truncated gap mean](../results/DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.md) · Renewal equations and second moments
- [Theorem 9.24 · Transform decay under power-law gap asymptotics](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md) · Renewal equations and second moments
- [Theorem 9.19 · First-gap decomposition of the renewal count transform](../results/DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.md) · Renewal equations and second moments

## Cite this result

[DP, Theorem 9.20] · `\cite[Theorem~9.20]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 9.20 in the bibliography](../bibliography.html?q=9.20)

- [Matthias Birkner, Rongfeng Sun · Discussion before (4.16) and (4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441 (BS10)](../bibliography.html#BS10-sd)
- [S. P. Lalley · §1, (2), p. 1, and §4.1, (13), p. 6 (Lal)](../bibliography.html#Lal-sb)

The positive renewal count here agrees with (4.17) of Birkner and Sun. Their appendix includes time zero, multiplying the transform by exp(−a) for penalty a. This factor tends to one for the decreasing penalties of Proposition A.1.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

Discussion before (4.16) and (4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441

The stochastic comparison before (4.16) concerns particular inter-arrival laws. Here any two gap laws on the positive integers can be compared for every horizon and nonnegative penalty. Formula (4.17) counts positive renewals. Proposition A.1 also counts time zero.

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

Use the first-gap recursion. Larger gaps leave fewer positive renewals, so the exponential with a nonnegative penalty is larger. The proof compares the two sums by their tail probabilities and induction over the horizon.

## Lean implementation

Earlier proofs from the Path Overlap companion were adapted for the library’s positive renewal count.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/renewals.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le.json)
