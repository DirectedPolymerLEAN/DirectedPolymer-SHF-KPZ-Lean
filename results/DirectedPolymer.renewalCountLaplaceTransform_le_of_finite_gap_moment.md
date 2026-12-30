# Theorem 9.21 · Transform bound from a fractional gap moment

[Numbered index](../numbers.html#n9.21) · [DP, Theorem 9.21]

Reader’s guide · Renewal equations and second moments · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment
```

[Dependency map](../maps/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.html) · [Text](../maps/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md) · [Data](../maps/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.json)

## Mathematical statement

**Assumptions**

The gap R has finite moment of order q, where 0 < q ≤ 1.

Write R for one gap. Suppose 0 < q ≤ 1 and the moment of order q of R is finite. For penalty a ≥ 0, horizon n ≥ 1 and integer 0 ≤ k ≤ n, the Laplace transform E[exp(−aNₙ)] is at most exp(−ak) + k E[R^q]/n^q.

## Comparison with the literature

**Related argument**

The estimates bound the renewal transform through a fractional moment or a truncated mean of the gap, before specializing the tail assumption.

[Compare by topic](../comparisons.html#n9.21)

## Setting and notation

- Let the gaps be independent with a common law on the positive integers. Write Nₙ for the number of renewals at times 1 through n. This counts a renewal at n and excludes time zero.

## Scope

- The bound holds for every a ≥ 0, every integer n ≥ 1 and every integer 0 ≤ k ≤ n. No particular rate of decay of the gap probabilities is required.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.RenewalCounts.FiniteGapMoment

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Renewal.Counts
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem renewalCountLaplaceTransform_le_of_finite_gap_moment : (
∀ (K : PMF ℕ+) (a q : ℝ), 0 ≤ a → 0 < q → q ≤ 1 →
  letI : MeasurableSpace ℕ+ := ⊤
  MeasureTheory.Integrable (fun r : ℕ+ => Real.rpow (r : ℝ) q) K.toMeasure →
  ∀ (n : ℕ), 0 < n → ∀ (k : ℕ), k ≤ n →
    renewalCountLaplaceTransform K a n ≤
      Real.exp (-a * (k : ℝ)) +
        (k : ℝ) * (∫ r : ℕ+, Real.rpow (r : ℝ) q ∂K.toMeasure) *
          Real.rpow (n : ℝ) (-q)
)
```

## Related results

- [Definition 9.3 · Laplace transform of the renewal count](../results/DirectedPolymer.renewalCountLaplaceTransform.md) · Renewal equations and second moments
- [Theorem 9.19 · First-gap decomposition of the renewal count transform](../results/DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.md) · Renewal equations and second moments
- [Theorem 9.23 · Transform decay under an inverse-square bound on gap probabilities](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.md) · Renewal equations and second moments
- [Theorem 9.22 · Transform bound from a truncated gap mean](../results/DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.md) · Renewal equations and second moments

## Cite this result

[DP, Theorem 9.21] · `\cite[Theorem~9.21]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 9.21 in the bibliography](../bibliography.html?q=9.21)

- [Matthias Birkner, Rongfeng Sun · Discussion before (4.16) and (4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441 (BS10)](../bibliography.html#BS10-sd)
- [S. P. Lalley · §1, (2), p. 1, and §4.1, (13), p. 6 (Lal)](../bibliography.html#Lal-sb)

The positive renewal count here agrees with (4.17) of Birkner and Sun. Their appendix includes time zero, multiplying the transform by exp(−a) for penalty a. This factor tends to one for the decreasing penalties of Proposition A.1.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

Discussion before (4.16) and (4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441

The proof of (A.1) separates paths according to whether enough renewals occur. Here a fractional moment of any order above zero and at most one gives an explicit finite-time bound. Formula (4.17) counts positive renewals. Proposition A.1 also counts time zero.

**Comparison** · S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf)

§1, (2), p. 1, and §4.1, (13), p. 6

Lalley excludes the initial renewal in the counting process. The ordinary renewal equation gives the background for splitting at the first gap.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**M. Birkner and R. Sun**. Annealed vs Quenched Critical Points for a Random Walk Pinning Model. Journal, (4.8)–(4.9), p. 429, (4.14), p. 430, (4.16)–(4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441. Passage checked. Birkner and Sun use a change of law in (4.14). Formula (4.17) counts positive renewal times. Proposition A.1 counts the renewal at zero too. For penalty a this multiplies the transform by exp(−a). That factor tends to one for the decreasing penalties in the proposition. The library also gives explicit finite-time bounds. The paper assumes mass asymptotic to a constant times r⁻². The library also handles a quadratic upper bound. The continuous version is outside this comparison.

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

## Proof idea

If at least k renewals occur by time n, the exponential is at most exp(−ak). Otherwise the sum of the first k gaps exceeds n. Bound the probability of this event using the moment of order q and the subadditivity of the power function.

## Lean implementation

Earlier proofs from the Path Overlap companion were adapted for the library’s positive renewal count.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/renewals.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.json)
