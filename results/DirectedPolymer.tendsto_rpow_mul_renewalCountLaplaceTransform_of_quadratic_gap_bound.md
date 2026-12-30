# Theorem 9.23 · Transform decay under an inverse-square bound on gap probabilities

[Numbered index](../numbers.html#n9.23) · [DP, Theorem 9.23]

Reader’s guide · Renewal equations and second moments · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound
```

[Dependency map](../maps/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.html) · [Text](../maps/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.md) · [Data](../maps/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.json)

## Mathematical statement

**Assumptions**

Use a fixed law on positive integer gaps. In the two limit statements the penalty varies with the integer horizon. All exponents and the coefficient c stay fixed.

Suppose the probability of a gap of length r is at most B/r² for every r ≥ 1. Fix c > 0 and 0 < δ₁ < δ₂ < 1. With penalty c n^(−δ₁), the transform at horizon n multiplied by n^(1−δ₂) tends to zero as n tends to infinity.

## Comparison with the literature

**Weaker assumptions**

For the discrete conclusion of Proposition A.1 of Birkner and Sun, an inverse-square upper bound on gap probabilities suffices in place of their inverse-square asymptotic.

[Birkner and Sun (2010) · Proposition A.1](https://doi.org/10.1214/09-aihp319)

For the discrete conclusion Birkner and Sun assume an inverse-square asymptotic for the gap probabilities. Here an upper bound by a constant times the inverse square suffices. Including time zero, as in their appendix, multiplies the transform by a factor tending to one for the penalties in this result.

[Compare by topic](../comparisons.html#n9.23)

## Setting and notation

- A renewal occurs at each successive sum of the positive gaps. The count at horizon n includes a renewal at n and omits the starting time.

## Scope

- The comparison concerns the discrete result. An upper bound proportional to the inverse square is sufficient here. Exact power-law asymptotics are a separate case.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.RenewalCounts.QuadraticGapBoundDecay

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Renewal.Counts
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound : (
∀ (K : PMF ℕ+) (B : ℝ), 0 < B →
  (∀ r : ℕ+, (K r).toReal ≤ B / (r : ℝ) ^ 2) →
  ∀ (c δ₁ δ₂ : ℝ), 0 < c → 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 →
    Tendsto
      (fun n : ℕ+ => Real.rpow (n : ℝ) (1 - δ₂) *
        renewalCountLaplaceTransform K (c * Real.rpow (n : ℝ) (-δ₁)) (n : ℕ))
      atTop (nhds (0 : ℝ))
)
```

## Related results

- [Definition 9.13 · Number of positive renewal times](../results/DirectedPolymer.renewalCount.md) · Renewal equations and second moments
- [Definition 9.3 · Laplace transform of the renewal count](../results/DirectedPolymer.renewalCountLaplaceTransform.md) · Renewal equations and second moments
- [Theorem 9.21 · Transform bound from a fractional gap moment](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md) · Renewal equations and second moments
- [Theorem 9.22 · Transform bound from a truncated gap mean](../results/DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.md) · Renewal equations and second moments
- [Theorem 9.24 · Transform decay under power-law gap asymptotics](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md) · Renewal equations and second moments

## Cite this result

[DP, Theorem 9.23] · `\cite[Theorem~9.23]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For the discrete renewal estimate we use [DP, Theorem 9.23], which requires only an inverse-square upper bound on gap probabilities. Compare the asymptotic assumption in Birkner and Sun (2010, Proposition A.1).

~~~tex
For the discrete renewal estimate we use~\cite[Theorem~9.23]{DirectedPolymer010}, which requires only an inverse-square upper bound on gap probabilities. Compare the asymptotic assumption in Birkner and Sun~\cite[Proposition A.1]{BirknerSun2010}.
~~~

[Paper and library BibTeX](../citations/theorem-9.23.bib)

## Mathematical sources

[Find Theorem 9.23 in the bibliography](../bibliography.html?q=9.23)

- [Matthias Birkner, Rongfeng Sun · Proposition A.1, equations (A.1)–(A.3) (BS10)](../bibliography.html#BS10-r3)
- [S. P. Lalley · §1, (2), p. 1, and §4.1, (13), p. 6 (Lal)](../bibliography.html#Lal-sb)

The positive renewal count here agrees with (4.17) of Birkner and Sun. Their appendix includes time zero, multiplying the transform by exp(−a) for penalty a. This factor tends to one for the decreasing penalties of Proposition A.1.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

Discussion before (4.16) and (4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441

Proposition A.1 assumes an asymptotic proportional to the inverse square of the gap. The discrete result here only requires a quadratic upper bound on the gap probabilities. Formula (4.17) counts positive renewals. Proposition A.1 also counts time zero.

**Comparison** · S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf)

§1, (2), p. 1, and §4.1, (13), p. 6

Lalley excludes the initial renewal in the counting process. The ordinary renewal equation gives the background for splitting at the first gap.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**M. Birkner and R. Sun**. Annealed vs Quenched Critical Points for a Random Walk Pinning Model. Journal, (4.8)–(4.9), p. 429, (4.14), p. 430, (4.16)–(4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441. Passage checked. Birkner and Sun use a change of law in (4.14). Formula (4.17) counts positive renewal times. Proposition A.1 counts the renewal at zero too. For penalty a this multiplies the transform by exp(−a). That factor tends to one for the decreasing penalties in the proposition. The library also gives explicit finite-time bounds. The paper assumes mass asymptotic to a constant times r⁻². The library also handles a quadratic upper bound. The continuous version is outside this comparison.

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

## Proof idea

Choose a number of gaps growing as a power of the horizon with exponent strictly between the two given exponents. If that many fit, the exponential penalty gives the decay. Otherwise bound the probability that their sum exceeds the horizon using a fractional moment of order sufficiently close to one.

## Lean implementation

Earlier proofs from the Path Overlap companion were adapted for the library’s positive renewal count.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/renewals.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.json)
