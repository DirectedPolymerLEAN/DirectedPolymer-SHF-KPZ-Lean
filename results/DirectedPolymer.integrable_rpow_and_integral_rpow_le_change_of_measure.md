# Theorem 7.8 · Hölder’s inequality with a change of measure

[Numbered index](../numbers.html#n7.8) · [DP, Theorem 7.8]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure
```

[Dependency map](../maps/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.html) · [Text](../maps/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md) · [Data](../maps/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.json)

## Mathematical statement

**Assumptions**

The power inequalities allow exponent one. The change-of-measure estimate needs an exponent strictly between zero and one.

Let 0 < γ < 1. Suppose X is nonnegative and g is strictly positive almost everywhere. If the product gX and g^(−γ/(1−γ)) are integrable, then X^(γ) is integrable. Its integral is at most the product of the integral of gX raised to γ and the integral of g^(−γ/(1−γ)) raised to 1 − γ.

## Comparison with the literature

**Deduction**

These inequalities isolate the concavity and change of measure steps in the fractional moment argument.

[Compare by topic](../comparisons.html#n7.8)

## Setting and notation

- Use the scalar type and summability assumptions of the displayed Lean declaration. A sum over a finite set and a series have different hypotheses.

## Scope

- The weight in the Hölder inequality need not itself define a probability law. Check the negative moment in addition to the weighted first moment.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FractionalMoments.WeightedHolder

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FractionalMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem integrable_rpow_and_integral_rpow_le_change_of_measure : (
∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X g : Ω → ℝ) (γ : ℝ),
  0 < γ → γ < 1 →
  (∀ᵐ η ∂P, 0 ≤ X η) → (∀ᵐ η ∂P, 0 < g η) →
  Integrable (fun η => Real.rpow (g η) (-γ / (1 - γ))) P →
  Integrable (fun η => g η * X η) P →
  Integrable (fun η => Real.rpow (X η) γ) P ∧
  (∫ η, Real.rpow (X η) γ ∂P) ≤
    Real.rpow (∫ η, Real.rpow (g η) (-γ / (1 - γ)) ∂P) (1 - γ) *
      Real.rpow (∫ η, g η * X η ∂P) γ
)
```

## Related results

- [Theorem 5.10 · Bounding a fractional moment under the original law by a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.md) · Free energy and critical points
- [Theorem 7.5 · Fractional moment iteration over a partition into cells](../results/DirectedPolymer.fractional_moment_bound_of_coarse_graining.md) · Changes of measure and coarse graining
- [Theorem 7.20 · Fractional moment of a density via an event](../results/DirectedPolymer.lintegral_rpow_le_of_withDensity_event.md) · Changes of measure and coarse graining
- [Theorem 7.7 · Fractional power of a nonnegative infinite sum](../results/DirectedPolymer.rpow_tsum_le_tsum_rpow.md) · Changes of measure and coarse graining
- [Theorem 7.9 · Jensen’s inequality for fractional moments](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.8] · `\cite[Theorem~7.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.8 in the bibliography](../bibliography.html?q=7.8)

- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Hubert Lacoin · Section 3, equations (3.1)–(3.3) and (3.7)–(3.15) (Lac10)](../bibliography.html#Lac10-r2)

Compare the endpoint decomposition of Comets and Vargas and the fractional-moment argument of Lacoin. Subadditivity of a power below one and Hölder’s inequality handle the path sum and change of law. The free-energy conclusion needs decay over blocks.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=7) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

**Weighted Hölder inequality** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · (3.7), p. 479, and (4.36), p. 488 · arXiv 0901.0699v3 · (3.7), p. 8, and (4.36), p. 17 · The relevant equation numbers agree. Page references differ.

The weight in (4.36) penalizes an event and need not integrate to one. The library isolates the inequality for a positive weight with integrable negative power and a function integrable against the weighted measure.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

**M. Birkner and R. Sun**. Annealed vs Quenched Critical Points for a Random Walk Pinning Model. Journal, (4.8)–(4.9), p. 429, (4.14), p. 430, (4.16)–(4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441. Passage checked. Birkner and Sun use a change of law in (4.14). Formula (4.17) counts positive renewal times. Proposition A.1 counts the renewal at zero too. For penalty a this multiplies the transform by exp(−a). That factor tends to one for the decreasing penalties in the proposition. The library also gives explicit finite-time bounds. The paper assumes mass asymptotic to a constant times r⁻². The library also handles a quadratic upper bound. The continuous version is outside this comparison.

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

## Proof idea

Multiply the variable by the weight before taking its fractional power, then cancel the extra factor with the opposite power of the weight. Hölder’s inequality gives integrability and the bound in terms of the two assumed integrals.

## Lean implementation

The proofs use earlier results on paths, fractional moments, changes of measure and sums in Mathlib. The short-block deduction uses the library’s construction along a distinguished path.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.json)
