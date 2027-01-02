# Theorem 18.7 · Mean and second moment from the coefficients

[Numbered index](../numbers.html#n18.7) · [DP, Theorem 18.7]

Reader’s guide · Polynomial chaos and the polymer expansion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_3
#check DirectedPolymer.HasPolynomialChaos.moments
```

[Dependency map](../maps/DirectedPolymer.HasPolynomialChaos.moments.html) · [Text](../maps/DirectedPolymer.HasPolynomialChaos.moments.md) · [Data](../maps/DirectedPolymer.HasPolynomialChaos.moments.json)

## Mathematical statement

**Assumptions**

For the orthogonal expansion use centered, square-integrable coordinates, independent across sites. Paired fields can be dependent at the same site.

The mean equals the empty-set coefficient. The second moment is the sum of the weighted squares of the coefficients. Removing the empty set gives the variance. Each square is weighted by the product of the coordinate variances over its set.

## Comparison with the literature

**Different setting**

The multilinear expansion allows different variances at different coordinates. A monomial with zero second moment vanishes almost surely, so its coefficient is undetermined. The constant monomial is one, so its coefficient is determined.

[Compare by topic](../comparisons.html#n18.7)

## Setting and notation

- A monomial is a product over a finite set of coordinates. Degree is the cardinality of that set. The empty product is one.

## Scope

- The series converges in mean square. A coordinate with variance zero can prevent uniqueness of its coefficient.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolynomialChaos.PC1_3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_3
import DirectedPolymer.PolymerChaos.PathArrivalSites
import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight
import DirectedPolymer.Frozen.PolymerChaos.PC4_3
import DirectedPolymer.Frozen.PolymerChaos.PC4_1
import DirectedPolymer.Frozen.PolymerChaos.PC4_2
import DirectedPolymer.Frozen.PolymerChaos.PC4_4
import DirectedPolymer.Frozen.PolymerChaos.PC6_3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem HasPolynomialChaos.moments : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X),
  let w := fun A => (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P)
  (∫ η, X η ∂P) = ψ ∅ ∧
  HasSum w (∫ η, (X η) ^ 2 ∂P) ∧
  HasSum (fun A => if A = ∅ then 0 else w A) (Var[X; P])
)
```

## Related results

- [Theorem 18.6 · Weighted square-summability criterion for polynomial chaos](../results/DirectedPolymer.exists_hasPolynomialChaos_iff.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.8 · Covariance for two fields coupled at each site](../results/DirectedPolymer.HasPolynomialChaos.integral_mul.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion

## Cite this result

[DP, Theorem 18.7] · `\cite[Theorem~18.7]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 18.7 in the bibliography](../bibliography.html?q=18.7)

- [Francesco Caravenna, Francesca Cottini · Section 2.1, equations (2.1)–(2.5) (CC22)](../bibliography.html#CC22-r1)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Remark 2.2 and the multilinear expansion (CSZ17a)](../bibliography.html#CSZ17a-r1)

Caravenna, Sun and Zygouras give the multilinear expansion and orthogonality framework. Caravenna and Cottini give a further comparison. The library allows coordinate-dependent variances. For two expansions in the same independent, centered, square-integrable variables, equality almost surely is equivalent to agreement of their coefficients for every monomial with positive second moment. In particular, the constant terms must agree because the empty product is one. Monomials with zero second moment vanish almost surely.

**Comparison** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169)

§2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7)

The comparison uses the multilinear expansion and orthogonality of distinct monomials.

**Orthogonality and moments** · Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · Published text · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2)

Published version · §2.1, (2.1), p. 2, and (2.3)–(2.5), p. 3 · arXiv 2112.08242v2 · §2.1, (2.1) and (2.3)–(2.5), p. 2 · The moment identity is (2.5) in both versions. Uniform integrability of the squares in (2.2) concerns the asymptotic setting.

The paper’s expansion is centered and the site variances are one. In the library the empty-set coefficient is the mean. Its square contributes to the second moment and drops out of the variance.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Sun and Zygouras · Caravenna and Cottini · Caravenna and Donadini**. Polynomial chaos and orthogonal expansions. Caravenna, Sun and Zygouras, §2.2, (2.5)–(2.7) and Remark 2.2, pp. 12–13 · Caravenna and Cottini, §2.1, (2.1)–(2.6), pp. 2–3 · Caravenna and Donadini, arXiv 2507.10379v2, Proposition 4.2 and Lemma 4.4. Comparison from the recorded source review. Caravenna and Cottini use nonempty sets and unit variances. The library includes a constant term and retains the product of site variances. It requires convergence in mean square. The resampling identity concerns a coupling at each site.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [arXiv 1312.3357v3](https://arxiv.org/pdf/1312.3357v3) · [Article text](https://ems.press/content/serial-article-files/32169) · [Passage](https://ems.press/content/serial-article-files/32169#page=12)

- Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2) · [Passage](https://doi.org/10.1214/22-ejp798)

- Francesco Caravenna, Anna Donadini · [Enhanced noise sensitivity, 2D directed polymers and Stochastic Heat Flow](https://arxiv.org/pdf/2507.10379v2) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2507.10379v2](https://arxiv.org/pdf/2507.10379v2) · [Passage](https://arxiv.org/pdf/2507.10379v2#page=16)

## Proof idea

All nonempty monomials have mean zero. Orthogonality leaves only diagonal terms in the second moment. Pass to the mean-square limit and subtract the squared mean, which removes the empty-set contribution.

## Lean implementation

The general expansion, projections and resampling use the library’s countable product and mean-square arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.HasPolynomialChaos.moments.json)
