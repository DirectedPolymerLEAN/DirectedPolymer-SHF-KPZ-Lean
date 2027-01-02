# Theorem 18.8 · Covariance for two fields coupled at each site

[Numbered index](../numbers.html#n18.8) · [DP, Theorem 18.8]

Reader’s guide · Polynomial chaos and the polymer expansion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_4
#check DirectedPolymer.HasPolynomialChaos.integral_mul
```

[Dependency map](../maps/DirectedPolymer.HasPolynomialChaos.integral_mul.html) · [Text](../maps/DirectedPolymer.HasPolynomialChaos.integral_mul.md) · [Data](../maps/DirectedPolymer.HasPolynomialChaos.integral_mul.json)

## Mathematical statement

**Assumptions**

For the orthogonal expansion use centered, square-integrable coordinates, independent across sites. Paired fields can be dependent at the same site.

For expansions in two centered fields with independent pairs across sites, match the same set in both expansions. Sum the products of the two coefficients times the product of the within-site covariances. This gives the mixed moment, or the covariance if the empty set is omitted.

## Comparison with the literature

**Different setting**

The multilinear expansion allows different variances at different coordinates. A monomial with zero second moment vanishes almost surely, so its coefficient is undetermined. The constant monomial is one, so its coefficient is determined.

[Compare by topic](../comparisons.html#n18.8)

## Setting and notation

- A monomial is a product over a finite set of coordinates. Degree is the cardinality of that set. The empty product is one.

## Scope

- The series converges in mean square. A coordinate with variance zero can prevent uniqueness of its coefficient.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolynomialChaos.PC1_4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_4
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
theorem HasPolynomialChaos.integral_mul : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ ξ' : ι → Ω → ℝ)
  (hi : iIndepFun (fun i η => (ξ i η, ξ' i η)) P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (h₀' : ∀ i, ∫ η, ξ' i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (φ : Finset ι → ℝ) (Y : Ω → ℝ) (hY : HasPolynomialChaos P ξ' φ Y),
  let w := fun A => ψ A * φ A * (∏ i ∈ A, ∫ η, ξ i η * ξ' i η ∂P)
  HasSum w (∫ η, X η * Y η ∂P) ∧
  HasSum (fun A => if A = ∅ then 0 else w A) (cov[X, Y; P])
)
```

## Related results

- [Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment](../results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion

## Cite this result

[DP, Theorem 18.8] · `\cite[Theorem~18.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 18.8 in the bibliography](../bibliography.html?q=18.8)

- [Francesco Caravenna, Francesca Cottini · Section 2.1, equations (2.1)–(2.5) (CC22)](../bibliography.html#CC22-r1)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · §2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7) (CSZ17a)](../bibliography.html#CSZ17a-sb)

Caravenna, Sun and Zygouras give the multilinear expansion and orthogonality framework. Caravenna and Cottini give a further comparison. The library allows coordinate-dependent variances. For two expansions in the same independent, centered, square-integrable variables, equality almost surely is equivalent to agreement of their coefficients for every monomial with positive second moment. In particular, the constant terms must agree because the empty product is one. Monomials with zero second moment vanish almost surely.

**Comparison** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169)

§2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7)

The comparison uses the multilinear expansion and orthogonality of distinct monomials.

**Orthogonality and moments** · Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · Published text · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2)

Published version · §2.1, (2.1), p. 2, and (2.3)–(2.5), p. 3 · arXiv 2112.08242v2 · §2.1, (2.1) and (2.3)–(2.5), p. 2 · The moment identity is (2.5) in both versions. Uniform integrability of the squares in (2.2) concerns the asymptotic setting.

The paper computes a second moment in one field. For two expansions, independence of the pairs across sites gives products of covariances for matching sets. Mean-square convergence passes the identity from finite sums to the full expansions.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Sun and Zygouras · Caravenna and Cottini · Caravenna and Donadini**. Polynomial chaos and orthogonal expansions. Caravenna, Sun and Zygouras, §2.2, (2.5)–(2.7) and Remark 2.2, pp. 12–13 · Caravenna and Cottini, §2.1, (2.1)–(2.6), pp. 2–3 · Caravenna and Donadini, arXiv 2507.10379v2, Proposition 4.2 and Lemma 4.4. Comparison from the recorded source review. Caravenna and Cottini use nonempty sets and unit variances. The library includes a constant term and retains the product of site variances. It requires convergence in mean square. The resampling identity concerns a coupling at each site.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [arXiv 1312.3357v3](https://arxiv.org/pdf/1312.3357v3) · [Article text](https://ems.press/content/serial-article-files/32169) · [Passage](https://ems.press/content/serial-article-files/32169#page=12)

- Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2) · [Passage](https://doi.org/10.1214/22-ejp798)

- Francesco Caravenna, Anna Donadini · [Enhanced noise sensitivity, 2D directed polymers and Stochastic Heat Flow](https://arxiv.org/pdf/2507.10379v2) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2507.10379v2](https://arxiv.org/pdf/2507.10379v2) · [Passage](https://arxiv.org/pdf/2507.10379v2#page=16)

## Proof idea

First pair the finite sums. Independence across sites and centering leave only matching index sets, with the covariance product for each match. Mean-square convergence gives convergence of the mixed moments. Subtract the empty-set term to obtain the covariance.

## Lean implementation

The general expansion, projections and resampling use the library’s countable product and mean-square arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.HasPolynomialChaos.integral_mul.json)
