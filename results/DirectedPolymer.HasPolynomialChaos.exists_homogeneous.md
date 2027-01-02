# Theorem 18.13 · Decomposition into homogeneous components

[Numbered index](../numbers.html#n18.13) · [DP, Theorem 18.13]

Reader’s guide · Polynomial chaos and the polymer expansion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_3
#check DirectedPolymer.HasPolynomialChaos.exists_homogeneous
```

[Dependency map](../maps/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.html) · [Text](../maps/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · [Data](../maps/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.json)

## Mathematical statement

**Assumptions**

For the orthogonal expansion use centered, square-integrable coordinates, independent across sites. Paired fields can be dependent at the same site.

Collect the terms of each degree k. The components are mutually orthogonal and the sums through degree K converge in mean square as K increases. The mean squared error is the sum of the second moments above K.

## Comparison with the literature

**Different setting**

The multilinear expansion allows different variances at different coordinates. A monomial with zero second moment vanishes almost surely, so its coefficient is undetermined. The constant monomial is one, so its coefficient is determined.

[Compare by topic](../comparisons.html#n18.13)

## Setting and notation

- A monomial is a product over a finite set of coordinates. Degree is the cardinality of that set. The empty product is one.

## Scope

- The series converges in mean square. A coordinate with variance zero can prevent uniqueness of its coefficient.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolynomialChaos.PC2_3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_3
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
theorem HasPolynomialChaos.exists_homogeneous : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X),
  let ψk := fun (k : ℕ) (A : Finset ι) => if A.card = k then ψ A else 0
  ∃ Y : ℕ → Ω → ℝ, (∀ k, HasPolynomialChaos P ξ (ψk k) (Y k)) ∧
    (Y 0 =ᵐ[P] fun _ => ψ ∅) ∧
    HasSum (fun k : ℕ => ∫ η, (Y k η) ^ 2 ∂P) (∫ η, (X η) ^ 2 ∂P) ∧
    (∀ k l, k ≠ l → (∫ η, Y k η * Y l η ∂P) = 0) ∧
    (∀ k, HasSum (fun A => (ψk k A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P))
      (∫ η, (Y k η) ^ 2 ∂P)) ∧
    (∀ K : ℕ, HasSum (fun k => if K < k then ∫ η, (Y k η) ^ 2 ∂P else 0)
      (∫ η, (X η - ∑ k ∈ Finset.range (K + 1), Y k η) ^ 2 ∂P)) ∧
    Tendsto (fun K => eLpNorm (fun η =>
      X η - ∑ k ∈ Finset.range (K + 1), Y k η) 2 P) atTop (𝓝 0)
)
```

## Related results

- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · Spatial covariance and meetings of two paths
- [Theorem 18.12 · Conditional expectation given selected coordinates](../results/DirectedPolymer.HasPolynomialChaos.condExp.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.14 · Covariance after independent resampling](../results/DirectedPolymer.HasPolynomialChaos.resample.md) · Polynomial chaos and the polymer expansion

## Cite this result

[DP, Theorem 18.13] · `\cite[Theorem~18.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 18.13 in the bibliography](../bibliography.html?q=18.13)

- [Francesco Caravenna, Francesca Cottini · Section 2.1, equations (2.3)–(2.6) (CC22)](../bibliography.html#CC22-r2)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · §2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7) (CSZ17a)](../bibliography.html#CSZ17a-sb)

Caravenna, Sun and Zygouras give the multilinear expansion and orthogonality framework. Caravenna and Cottini give a further comparison. The library allows coordinate-dependent variances. For two expansions in the same independent, centered, square-integrable variables, equality almost surely is equivalent to agreement of their coefficients for every monomial with positive second moment. In particular, the constant terms must agree because the empty product is one. Monomials with zero second moment vanish almost surely.

**Comparison** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169)

§2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7)

The comparison uses the multilinear expansion and orthogonality of distinct monomials.

**Selecting terms and grouping degrees** · Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · Published text · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2)

Published version · §2.1, (2.3)–(2.6) and (2.8), p. 3 · arXiv 2112.08242v2 · §2.1, (2.3)–(2.5), p. 2, and (2.6), (2.8), p. 3 · The grouping by degree is (2.4) in both versions. The comparison uses only the expansion and orthogonality, without a Gaussian limit claim.

Equation (2.4) groups positive degrees. The library includes degree zero and proves convergence in mean square as the cutoff increases for a fixed expansion. The paper’s condition (2.8) controls high degrees as the underlying expansion also varies.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Sun and Zygouras · Caravenna and Cottini · Caravenna and Donadini**. Polynomial chaos and orthogonal expansions. Caravenna, Sun and Zygouras, §2.2, (2.5)–(2.7) and Remark 2.2, pp. 12–13 · Caravenna and Cottini, §2.1, (2.1)–(2.6), pp. 2–3 · Caravenna and Donadini, arXiv 2507.10379v2, Proposition 4.2 and Lemma 4.4. Comparison from the recorded source review. Caravenna and Cottini use nonempty sets and unit variances. The library includes a constant term and retains the product of site variances. It requires convergence in mean square. The resampling identity concerns a coupling at each site.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [arXiv 1312.3357v3](https://arxiv.org/pdf/1312.3357v3) · [Article text](https://ems.press/content/serial-article-files/32169) · [Passage](https://ems.press/content/serial-article-files/32169#page=12)

- Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2) · [Passage](https://doi.org/10.1214/22-ejp798)

- Francesco Caravenna, Anna Donadini · [Enhanced noise sensitivity, 2D directed polymers and Stochastic Heat Flow](https://arxiv.org/pdf/2507.10379v2) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2507.10379v2](https://arxiv.org/pdf/2507.10379v2) · [Passage](https://arxiv.org/pdf/2507.10379v2#page=16)

## Proof idea

Partition the finite index sets by cardinality. Terms of different degrees are orthogonal. The second moments of the degree components sum to the full second moment, so their tails give the error and tend to zero.

## Lean implementation

The general expansion, projections and resampling use the library’s countable product and mean-square arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.HasPolynomialChaos.exists_homogeneous.json)
