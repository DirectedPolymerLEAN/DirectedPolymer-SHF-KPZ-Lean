# Definition 18.1 · Polynomial chaos in mean square

[Numbered index](../numbers.html#n18.1) · [DP, Definition 18.1]

Reader’s guide · Polynomial chaos and the polymer expansion · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
#check DirectedPolymer.HasPolynomialChaos
```

[Dependency map](../maps/DirectedPolymer.HasPolynomialChaos.html) · [Text](../maps/DirectedPolymer.HasPolynomialChaos.md) · [Data](../maps/DirectedPolymer.HasPolynomialChaos.json)

## Mathematical statement

**Assumptions**

The definition uses a real field indexed by the stated coordinate set. The square-integrability and convergence requirements of an expansion are explicit in its definition.

An expansion of X with coefficients ψ requires X and every monomial to be square integrable. The weighted monomials must sum to X in L² over finite sets of terms, independently of their order.

## Setting and notation

- A monomial is a product over a finite set of coordinates. Degree is the cardinality of that set. The empty product is one.

## Scope

- The series converges in mean square. A coordinate with variance zero can prevent uniqueness of its coefficient.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.PolynomialChaos.HasPolynomialChaos

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
import DirectedPolymer.Frozen.PolynomialChaos.PC1_1
import DirectedPolymer.Frozen.PolynomialChaos.PC1_2
import DirectedPolymer.Frozen.PolynomialChaos.PC1_3
import DirectedPolymer.Frozen.PolynomialChaos.PC1_4
import DirectedPolymer.Frozen.PolynomialChaos.PC1_5
import DirectedPolymer.Frozen.PolynomialChaos.PC1_6
import DirectedPolymer.Frozen.PolynomialChaos.PC2_1
import DirectedPolymer.Frozen.PolynomialChaos.PC2_2
import DirectedPolymer.Frozen.PolynomialChaos.PC2_3
import DirectedPolymer.Frozen.PolynomialChaos.PC2_4
import DirectedPolymer.Frozen.PolynomialChaos.PC3_1
import DirectedPolymer.Frozen.PolynomialChaos.PC3_2
import DirectedPolymer.Frozen.PolynomialChaos.PC3_3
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
@[expose] public def HasPolynomialChaos {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ι → Ω → ℝ) (ψ : Finset ι → ℝ) (X : Ω → ℝ) : Prop :=
  ∃ (hX : MemLp X 2 P) (h : ∀ A, MemLp (chaosMonomial ξ A) 2 P),
    HasSum (fun A => ψ A • (h A).toLp (chaosMonomial ξ A)) (hX.toLp X)
```

## Related results

- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · Polynomial chaos and the polymer expansion
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · Spatial covariance and meetings of two paths
- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.5 · Orthogonality of monomials on different sets](../results/DirectedPolymer.integral_chaosMonomial_mul.md) · Polynomial chaos and the polymer expansion

## Cite this result

[DP, Definition 18.1] · `\cite[Definition~18.1]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 18.1 in the bibliography](../bibliography.html?q=18.1)

- [Francesco Caravenna, Francesca Cottini · Section 2.1, equations (2.1)–(2.5) (CC22)](../bibliography.html#CC22-r1)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Remark 2.2 and the multilinear expansion (CSZ17a)](../bibliography.html#CSZ17a-r1)

Caravenna, Sun and Zygouras define the expansion by convergence in probability along increasing finite sets of coordinates. The library requires convergence in mean square over finite collections of terms, independently of order.

**Convention** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169)

§2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7)

The comparison uses the multilinear expansion and orthogonality of distinct monomials.

**Multilinear expansion** · Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · Published text · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2)

Published version · §2.1, (2.1)–(2.2), p. 2, and (2.3)–(2.5), p. 3 · arXiv 2112.08242v2 · §2.1, (2.1)–(2.5), p. 2 · Equations (2.3)–(2.5) move to p. 3. Equation (2.3) introduces the expansion and (2.4) groups it by degree.

The paper uses a countable index set, nonempty terms and independent centered coordinates of unit variance. The library defines convergence in mean square over all finite collections of terms. Independence is an assumption in subsequent results, separate from the definition.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Caravenna, Sun and Zygouras · Caravenna and Cottini · Caravenna and Donadini**. Polynomial chaos and orthogonal expansions. Caravenna, Sun and Zygouras, §2.2, (2.5)–(2.7) and Remark 2.2, pp. 12–13 · Caravenna and Cottini, §2.1, (2.1)–(2.6), pp. 2–3 · Caravenna and Donadini, arXiv 2507.10379v2, Proposition 4.2 and Lemma 4.4. Comparison from the recorded source review. Caravenna and Cottini use nonempty sets and unit variances. The library includes a constant term and retains the product of site variances. It requires convergence in mean square. The resampling identity concerns a coupling at each site.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [arXiv 1312.3357v3](https://arxiv.org/pdf/1312.3357v3) · [Article text](https://ems.press/content/serial-article-files/32169) · [Passage](https://ems.press/content/serial-article-files/32169#page=12)

- Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2) · [Passage](https://doi.org/10.1214/22-ejp798)

- Francesco Caravenna, Anna Donadini · [Enhanced noise sensitivity, 2D directed polymers and Stochastic Heat Flow](https://arxiv.org/pdf/2507.10379v2) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2507.10379v2](https://arxiv.org/pdf/2507.10379v2) · [Passage](https://arxiv.org/pdf/2507.10379v2#page=16)

## Lean implementation

The general expansion, projections and resampling use the library’s countable product and mean-square arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.HasPolynomialChaos.json)
