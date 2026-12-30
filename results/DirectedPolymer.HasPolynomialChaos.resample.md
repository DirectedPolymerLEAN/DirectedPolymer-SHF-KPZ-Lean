# Theorem 18.14 · Covariance after independent resampling

[Numbered index](../numbers.html#n18.14) · [DP, Theorem 18.14]

Reader’s guide · Polynomial chaos and the polymer expansion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_4
#check DirectedPolymer.HasPolynomialChaos.resample
```

[Dependency map](../maps/DirectedPolymer.HasPolynomialChaos.resample.html) · [Text](../maps/DirectedPolymer.HasPolynomialChaos.resample.md) · [Data](../maps/DirectedPolymer.HasPolynomialChaos.resample.json)

## Mathematical statement

**Assumptions**

At each site use a centered square-integrable variable, an independent copy with the same law and a measurable selector independent of the pair. The selector chooses the copy with probability δ. Assume independence of the triples across sites and the given expansion.

Independently at each site, replace its variable by an independent copy with probability δ. The resampled expansion exists and has the same variance. Its covariance with the original is the sum over k ≥ 1 of (1 − δ)^k times the second moment of degree k.

## Comparison with the literature

**Deduction**

Caravenna and Donadini use finitely or countably many independent coordinates. The library allows an arbitrary index set and assumes convergence in mean square. At replacement probability zero the two expansion values agree almost surely. At probability one they are independent.

**Outstanding reference question**

- For works marked “publication unconfirmed”, the references identify the preprint versions used. The search on 28 December 2026 did not establish a published version.

[Compare by topic](../comparisons.html#n18.14)

## Setting and notation

- A monomial is a product over a finite set of coordinates. Degree is the cardinality of that set. The empty product is one.

## Scope

- The series converges in mean square. A coordinate with variance zero can prevent uniqueness of its coefficient.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolynomialChaos.PC2_4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_4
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
theorem HasPolynomialChaos.resample : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ ξ' : ι → Ω → ℝ) (B : ι → Ω → Bool)
  (hi : iIndepFun (fun i η => (ξ i η, ξ' i η, B i η)) P)
  (hp : ∀ i, IndepFun (ξ i) (ξ' i) P)
  (hb : ∀ i, IndepFun (fun η => (ξ i η, ξ' i η)) (B i) P)
  (hlaw : ∀ i, IdentDistrib (ξ i) (ξ' i) P P)
  (hm : ∀ i, Measurable (B i)) (δ : ℝ)
  (hδ : ∀ i, P.real {η | B i η = true} = δ)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X),
  let ζ := fun i η => if B i η then ξ' i η else ξ i η
  let w := fun k : ℕ =>
    ∑' A : Finset ι, if A.card = k then (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P) else 0
  (∀ k : ℕ, Summable (fun A : Finset ι =>
    if A.card = k then (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P) else 0)) ∧
  HasSum (fun k : ℕ => w (k + 1)) (Var[X; P]) ∧
  (∃ Y, HasPolynomialChaos P ζ ψ Y) ∧
  ∀ Y, HasPolynomialChaos P ζ ψ Y → Var[Y; P] = Var[X; P] ∧
    HasSum (fun k : ℕ => (1 - δ) ^ (k + 1) * w (k + 1)) (cov[X, Y; P])
)
```

## Related results

- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion

## Cite this result

[DP, Theorem 18.14] · `\cite[Theorem~18.14]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 18.14 in the bibliography](../bibliography.html?q=18.14)

- [Francesco Caravenna, Anna Donadini · Lemma 4.4, equations (4.13)–(4.14) (CD25)](../bibliography.html#CD25-r1)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · §2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7) (CSZ17a)](../bibliography.html#CSZ17a-sb)

For a replacement probability strictly between zero and one, take the same function twice in the covariance identity of Caravenna and Donadini. Each term of positive degree contributes its second moment multiplied by the probability that all its coordinates are retained. At the endpoints the covariance is the variance for no replacement and zero for full replacement.

**Comparison** · Francesco Caravenna, Anna Donadini · [Enhanced noise sensitivity, 2D directed polymers and Stochastic Heat Flow](https://arxiv.org/pdf/2507.10379v2) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2507.10379v2](https://arxiv.org/pdf/2507.10379v2)

§2.2, p. 4, Definition 4.1, Proposition 4.2 and Lemma 4.4, (4.13)–(4.14), pp. 16–18

Definition 4.1 allows both endpoints. Lemma 4.4 assumes a replacement probability strictly between zero and one. At zero the finite partial sums agree almost surely, and at one the sums from the two copies are independent. These facts pass to the expansion values by convergence in mean square. For independence one can pass to the limit in the factorization of the joint characteristic function. This argument concerns the expansion values and requires no simultaneous almost sure equality of an uncountable family of coordinates.

**Comparison** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169)

§2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7)

The comparison uses the multilinear expansion and orthogonality of distinct monomials.

**Source status** · At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Sun and Zygouras · Caravenna and Cottini · Caravenna and Donadini**. Polynomial chaos and orthogonal expansions. Caravenna, Sun and Zygouras, §2.2, (2.5)–(2.7) and Remark 2.2, pp. 12–13 · Caravenna and Cottini, §2.1, (2.1)–(2.6), pp. 2–3 · Caravenna and Donadini, arXiv 2507.10379v2, Proposition 4.2 and Lemma 4.4. Comparison from the recorded source review. Caravenna and Cottini use nonempty sets and unit variances. The library includes a constant term and retains the product of site variances. It requires convergence in mean square. The resampling identity concerns a coupling at each site.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [arXiv 1312.3357v3](https://arxiv.org/pdf/1312.3357v3) · [Article text](https://ems.press/content/serial-article-files/32169) · [Passage](https://ems.press/content/serial-article-files/32169#page=12)

- Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2) · [Passage](https://doi.org/10.1214/22-ejp798)

- Francesco Caravenna, Anna Donadini · [Enhanced noise sensitivity, 2D directed polymers and Stochastic Heat Flow](https://arxiv.org/pdf/2507.10379v2) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2507.10379v2](https://arxiv.org/pdf/2507.10379v2) · [Passage](https://arxiv.org/pdf/2507.10379v2#page=16)

## Proof idea

Resampling preserves each marginal law. The covariance of a coordinate with its resampled value is its variance times the probability of keeping the original value. Multiply these factors over a matching index set and group the contributions by degree.

## Lean implementation

The Lean proof computes the covariance factor for each coordinate, uses orthogonality for distinct monomials and passes from finite sums to limits in mean square.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.HasPolynomialChaos.resample.json)
