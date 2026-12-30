# Theorem 18.16 · Weighted intersection identity for inclusion coefficients

[Numbered index](../numbers.html#n18.16) · [DP, Theorem 18.16]

Reader’s guide · Polynomial chaos and the polymer expansion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC3_2
#check DirectedPolymer.sum_inclusion_mul_eq_sum_inter
```

[Dependency map](../maps/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.html) · [Text](../maps/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.md) · [Data](../maps/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.json)

## Mathematical statement

**Assumptions**

Take two deterministic families of finite sets with real weights and a real number r_i for each coordinate. In each family, multiply the absolute weight of a set by the product of √(1 + |r_i|) over its elements. Require the resulting terms to be summable.

For two weighted families of sets, sum the products of their inclusion coefficients at A times the product of r_i over A. This equals the sum over pairs of sets of their weights times the product of 1 + r_i on the intersection. The corresponding identity holds at each degree.

## Comparison with the literature

**Deduction**

Expand the products and sum over marked subsets. Passing to countable weighted families requires the indicated summability.

[Compare by topic](../comparisons.html#n18.16)

## Setting and notation

- An inclusion coefficient sums the weights of sets containing the specified finite set.

## Scope

- The weights may have either sign. At a fixed degree k, sum over the subsets of the intersection with exactly k elements. No probabilistic independence is assumed.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolynomialChaos.PC3_2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC3_2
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
theorem sum_inclusion_mul_eq_sum_inter : (
∀ {ι : Type uι} [DecidableEq ι] {α : Type uα} {γ : Type uγ}
  (c : α → ℝ) (S : α → Finset ι) (b : γ → ℝ) (T : γ → Finset ι) (r : ι → ℝ)
  (hc : Summable (fun a => |c a| * ∏ i ∈ S a, Real.sqrt (1 + |r i|)))
  (hb : Summable (fun y => |b y| * ∏ i ∈ T y, Real.sqrt (1 + |r i|))),
  let ψ := fun A : Finset ι => ∑' a, if A ⊆ S a then c a else 0
  let φ := fun A : Finset ι => ∑' y, if A ⊆ T y then b y else 0
  let w := fun A => ψ A * φ A * ∏ i ∈ A, r i
  let U := fun z : α × γ => S z.1 ∩ T z.2
  let F := fun z : α × γ => c z.1 * b z.2 * ∏ i ∈ U z, (1 + r i)
  let G := fun (k : ℕ) (z : α × γ) =>
    c z.1 * b z.2 * ∑ A ∈ (U z).powersetCard k, ∏ i ∈ A, r i
  Summable F ∧ HasSum w (∑' z, F z) ∧
  ∀ k : ℕ, Summable (G k) ∧
    HasSum (fun A : Finset ι => if A.card = k then w A else 0) (∑' z, G k z)
)
```

## Related results

- [Theorem 18.15 · Expansion of weighted sums of products](../results/DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.17 · Expansion for a random set of bounded size](../results/DirectedPolymer.randomSet_partitionFunction_chaos.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion

## Cite this result

[DP, Theorem 18.16] · `\cite[Theorem~18.16]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 18.16 in the bibliography](../bibliography.html?q=18.16)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · §2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7) (CSZ17a)](../bibliography.html#CSZ17a-sb)

Expand the finite products and group by the marked subset. The common marks determine the cross term. Passing to countable weighted families uses the displayed summability assumptions.

**Comparison** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169)

§2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7)

The comparison uses the multilinear expansion and orthogonality of distinct monomials.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Sun and Zygouras · Caravenna and Cottini · Caravenna and Donadini**. Polynomial chaos and orthogonal expansions. Caravenna, Sun and Zygouras, §2.2, (2.5)–(2.7) and Remark 2.2, pp. 12–13 · Caravenna and Cottini, §2.1, (2.1)–(2.6), pp. 2–3 · Caravenna and Donadini, arXiv 2507.10379v2, Proposition 4.2 and Lemma 4.4. Comparison from the recorded source review. Caravenna and Cottini use nonempty sets and unit variances. The library includes a constant term and retains the product of site variances. It requires convergence in mean square. The resampling identity concerns a coupling at each site.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [arXiv 1312.3357v3](https://arxiv.org/pdf/1312.3357v3) · [Article text](https://ems.press/content/serial-article-files/32169) · [Passage](https://ems.press/content/serial-article-files/32169#page=12)

- Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2) · [Passage](https://doi.org/10.1214/22-ejp798)

- Francesco Caravenna, Anna Donadini · [Enhanced noise sensitivity, 2D directed polymers and Stochastic Heat Flow](https://arxiv.org/pdf/2507.10379v2) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2507.10379v2](https://arxiv.org/pdf/2507.10379v2) · [Passage](https://arxiv.org/pdf/2507.10379v2#page=16)

## Proof idea

Expand each product on an intersection as a sum over its subsets. The weighted summability assumptions give absolute convergence, so the sums can be taken in either order. For a fixed subset the two sums over sets containing it factor into the two inclusion coefficients. Restricting the subsets to a fixed cardinality gives the identity at that degree.

## Lean implementation

The general expansion, projections and resampling use the library’s countable product and mean-square arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.sum_inclusion_mul_eq_sum_inter.json)
