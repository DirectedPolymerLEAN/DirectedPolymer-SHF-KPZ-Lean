# Theorem 18.17 · Expansion for a random set of bounded size

[Numbered index](../numbers.html#n18.17) · [DP, Theorem 18.17]

Reader’s guide · Polynomial chaos and the polymer expansion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC3_3
#check DirectedPolymer.randomSet_partitionFunction_chaos
```

[Dependency map](../maps/DirectedPolymer.randomSet_partitionFunction_chaos.html) · [Text](../maps/DirectedPolymer.randomSet_partitionFunction_chaos.md) · [Data](../maps/DirectedPolymer.randomSet_partitionFunction_chaos.json)

## Mathematical statement

**Assumptions**

Use a probability mass function on the index set of the finite sets. Each outcome of positive mass has size at most n. The independent centered coordinates have a common finite variance.

For a random set of size at most n almost surely and independent centered coordinates of common variance v, average the products of 1 + ξ_i over the set law. The coefficients are inclusion probabilities. At degree k the second moment is v^k times the expected number of k-element subsets common to two independent sets.

## Comparison with the literature

**Deduction**

Averaging over the random set gives inclusion probabilities. Squaring these probabilities counts common subsets of two independent copies.

[Compare by topic](../comparisons.html#n18.17)

## Setting and notation

- An inclusion coefficient sums the weights of sets containing the specified finite set.

## Scope

- In the intersection formula two samples of the set are independent. Degree zero includes the constant term.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolynomialChaos.PC3_3

Documented imports. Choose one. Other routes may exist.

```lean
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
theorem randomSet_partitionFunction_chaos : (
∀ {ι : Type uι} [DecidableEq ι] {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₂ : ∀ i, MemLp (ξ i) 2 P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (σSq : ℝ)
  (hv : ∀ i, ∫ η, (ξ i η) ^ 2 ∂P = σSq)
  {α : Type uα} (p : PMF α) (S : α → Finset ι) (n : ℕ) (hS : ∀ a, p a ≠ 0 → (S a).card ≤ n),
  let ψ := fun A : Finset ι => ∑' a, if A ⊆ S a then (p a).toReal else 0
  let W := fun a η => (p a).toReal * ∏ i ∈ S a, (1 + ξ i η)
  let Z := fun η => ∑' a, W a η
  let ψk := fun (k : ℕ) (A : Finset ι) => if A.card = k then ψ A else 0
  let M := fun z : α × α => (p z.1).toReal * (p z.2).toReal
  let L := fun z : α × α => (S z.1 ∩ S z.2).card
  (∀ᵐ η ∂P, Summable (fun a => W a η)) ∧
  HasPolynomialChaos P ξ ψ Z ∧ (∫ η, Z η ∂P) = 1 ∧
  HasSum (fun z => M z * (1 + σSq) ^ L z) (∫ η, (Z η) ^ 2 ∂P) ∧
  ∃ Y : ℕ → Ω → ℝ,
    (∀ k, HasPolynomialChaos P ξ (ψk k) (Y k)) ∧
    (Z =ᵐ[P] fun η => ∑ k ∈ Finset.range (n + 1), Y k η) ∧
    ∀ k : ℕ, Summable (fun A => (ψk k A) ^ 2) ∧
      Summable (fun z => M z * (Nat.choose (L z) k : ℝ)) ∧
      (∫ η, (Y k η) ^ 2 ∂P) = σSq ^ k * (∑' A, (ψk k A) ^ 2) ∧
      (∑' A, (ψk k A) ^ 2) = ∑' z, M z * (Nat.choose (L z) k : ℝ)
)
```

## Related results

- [Theorem 18.16 · Weighted intersection identity for inclusion coefficients](../results/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion

## Cite this result

[DP, Theorem 18.17] · `\cite[Theorem~18.17]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 18.17 in the bibliography](../bibliography.html?q=18.17)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · §2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7) (CSZ17a)](../bibliography.html#CSZ17a-sb)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Equations (3.15), (A.9) and (A.11) (CSZ19b)](../bibliography.html#CSZ19b-r1)

Averaging the expansion over the set law gives inclusion probabilities. Squaring each coefficient counts subsets common to two independent sets. This count also works when the variance is zero. The planar polymer calculation is one example.

**Comparison** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169)

§2.2, (2.5)–(2.7), Remark 2.2 and (1.5)–(1.7)

The comparison uses the multilinear expansion and orthogonality of distinct monomials.

**Free endpoint second moment** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The Dickman subordinator, renewal theorems, and disordered systems](https://doi.org/10.1214/19-EJP353) · [Electronic Journal of Probability 24 (2019), paper 101, 1–40](https://doi.org/10.1214/19-EJP353) · Published text · [arXiv 1805.01465v4](https://arxiv.org/pdf/1805.01465v4)

Published version · (3.15), p. 11, (A.9), p. 31, and (A.10)–(A.11) in §A.2, p. 32 · arXiv 1805.01465v4 · (3.15), p. 11, (A.9), p. 32, and (A.10)–(A.11) in §A.2, p. 33 · In (A.11) the last marked time runs through the duration of the partition function. Formula (A.9) uses the same duration on both sides. The asymptotic estimates of Proposition A.2 are separate.

The proof of Proposition A.2 illustrates the squared coefficients for the planar simple walk. The library counts common subsets of two independent random sets of bounded size and allows zero variance.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Sun and Zygouras · Caravenna and Cottini · Caravenna and Donadini**. Polynomial chaos and orthogonal expansions. Caravenna, Sun and Zygouras, §2.2, (2.5)–(2.7) and Remark 2.2, pp. 12–13 · Caravenna and Cottini, §2.1, (2.1)–(2.6), pp. 2–3 · Caravenna and Donadini, arXiv 2507.10379v2, Proposition 4.2 and Lemma 4.4. Comparison from the recorded source review. Caravenna and Cottini use nonempty sets and unit variances. The library includes a constant term and retains the product of site variances. It requires convergence in mean square. The resampling identity concerns a coupling at each site.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [arXiv 1312.3357v3](https://arxiv.org/pdf/1312.3357v3) · [Article text](https://ems.press/content/serial-article-files/32169) · [Passage](https://ems.press/content/serial-article-files/32169#page=12)

- Francesco Caravenna, Francesca Cottini · [Gaussian limits for subcritical chaos](https://doi.org/10.1214/22-ejp798) · [Electronic Journal of Probability 27 (2022), paper 81, 1–35](https://doi.org/10.1214/22-ejp798) · [arXiv 2112.08242v2](https://arxiv.org/pdf/2112.08242v2) · [Passage](https://doi.org/10.1214/22-ejp798)

- Francesco Caravenna, Anna Donadini · [Enhanced noise sensitivity, 2D directed polymers and Stochastic Heat Flow](https://arxiv.org/pdf/2507.10379v2) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2507.10379v2](https://arxiv.org/pdf/2507.10379v2) · [Passage](https://arxiv.org/pdf/2507.10379v2#page=16)

## Proof idea

Apply the product expansion with the probabilities of the random sets as weights. The size bound gives the required summability. Each squared inclusion probability is the probability that two independent sets both contain the subset. Sum over subsets of the chosen size and use the common variance.

## Lean implementation

The general expansion, projections and resampling use the library’s countable product and mean-square arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.randomSet_partitionFunction_chaos.json)
