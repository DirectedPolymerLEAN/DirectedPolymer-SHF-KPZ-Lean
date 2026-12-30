# Theorem 18.21 · Visit coefficients from transition probabilities and the expected value of an endpoint function

[Numbered index](../numbers.html#n18.21) · [DP, Theorem 18.21]

Reader’s guide · Polynomial chaos and the polymer expansion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_2
#check DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition
```

[Dependency map](../maps/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.html) · [Text](../maps/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.md) · [Data](../maps/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.json)

## Mathematical statement

**Assumptions**

Assume that g is integrable under the law of the endpoint at time n of the reference walk starting from x at time m. Start at (t₀,z₀) = (m,x). For k ≥ 1 take marked arrivals (t_j,z_j) with m < t₁ < ⋯ < t_k ≤ n. The case k = 0 is also allowed.

For each 1 ≤ j ≤ k, take the probability of going from z_{j−1} to z_j in t_j − t_{j−1} steps. Multiply these probabilities, including the transition from the starting site to the first mark. If the product is zero, the visit coefficient is zero. Otherwise g is integrable under the endpoint law of the walk started at (t_k,z_k). The coefficient is the product times the expectation of g at time n under that law. With no marks the product is one and the walk starts at (m,x).

## Comparison with the literature

**Related argument**

The polymer expansion separates the walk visit coefficients from the centered exponential weights. The cited modified product uses different site variables.

[Compare by topic](../comparisons.html#n18.21)

## Setting and notation

- The visit coefficient in Definition 18.19 sums the reference probabilities of paths that make the prescribed arrivals, each multiplied by g at the endpoint.

## Scope

- A marked arrival specifies both the time and the position of the walk. The starting time does not count as an arrival.
- For a single mark and g identically one, the coefficient is the probability of reaching that mark from the starting site.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerChaos.PC4_2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkVisitWeight_eq_prod_transition : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n)
  (x : LatticeSite d) (g : LatticeSite d → ℝ)
  (hg : Summable (fun y => (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y|))
  (k : ℕ) (a : ℕ → ℕ+ × LatticeSite d),
  let t := fun j : ℕ => if j = 0 then m else (a (j - 1)).1.val
  let z := fun j : ℕ => if j = 0 then x else (a (j - 1)).2
  (∀ j < k, t j < t (j + 1)) → t k ≤ n →
  let q := fun (r : ℕ) (y z : LatticeSite d) =>
    (referenceWalkTransitionProbability p 0 r (Nat.zero_le r) y z).toReal
  let Q := ∏ j ∈ Finset.range k, q (t (j + 1) - t j) (z j) (z (j + 1))
  (Q ≠ 0 → Summable (fun y => q (n - t k) (z k) y * |g y|)) ∧
  referenceWalkVisitWeight p m n hmn x g ((Finset.range k).image a) =
    if Q = 0 then 0 else Q * ∑' y, q (n - t k) (z k) y * g y
)
```

## Related results

- [Theorem 18.20 · Support and bound for a visit coefficient](../results/DirectedPolymer.referenceWalkVisitWeight_support_and_bound.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.22 · Independence and moments of centered site weights](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion

## Cite this result

[DP, Theorem 18.21] · `\cite[Theorem~18.21]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 18.21 in the bibliography](../bibliography.html?q=18.21)

- [Tom Alberts, Konstantin Khanin, Jeremy Quastel · Equations (4)–(6) and the proof of Proposition 5.4 (AKQ14)](../bibliography.html#AKQ14-r1)
- [Francesco Caravenna, Francesca Cottini, Maurizia Rossi · (2.2), p. 2609, (3.1)–(3.4), p. 2612, and Remark 3.1, p. 2613 (CCR25)](../bibliography.html#CCR25-sc)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · §7, proof of Theorem 3.8, Step 2, (7.4)–(7.5), pp. 46–47 (CSZ17a)](../bibliography.html#CSZ17a-sc)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Definition 2.1 and equations (4.1)–(4.2) (CSZ17b)](../bibliography.html#CSZ17b-r1)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Section 3.3, equations (3.15) and (3.19) (CSZ23)](../bibliography.html#CSZ23-r1)

Alberts, Khanin and Quastel expand a modified product over arrival times. Their proof of Proposition 5.4 explains how to use the centered exponential weight. Section 7 of Polynomial chaos and scaling limits of disordered systems treats a conditioned endpoint.

**Free endpoint expansion** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Universality in marginally relevant disordered systems](https://doi.org/10.1214/17-aap1276) · [The Annals of Applied Probability 27(5) (2017), 3050–3112](https://doi.org/10.1214/17-aap1276) · Published text · [arXiv 1510.06287v3](https://arxiv.org/pdf/1510.06287v3)

Published version · Definition 2.1, p. 3055, and (4.1)–(4.2), p. 3069 · arXiv 1510.06287v3 · Definition 2.1, p. 5, and (4.1)–(4.2), p. 16 · The normalization agrees in both versions. The convention of treating the variance as one is discussed after (5.7), p. 3075 in print and p. 21 in the preprint.

The product in (4.1) gives the visit probability when the function of the endpoint is one. The library also treats a nonconstant integrable function and separates the case of a zero transition product.

**Expansion over an interval** · Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · Published text · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3)

Published version · (2.2), p. 2609, (3.1)–(3.4), p. 2612, and Remark 3.1, p. 2613 · arXiv 2307.02453v3 · (2.2), p. 7, (3.1)–(3.4) and Remark 3.1, p. 10 · The first transition in (3.4) runs from time zero in both versions. In the journal Remark 3.1 moves to the following page.

In (3.4) the first transition starts at time zero, even when the first active time is later. In the library it starts at the prescribed initial time. Subsequent factors use the gaps between visits. A nonzero product allows a final conditional average of the function of the endpoint.

**Earlier expansion** · Tom Alberts, Konstantin Khanin, Jeremy Quastel · [The intermediate disorder regime for directed polymers in dimension 1+1](https://doi.org/10.1214/13-AOP858) · [The Annals of Probability 42(3) (2014), 1212–1256](https://doi.org/10.1214/13-AOP858) · Published text · [arXiv 1202.4398v3](https://arxiv.org/pdf/1202.4398v3)

Published version · (4)–(6), p. 1217, with the starting point on p. 1218 · arXiv 1202.4398v3 · (4)–(6), pp. 6–7 · The modified product in (4) is expanded in (6) in both editions. The normalized exponential weight enters in the proof of Proposition 5.4.

The Markov property gives the product of transition probabilities in (6) for the simple walk. The library includes an integrable function of the endpoint and treats an unreachable sequence of marks separately.

**Comparison** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169)

§7, proof of Theorem 3.8, Step 2, (7.4)–(7.5), pp. 46–47

The polymer expansion has a conditioned endpoint. Equations (3.3)–(3.4) concern pinning.

**Comparison** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The critical 2d stochastic heat flow](https://doi.org/10.1007/s00222-023-01184-7) · [Inventiones Mathematicae 233 (2023), 325–460](https://doi.org/10.1007/s00222-023-01184-7) · [Article text](https://link.springer.com/content/pdf/10.1007/s00222-023-01184-7.pdf#page=24) · [arXiv 2109.03766v3](https://arxiv.org/pdf/2109.03766v3)

Published version · §3.3, (3.13)–(3.19), pp. 348–350 · arXiv 2109.03766v3 · (3.13)–(3.19) · The equation numbers agree. See pp. 17–18 in the earlier text.

Equation (3.15) gives the expansion between two points. Equation (3.19) averages the endpoints. Disorder is sampled only at strictly interior times. The library includes the last arrival unless that layer is excluded.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Sun and Zygouras · Caravenna, Cottini and Rossi · Alberts, Khanin and Quastel**. Directed polymer expansions. Caravenna, Sun and Zygouras, Universality, (4.1)–(4.3), pp. 3069–3070, and after (5.7), p. 3075 · Polynomial chaos, §7, (7.4)–(7.5), pp. 46–47, with (3.3)–(3.4) on p. 20 for pinning · Caravenna, Cottini and Rossi, (2.2), p. 2609, and (3.4), p. 2612 · Alberts, Khanin and Quastel, (4)–(6), pp. 1217–1218, and proof of Proposition 5.4, pp. 1241–1242 · Caravenna, Sun and Zygouras, The Dickman subordinator, (3.15), p. 11, and (A.9)–(A.11), pp. 31–32. Comparison from the recorded source review. The first article expands the free endpoint sum. In the second, Section 7 conditions on the endpoint. In the third the walk starts at time zero even when the disorder acts later. The library can instead fix the position at the left boundary and include a function of the endpoint. The modified product in (6) gives the exponential model after substitution of the normalized weight from Proposition 5.4. The Dickman article sums squared coefficients for the planar simple walk.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Universality in marginally relevant disordered systems](https://doi.org/10.1214/17-aap1276) · [The Annals of Applied Probability 27(5) (2017), 3050–3112](https://doi.org/10.1214/17-aap1276) · [arXiv 1510.06287v3](https://arxiv.org/pdf/1510.06287v3) · [Passage](https://doi.org/10.1214/17-aap1276)

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [arXiv 1312.3357v3](https://arxiv.org/pdf/1312.3357v3) · [Article text](https://ems.press/content/serial-article-files/32169) · [Passage](https://ems.press/content/serial-article-files/32169#page=46)

- Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3) · [Passage](https://doi.org/10.1214/25-aap2182)

- Tom Alberts, Konstantin Khanin, Jeremy Quastel · [The intermediate disorder regime for directed polymers in dimension 1+1](https://doi.org/10.1214/13-AOP858) · [The Annals of Probability 42(3) (2014), 1212–1256](https://doi.org/10.1214/13-AOP858) · [arXiv 1202.4398v3](https://arxiv.org/pdf/1202.4398v3) · [Passage](https://doi.org/10.1214/13-AOP858)

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The Dickman subordinator, renewal theorems, and disordered systems](https://doi.org/10.1214/19-EJP353) · [Electronic Journal of Probability 24 (2019), paper 101, 1–40](https://doi.org/10.1214/19-EJP353) · [arXiv 1805.01465v4](https://arxiv.org/pdf/1805.01465v4) · [Passage](https://doi.org/10.1214/19-EJP353)

## Proof idea

Split the walk at the ordered marks. Independence of the successive increments gives the product of the transition probabilities and leaves the endpoint law from the last mark. A zero product gives zero contribution. For a positive product, divide the absolute integrability bound by it.

## Lean implementation

The polymer coefficients use the general polynomial chaos formalization and the reference walk calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.json)
