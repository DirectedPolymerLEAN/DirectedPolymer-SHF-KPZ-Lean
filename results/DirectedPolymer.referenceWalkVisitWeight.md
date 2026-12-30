# Definition 18.19 · Weighted sum over paths with prescribed arrivals

[Numbered index](../numbers.html#n18.19) · [DP, Definition 18.19]

Reader’s guide · Polynomial chaos and the polymer expansion · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight
#check DirectedPolymer.referenceWalkVisitWeight
```

[Dependency map](../maps/DirectedPolymer.referenceWalkVisitWeight.html) · [Text](../maps/DirectedPolymer.referenceWalkVisitWeight.md) · [Data](../maps/DirectedPolymer.referenceWalkVisitWeight.json)

## Mathematical statement

**Assumptions**

Fix a reference walk starting from x at time m, a terminal time n ≥ m, a real function g of the endpoint and a finite set of marked times and positions.

Sum the reference probability of each path multiplied by the value of g at its endpoint, retaining only paths that make every prescribed arrival. A mark counts only at an arrival time m < t ≤ n. If any mark lies outside this range, the sum is zero.

## Setting and notation

- The reference walk has independent increments with common law p. The visit coefficient uses the reference path probabilities and the endpoint function g.

## Scope

- A marked arrival specifies both the time and the position of the walk. The starting time does not count as an arrival.
- When the sum is absolutely convergent, it equals the expectation of the endpoint function multiplied by the indicator of the prescribed arrivals. The Lean definition itself imposes no integrability assumption.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight

Documented imports. Choose one. Other routes may exist.

```lean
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
@[expose] public noncomputable def referenceWalkVisitWeight {d : ℕ+}
    (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (g : LatticeSite d → ℝ) (A : Finset (ℕ+ × LatticeSite d)) : ℝ :=
  ∑' a : PathIncrements d (n - m),
    if A ⊆ pathArrivalSites m n hmn x a then
      (referencePathProbability p a).toReal * g (pathPosition m n x a ⟨n, hmn, le_rfl⟩)
    else 0
```

## Related results

- [Definition 18.18 · Arrival times and sites of a path](../results/DirectedPolymer.pathArrivalSites.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.20 · Support and bound for a visit coefficient](../results/DirectedPolymer.referenceWalkVisitWeight_support_and_bound.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion

## Cite this result

[DP, Definition 18.19] · `\cite[Definition~18.19]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 18.19 in the bibliography](../bibliography.html?q=18.19)

- [Tom Alberts, Konstantin Khanin, Jeremy Quastel · Equations (4)–(6) and the proof of Proposition 5.4 (AKQ14)](../bibliography.html#AKQ14-r1)
- [Francesco Caravenna, Francesca Cottini, Maurizia Rossi · (2.2), p. 2609, (3.1)–(3.4), p. 2612, and Remark 3.1, p. 2613 (CCR25)](../bibliography.html#CCR25-sc)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · §7, proof of Theorem 3.8, Step 2, (7.4)–(7.5), pp. 46–47 (CSZ17a)](../bibliography.html#CSZ17a-sc)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Definition 2.1 and equations (4.1)–(4.2) (CSZ17b)](../bibliography.html#CSZ17b-r1)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Section 3.3, equations (3.15) and (3.19) (CSZ23)](../bibliography.html#CSZ23-r1)

Alberts, Khanin and Quastel expand a modified product over arrival times. Their proof of Proposition 5.4 explains how to use the centered exponential weight. Section 7 of Polynomial chaos and scaling limits of disordered systems treats a conditioned endpoint.

**Free endpoint expansion** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Universality in marginally relevant disordered systems](https://doi.org/10.1214/17-aap1276) · [The Annals of Applied Probability 27(5) (2017), 3050–3112](https://doi.org/10.1214/17-aap1276) · Published text · [arXiv 1510.06287v3](https://arxiv.org/pdf/1510.06287v3)

Published version · Definition 2.1, p. 3055, and (4.1)–(4.2), p. 3069 · arXiv 1510.06287v3 · Definition 2.1, p. 5, and (4.1)–(4.2), p. 16 · The normalization agrees in both versions. The convention of treating the variance as one is discussed after (5.7), p. 3075 in print and p. 21 in the preprint.

For a free endpoint the joint probability of the selected visits is the coefficient once the inverse temperature is absorbed into the centered weight. The library can also insert a function of the endpoint.

**Expansion over an interval** · Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · Published text · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3)

Published version · (2.2), p. 2609, (3.1)–(3.4), p. 2612, and Remark 3.1, p. 2613 · arXiv 2307.02453v3 · (2.2), p. 7, (3.1)–(3.4) and Remark 3.1, p. 10 · The first transition in (3.4) runs from time zero in both versions. In the journal Remark 3.1 moves to the following page.

The paper starts the walk at time zero and activates the weights later. The library prescribes the site at the left boundary and permits an integrable function of the endpoint. Averaging over the position at that boundary recovers the earlier start for a constant function equal to one.

**Earlier expansion** · Tom Alberts, Konstantin Khanin, Jeremy Quastel · [The intermediate disorder regime for directed polymers in dimension 1+1](https://doi.org/10.1214/13-AOP858) · [The Annals of Probability 42(3) (2014), 1212–1256](https://doi.org/10.1214/13-AOP858) · Published text · [arXiv 1202.4398v3](https://arxiv.org/pdf/1202.4398v3)

Published version · (4)–(6), p. 1217, with the starting point on p. 1218 · arXiv 1202.4398v3 · (4)–(6), pp. 6–7 · The modified product in (4) is expanded in (6) in both editions. The normalized exponential weight enters in the proof of Proposition 5.4.

In (6) the coefficient of a product of marked weights is the probability of the visits for a simple walk with free endpoint. The library can also weight the last position by a function of the endpoint.

**Convention** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169)

§7, proof of Theorem 3.8, Step 2, (7.4)–(7.5), pp. 46–47

The polymer expansion has a conditioned endpoint. Equations (3.3)–(3.4) concern pinning.

**Convention** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The critical 2d stochastic heat flow](https://doi.org/10.1007/s00222-023-01184-7) · [Inventiones Mathematicae 233 (2023), 325–460](https://doi.org/10.1007/s00222-023-01184-7) · [Article text](https://link.springer.com/content/pdf/10.1007/s00222-023-01184-7.pdf#page=24) · [arXiv 2109.03766v3](https://arxiv.org/pdf/2109.03766v3)

Published version · §3.3, (3.13)–(3.19), pp. 348–350 · arXiv 2109.03766v3 · (3.13)–(3.19) · The equation numbers agree. See pp. 17–18 in the earlier text.

Equation (3.15) gives the expansion between two points. Equation (3.19) averages the endpoints. Disorder is sampled only at strictly interior times. The library includes the last arrival unless that layer is excluded.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Caravenna, Sun and Zygouras · Caravenna, Cottini and Rossi · Alberts, Khanin and Quastel**. Directed polymer expansions. Caravenna, Sun and Zygouras, Universality, (4.1)–(4.3), pp. 3069–3070, and after (5.7), p. 3075 · Polynomial chaos, §7, (7.4)–(7.5), pp. 46–47, with (3.3)–(3.4) on p. 20 for pinning · Caravenna, Cottini and Rossi, (2.2), p. 2609, and (3.4), p. 2612 · Alberts, Khanin and Quastel, (4)–(6), pp. 1217–1218, and proof of Proposition 5.4, pp. 1241–1242 · Caravenna, Sun and Zygouras, The Dickman subordinator, (3.15), p. 11, and (A.9)–(A.11), pp. 31–32. Comparison from the recorded source review. The first article expands the free endpoint sum. In the second, Section 7 conditions on the endpoint. In the third the walk starts at time zero even when the disorder acts later. The library can instead fix the position at the left boundary and include a function of the endpoint. The modified product in (6) gives the exponential model after substitution of the normalized weight from Proposition 5.4. The Dickman article sums squared coefficients for the planar simple walk.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Universality in marginally relevant disordered systems](https://doi.org/10.1214/17-aap1276) · [The Annals of Applied Probability 27(5) (2017), 3050–3112](https://doi.org/10.1214/17-aap1276) · [arXiv 1510.06287v3](https://arxiv.org/pdf/1510.06287v3) · [Passage](https://doi.org/10.1214/17-aap1276)

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [arXiv 1312.3357v3](https://arxiv.org/pdf/1312.3357v3) · [Article text](https://ems.press/content/serial-article-files/32169) · [Passage](https://ems.press/content/serial-article-files/32169#page=46)

- Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3) · [Passage](https://doi.org/10.1214/25-aap2182)

- Tom Alberts, Konstantin Khanin, Jeremy Quastel · [The intermediate disorder regime for directed polymers in dimension 1+1](https://doi.org/10.1214/13-AOP858) · [The Annals of Probability 42(3) (2014), 1212–1256](https://doi.org/10.1214/13-AOP858) · [arXiv 1202.4398v3](https://arxiv.org/pdf/1202.4398v3) · [Passage](https://doi.org/10.1214/13-AOP858)

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The Dickman subordinator, renewal theorems, and disordered systems](https://doi.org/10.1214/19-EJP353) · [Electronic Journal of Probability 24 (2019), paper 101, 1–40](https://doi.org/10.1214/19-EJP353) · [arXiv 1805.01465v4](https://arxiv.org/pdf/1805.01465v4) · [Passage](https://doi.org/10.1214/19-EJP353)

## Lean implementation

The polymer coefficients use the general polynomial chaos formalization and the reference walk calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkVisitWeight.json)
