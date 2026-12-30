# Theorem 18.22 · Independence and moments of centered site weights

[Numbered index](../numbers.html#n18.22) · [DP, Theorem 18.22]

Reader’s guide · Polynomial chaos and the polymer expansion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_3
#check DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments
```

[Dependency map](../maps/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.html) · [Text](../maps/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md) · [Data](../maps/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.json)

## Mathematical statement

**Assumptions**

Use independent copies of a disorder with admissible β and finite variance of the normalized weight.

With independent identically distributed disorder and finite normalized site variance, the centered weights ξ are independent, have mean zero and have second moment σ(β)².

## Comparison with the literature

**Related argument**

The polymer expansion separates the walk visit coefficients from the centered exponential weights. The cited modified product uses different site variables.

[Compare by topic](../comparisons.html#n18.22)

## Setting and notation

- Index the disorder variables by any set. Write σ(β)² for the variance of a normalized weight.

## Scope

- The assertion concerns the centered weights themselves. No choice of walk or endpoint is needed.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerChaos.PC4_3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedDisorderWeight_sub_one_independent_moments : (
∀ {ι : Type uι} {Ω : Type u} [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P) (hLaw : ∀ i, IdentDistrib (ω i) id P ν),
  let ξ := fun i η => (normalizedDisorderWeight ν β hExp (ω i η)).val - 1
  let σSq := (normalizedDisorderWeightVariance ν β hExp).toReal
  iIndepFun ξ P ∧ (∀ i, MemLp (ξ i) 2 P) ∧ (∀ i, ∫ η, ξ i η ∂P = 0) ∧
    (∀ i, ∫ η, ξ i η ^ 2 ∂P = σSq)
)
```

## Related results

- [Theorem 15.5 · Right derivative of the normalized weight at zero](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.6 · Site weight variance as inverse temperature tends to zero](../results/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 18.21 · Visit coefficients from transition probabilities and the expected value of an endpoint function](../results/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion

## Cite this result

[DP, Theorem 18.22] · `\cite[Theorem~18.22]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 18.22 in the bibliography](../bibliography.html?q=18.22)

- [Tom Alberts, Konstantin Khanin, Jeremy Quastel · Equations (4)–(6) and the proof of Proposition 5.4 (AKQ14)](../bibliography.html#AKQ14-r1)
- [Francesco Caravenna, Francesca Cottini, Maurizia Rossi · Equations (3.1)–(3.4) and Remark 3.1 (CCR25)](../bibliography.html#CCR25-r2)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · §7, proof of Theorem 3.8, Step 2, (7.4)–(7.5), pp. 46–47 (CSZ17a)](../bibliography.html#CSZ17a-sc)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Definition 2.1 and equations (4.1)–(4.2) (CSZ17b)](../bibliography.html#CSZ17b-r1)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Section 3.3, equations (3.15) and (3.19) (CSZ23)](../bibliography.html#CSZ23-r1)

Alberts, Khanin and Quastel expand a modified product over arrival times. Their proof of Proposition 5.4 explains how to use the centered exponential weight. Section 7 of Polynomial chaos and scaling limits of disordered systems treats a conditioned endpoint.

**Free endpoint expansion** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Universality in marginally relevant disordered systems](https://doi.org/10.1214/17-aap1276) · [The Annals of Applied Probability 27(5) (2017), 3050–3112](https://doi.org/10.1214/17-aap1276) · Published text · [arXiv 1510.06287v3](https://arxiv.org/pdf/1510.06287v3)

Published version · Definition 2.1, p. 3055, and (4.1)–(4.2), p. 3069 · arXiv 1510.06287v3 · Definition 2.1, p. 5, and (4.1)–(4.2), p. 16 · The normalization agrees in both versions. The convention of treating the variance as one is discussed after (5.7), p. 3075 in print and p. 21 in the preprint.

The paper divides the centered weight by the inverse temperature. Its variance therefore tends to one in the stated scaling. The library keeps the centered weight itself, with its exact variance at the fixed parameter, including zero.

**Expansion over an interval** · Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · Published text · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3)

Published version · (2.2), p. 2609, (3.1)–(3.4), p. 2612, and Remark 3.1, p. 2613 · arXiv 2307.02453v3 · (2.2), p. 7, (3.1)–(3.4) and Remark 3.1, p. 10 · The first transition in (3.4) runs from time zero in both versions. In the journal Remark 3.1 moves to the following page.

Use the independence, centering and variance in (3.1)–(3.2). The library assumes a finite variance of the normalized site weight at the chosen parameter. It needs neither the quasi-critical scaling nor the higher moment bound in (3.2).

**Centering the site weight** · Tom Alberts, Konstantin Khanin, Jeremy Quastel · [The intermediate disorder regime for directed polymers in dimension 1+1](https://doi.org/10.1214/13-AOP858) · [The Annals of Probability 42(3) (2014), 1212–1256](https://doi.org/10.1214/13-AOP858) · Published text · [arXiv 1202.4398v3](https://arxiv.org/pdf/1202.4398v3)

Published version · Proof of Proposition 5.4, pp. 1241–1242 · arXiv 1202.4398v3 · Proof of Proposition 5.4, pp. 31–32 · Use the single-site identity at the end of p. 1241. Multiplying over the path includes one normalization factor per step.

The proof expresses the normalized exponential weight as one plus a scaled centered variable. The library retains the exact variance of the centered weight at a fixed admissible temperature when it is finite. No scaling limit is used.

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

Apply the same measurable transformation to each independent disorder variable. Normalization gives mean one before centering, and subtracting this mean turns the variance formula into the second moment of the centered weight.

## Lean implementation

The polymer coefficients use the general polynomial chaos formalization and the reference walk calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.json)
