# Theorem 18.2 · Polynomial chaos expansion of the normalized partition function

[Numbered index](../numbers.html#n18.2) · [DP, Theorem 18.2]

Reader’s guide · Polynomial chaos and the polymer expansion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_4
#check DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.json)

## Mathematical statement

**Assumptions**

Use independent copies of a disorder with admissible β and finite variance of the normalized weight.

The normalized partition function with free endpoint has a polynomial chaos expansion in the centered site weights Y − 1. The coefficient of each set of marks is its joint visit probability under the reference walk. For marks in (m,n] ordered by increasing time it is a product of transition probabilities. Terms of degree greater than n − m vanish.

## Comparison with the literature

**Different setting**

Alberts, Khanin and Quastel expand a modified product for one-dimensional simple walk. For the normalized exponential product here, the mean-square expansion allows arbitrary lattice increments.

[Alberts, Khanin and Quastel (2014) · equation (6) and proof of Proposition 5.4](https://doi.org/10.1214/13-AOP858)

Alberts, Khanin and Quastel expand a modified product for one-dimensional simple walk. The proof of their Proposition 5.4 also describes the centered exponential weight. For a free endpoint and finite site weight variance, the expansion here converges in mean square even with infinitely many possible spatial choices at a fixed degree.

[Compare by topic](../comparisons.html#n18.2)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The degree counts distinct marked arrival times. The walk starts at the given site and the endpoint is free.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerChaos.PC4_4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_hasPolynomialChaos : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ i, IdentDistrib (ω i) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let ξ := fun i η => (normalizedDisorderWeight ν β hExp (ω i η)).val - 1
  let Z := fun x η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun i => ω i η) m n hmn x
  let ψ := referenceWalkVisitWeight p m n hmn x (fun _ => 1)
  (∀ᵐ η ∂P, Z x η < ⊤) ∧
  HasPolynomialChaos P ξ ψ (fun η => (Z x η).toReal) ∧
  (∀ A : Finset (ℕ+ × LatticeSite d), A.card > n - m → ψ A = 0) ∧
  (∀ (k : ℕ) (a : ℕ → ℕ+ × LatticeSite d),
    let t := fun j : ℕ => if j = 0 then m else (a (j - 1)).1.val
    let z := fun j : ℕ => if j = 0 then x else (a (j - 1)).2
    (∀ j < k, t j < t (j + 1)) → t k ≤ n →
    ψ ((Finset.range k).image a) =
      ∏ j ∈ Finset.range k, (referenceWalkTransitionProbability p 0 (t (j + 1) - t j)
        (Nat.zero_le _) (z j) (z (j + 1))).toReal)
)
```

## Related results

- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · Polynomial chaos and the polymer expansion
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · Spatial covariance and meetings of two paths
- [Theorem 18.22 · Independence and moments of centered site weights](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md) · Polynomial chaos and the polymer expansion
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · Paths and partition functions

## Cite this result

[DP, Theorem 18.2] · `\cite[Theorem~18.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

We use the mean-square expansion for arbitrary lattice increments with a free endpoint and finite site weight variance [DP, Theorem 18.2]. Compare the modified product and centered exponential weight in Alberts, Khanin and Quastel (2014, equation (6) and proof of Proposition 5.4).

~~~tex
We use the mean-square expansion for arbitrary lattice increments with a free endpoint and finite site weight variance~\cite[Theorem~18.2]{DirectedPolymer010}. Compare the modified product and centered exponential weight in Alberts, Khanin and Quastel~\cite[equation (6) and proof of Proposition 5.4]{AlbertsKhaninQuastel2014}.
~~~

[Paper and library BibTeX](../citations/theorem-18.2.bib)

## Mathematical sources

[Find Theorem 18.2 in the bibliography](../bibliography.html?q=18.2)

- [Tom Alberts, Konstantin Khanin, Jeremy Quastel · Equations (4)–(6) and the proof of Proposition 5.4 (AKQ14)](../bibliography.html#AKQ14-r1)
- [Francesco Caravenna, Francesca Cottini, Maurizia Rossi · Equations (3.1)–(3.4) and Remark 3.1 (CCR25)](../bibliography.html#CCR25-r2)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Proof of Theorem 3.8, equations (7.4)–(7.5) (CSZ17a)](../bibliography.html#CSZ17a-r2)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Definition 2.1 and equations (4.1)–(4.2) (CSZ17b)](../bibliography.html#CSZ17b-r1)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Section 3.3, equations (3.15) and (3.19) (CSZ23)](../bibliography.html#CSZ23-r1)

Alberts, Khanin and Quastel expand a modified product over arrival times. Their proof of Proposition 5.4 explains how to use the centered exponential weight. Section 7 of Polynomial chaos and scaling limits of disordered systems treats a conditioned endpoint. The library proves convergence in mean square. The number of degrees is finite, but the number of spatial choices at one degree may be infinite.

**Free endpoint expansion** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Universality in marginally relevant disordered systems](https://doi.org/10.1214/17-aap1276) · [The Annals of Applied Probability 27(5) (2017), 3050–3112](https://doi.org/10.1214/17-aap1276) · Published text · [arXiv 1510.06287v3](https://arxiv.org/pdf/1510.06287v3)

Published version · Definition 2.1, p. 3055, and (4.1)–(4.2), p. 3069 · arXiv 1510.06287v3 · Definition 2.1, p. 5, and (4.1)–(4.2), p. 16 · The normalization agrees in both versions. The convention of treating the variance as one is discussed after (5.7), p. 3075 in print and p. 21 in the preprint.

Multiplying each noise variable in (4.2) by the corresponding temperature factor in (4.1) gives the centered weight used here. The finite-duration expansion needs independence and square integrability, without a marginal scaling assumption or a local limit theorem.

**Expansion over an interval** · Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · Published text · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3)

Published version · (2.2), p. 2609, (3.1)–(3.4), p. 2612, and Remark 3.1, p. 2613 · arXiv 2307.02453v3 · (2.2), p. 7, (3.1)–(3.4) and Remark 3.1, p. 10 · The first transition in (3.4) runs from time zero in both versions. In the journal Remark 3.1 moves to the following page.

For the free endpoint expansion with a fixed starting site, set the left boundary to zero in (3.4), then translate time. With a positive left boundary the paper still averages over the unweighted initial walk. The library allows arbitrary lattice increments and proves convergence in mean square.

**Earlier expansion and normalization** · Tom Alberts, Konstantin Khanin, Jeremy Quastel · [The intermediate disorder regime for directed polymers in dimension 1+1](https://doi.org/10.1214/13-AOP858) · [The Annals of Probability 42(3) (2014), 1212–1256](https://doi.org/10.1214/13-AOP858) · Published text · [arXiv 1202.4398v3](https://arxiv.org/pdf/1202.4398v3)

Published version · (4)–(6), pp. 1217–1218, and proof of Proposition 5.4, pp. 1241–1242 · arXiv 1202.4398v3 · (4)–(6), pp. 6–7, and proof of Proposition 5.4, pp. 31–32 · In both editions use the normalization in the proposition. When multiplying the single-site identity over all steps, divide the original partition function by its mean.

Equation (6) expands the modified product for a simple walk in one dimension. The single-site identity in the later proof gives the normalized exponential product. The library treats arbitrary lattice increments at fixed duration and proves convergence in mean square.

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

Write each site weight as one plus its centered value and expand the product over the arrival sites of a walk. Averaging over the walk gives the mean-square expansion with each coefficient equal to the probability of visiting all the prescribed sites at their specified times. The Markov property factors this probability into successive transitions for strictly increasing times. There is only one arrival per step, so every term of degree greater than the duration vanishes.

## Lean implementation

The polymer coefficients use the general polynomial chaos formalization and the reference walk calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.json)
