# Theorem 7.3 · Negative normalized free energy implies strong disorder

[Numbered index](../numbers.html#n7.3) · [DP, Theorem 7.3]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.TiltedBlocksAndDisorder
#check DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg
```

[Dependency map](../maps/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.html) · [Text](../maps/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · [Data](../maps/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.json)

## Mathematical statement

**Assumptions**

Take an independent environment with integrable common law and a finite exponential moment at the real β in question.

For integrable disorder and an admissible parameter β, strictly negative normalized free energy implies strong disorder at every fixed starting site.

### Compare statements and assumptions

- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)



## Comparison with the literature

**Deduction**

Positive limiting weight forces zero logarithmic growth per step. The free energy limit then gives the stated phase implication.

[Compare by topic](../comparisons.html#n7.3)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- These implications leave open what follows from zero normalized free energy alone.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.TiltedBlocksAndDisorder.NegativeFreeEnergyStrongDisorder

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.TiltedBlocksAndDisorder
```

## Pass from negative free energy to strong disorder

Supply the common-law proofs before independence in this theorem. The hypothesis on free energy is strict. At zero this application gives no conclusion.

```lean
import DirectedPolymer.TiltedBlocksAndDisorder

open MeasureTheory ProbabilityTheory DirectedPolymer

example {d : ℕ+} {Ω : Type} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (he : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ha : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (hneg : normalizedFreeEnergy p ν β he ha < 0) :
    StrongDisorder p ν β he P ω x := by
  exact strongDisorder_of_normalizedFreeEnergy_neg p ν β he ha P ω hl hi x hneg
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem strongDisorder_of_normalizedFreeEnergy_neg : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P) (x : LatticeSite d),
  normalizedFreeEnergy p ν β hExp hAbs < 0 →
    StrongDisorder p ν β hExp P ω x
)
```

## Related results

- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · Martingales and disorder phases
- [Theorem 3.25 · Maximal and fractional moments in strong disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md) · Martingales and disorder phases
- [Definition 5.1 · Normalized limiting free energy](../results/DirectedPolymer.normalizedFreeEnergy.md) · Free energy and critical points
- [Theorem 6.5 · Strong disorder and almost sure divergence of the endpoint overlap series](../results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md) · Visits and overlap
- [Theorem 7.4 · Normalized free energy bound from geometric bounds on moments](../results/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.md) · Changes of measure and coarse graining
- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · Martingales and disorder phases
- [Theorem 5.28 · Limit, supremum and bounds for normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_characterization.md) · Free energy and critical points
- [Theorem 5.2 · Zero normalized free energy up to the critical point](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · Free energy and critical points
- [Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.3] · `\cite[Theorem~7.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.3 in the bibliography](../bibliography.html?q=7.3)

- [Erik Bates · §1.1, p. 3, §2.1, Proposition 2.1, p. 9, and §2.2, Proposition 2.4, p. 11 (Bat18)](../bibliography.html#Bat18-sn)
- [Francis Comets, Nobuo Yoshida · Equation (3.8) and Theorem 3.2(b) (CY06)](../bibliography.html#r-energy)

A positive martingale limit has zero logarithmic growth per unit time. Combine this with the established free-energy limit to obtain the phase implication in the stated direction.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Free energy comparison** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §1.1, p. 3, §2.1, Proposition 2.1, p. 9, and §2.2, Proposition 2.4, p. 11 · arXiv 1708.03713v4 · §2.1, Proposition 2.1, and §2.2, Proposition 2.4, pp. 7–9 · Proposition 2.4 is on p. 11 in print. The argument begins on p. 10 of the preprint.

The comparison concerns the sign after subtracting the annealed value. The library relates the limiting expected log to a positive martingale limit with its own integrability argument. These implications do not identify the phase thresholds.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

## Proof idea

Weak disorder would force the normalized free energy to vanish, contradicting strict negativity. The zero-one law leaves strong disorder as the only possibility.

## Lean implementation

The library uses finite tilts, product measures, independent blocks and earlier free-energy estimates. The source notes distinguish the companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.json)
