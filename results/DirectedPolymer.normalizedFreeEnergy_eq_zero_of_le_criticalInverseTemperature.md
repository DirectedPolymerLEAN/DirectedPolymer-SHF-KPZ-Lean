# Theorem 5.2 · Zero normalized free energy up to the critical point

[Numbered index](../numbers.html#n5.2) · [DP, Theorem 5.2]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature
```

[Dependency map](../maps/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.html) · [Text](../maps/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · [Data](../maps/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.json)

## Mathematical statement

**Assumptions**

For integrable disorder put Fₙ = E[log Wₙ]/n and fₙ = Fₙ + λ for n ≥ 1. Write F and f for the corresponding limits.

For integrable disorder and every admissible β ≥ 0 with β ≤ β_(c), the normalized free energy F(β) is zero. This includes a finite admissible critical point, without assuming weak disorder there.

## Comparison with the literature

**Deduction · Manuscript comparison**

Pass to an admissible endpoint using continuity and convexity before subtracting the annealed term.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n5.2)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.
- For two independent copies of the reference walk, rⱼ is the probability of a meeting at time j. G sums rⱼ over j ≥ 1 and excludes time zero. The variance of Y is σ(β)².

## Scope

- Vanishing normalized free energy at the critical point does not determine the disorder phase. If the critical point is zero, weak disorder there follows from the separate result at β = 0.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FreeEnergyAndL2.A6

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergyAndL2
```

## Use a bound by the critical inverse temperature

At an admissible nonnegative parameter, a bound by the phase threshold suffices. This includes equality. The example below this one starts instead from the second-moment threshold.

```lean
import DirectedPolymer.FreeEnergyAndL2

open MeasureTheory DirectedPolymer

example {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAbs : Integrable (fun r : ℝ => |r|) ν) (β : ℝ) (hb : 0 ≤ β)
    (he : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hc : ENNReal.ofReal β ≤ criticalInverseTemperature p ν) :
    normalizedFreeEnergy p ν β he hAbs = 0 := by
  exact normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature p ν hAbs β hb he hc
```

## Deduce vanishing free energy up to and including the second-moment threshold

Use the order of the two thresholds. The argument includes the endpoint and requires the exponential moment at the parameter.

```lean
import DirectedPolymer.FreeEnergyAndL2

open MeasureTheory DirectedPolymer

example {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAbs : Integrable (fun r : ℝ => |r|) ν) (β : ℝ) (hb : 0 ≤ β)
    (he : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (h : ENNReal.ofReal β ≤ l2CriticalInverseTemperature p ν) :
    normalizedFreeEnergy p ν β he hAbs = 0 := by
  exact normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature
    p ν hAbs β hb he
    (h.trans (l2CriticalInverseTemperature_le_criticalInverseTemperature p ν))
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (β : ℝ) (hβ : 0 ≤ β) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hle : ENNReal.ofReal β ≤ criticalInverseTemperature p ν),
  normalizedFreeEnergy p ν β hExp hAbs = 0
)
```

## Related results

- [Theorem 3.3 · Weak disorder below the critical point](../results/DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.md) · Martingales and disorder phases
- [Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · Changes of measure and coarse graining
- [Definition 3.4 · Critical inverse temperature for weak disorder](../results/DirectedPolymer.criticalInverseTemperature.md) · Martingales and disorder phases
- [Theorem 3.8 · Weak disorder at zero inverse temperature](../results/DirectedPolymer.weakDisorder_zero.md) · Martingales and disorder phases
- [Theorem 3.11 · Strong disorder above the critical point](../results/DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt.md) · Martingales and disorder phases
- [Theorem 5.28 · Limit, supremum and bounds for normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_characterization.md) · Free energy and critical points
- [Theorem 5.32 · Monotonicity of normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le.md) · Free energy and critical points
- [Theorem 5.39 · Continuity and uniform convergence of free energies](../results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md) · Free energy and critical points
- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · Free energy and critical points
- [Theorem 5.3 · Collision bound at the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.2] · `\cite[Theorem~5.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.2 in the bibliography](../bibliography.html?q=5.2)

- [Erik Bates · Proposition 2.4 and Remark 2.5 (Bat18)](../bibliography.html#Bat18-r3)
- [Francis Comets, Nobuo Yoshida · Theorem 3.2 (CY06)](../bibliography.html#thm-3-2)
- [Path Overlap submission · Equations (1.7)–(1.9), p. 3, and Remark A.2, p. 30 (MS)](../bibliography.html#ms-ref-5-2)

Use convexity for the unnormalized free energy. Subtract the one-site log moment only after making the convex comparison. Passing to an endpoint requires admissibility there.

Li, Sun, Wei and Zhang, submission copy, Equations (1.7)–(1.9), p. 3, and Remark A.2, p. 30. Weak disorder gives zero normalized free energy below the critical point. Continuity gives the same equality at a finite admissible positive endpoint. Deciding weak disorder there takes a further argument.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

For simple symmetric walk and all exponential moments, Comets and Yoshida distinguish the threshold for weak disorder from the threshold for a positive free energy gap. Theorem 3.2(b) gives monotonicity of that gap and an ordering of the thresholds.

**Critical parameters** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §2.2, Proposition 2.4, (2.4)–(2.5), and Remark 2.5, p. 11 · arXiv 1708.03713v4 · §2.2, Proposition 2.4, (2.4)–(2.5), and Remark 2.5, p. 9 · The comparison is on p. 11 in print and p. 9 of the preprint.

Bates defines a threshold for the free energy gap within a two-sided moment domain. The library statement uses the threshold for the loss of weak disorder. Its endpoint conclusion requires an additional argument and does not assert equality of the thresholds.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

## Proof idea

Below the critical point weak disorder gives zero normalized free energy. Continuity extends this equality to a finite admissible critical point by taking the limit from below. If the critical point is zero, use the value at zero directly.

## Lean implementation

The proofs combine the library’s phase, second-moment and free-energy results. The source notes record the earlier companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.json)
