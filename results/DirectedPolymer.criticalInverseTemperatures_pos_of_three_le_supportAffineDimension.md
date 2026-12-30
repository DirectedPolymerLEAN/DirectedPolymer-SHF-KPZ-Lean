# Theorem 5.46 · Positive thresholds in affine dimension at least three

[Numbered index](../numbers.html#n5.46) · [DP, Theorem 5.46]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension
```

[Dependency map](../maps/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.html) · [Text](../maps/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md) · [Data](../maps/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.json)

## Mathematical statement

**Assumptions**

The variance σ(β)² may be infinite. The second-moment and weak-disorder thresholds β₂ and β_(c) refer to nonnegative inverse temperatures. G counts meetings after time zero.

Let d′ be the affine dimension of the support of the step law. If d′ ≥ 3 and E[exp(aω)] is finite for some a > 0, then β₂ and β_(c) are both positive. No moment assumption on the increments or nonconstancy of the disorder is required.

## Comparison with the literature

**Deduction**

Bounded second moments imply weak disorder. Positivity of the thresholds also involves the exponential moment domain and the meeting probabilities.

[Compare by topic](../comparisons.html#n5.46)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.
- For two independent copies of the reference walk, rⱼ is the probability of a meeting at time j. G sums rⱼ over j ≥ 1 and excludes time zero. The variance of Y is σ(β)².

## Scope

- The affine dimension is that of the step support. The theorem gives positivity of both thresholds.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FreeEnergyAndL2.B7

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergyAndL2
```

## Keep both positive thresholds for a general walk

The dimension assumption concerns the affine span of the step support. The theorem returns positivity of the second-moment threshold first and of the phase threshold second.

```lean
import DirectedPolymer.FreeEnergyAndL2

open MeasureTheory DirectedPolymer

example {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hd : 3 ≤ stepDistributionSupportAffineDimension p)
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun r : ℝ => Real.exp (a * r)) ν) :
    0 < l2CriticalInverseTemperature p ν ∧ 0 < criticalInverseTemperature p ν := by
  exact criticalInverseTemperatures_pos_of_three_le_supportAffineDimension p ν hd a ha he
```

## Prove positivity of the phase threshold for simple symmetric walk

Translate the dimension assumption using the affine dimension of the support. Retain only the conclusion for the phase threshold.

```lean
import DirectedPolymer.FreeEnergyAndL2
import DirectedPolymer.ReferenceWalk.Estimates

open MeasureTheory DirectedPolymer

example (d : ℕ+) (hd : 3 ≤ (d : ℕ)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun r : ℝ => Real.exp (a * r)) ν) :
    0 < criticalInverseTemperature (simpleSymmetricStepDistribution d) ν := by
  have h := stepDistributionSupportAffineDimension_simpleSymmetric d
  exact (criticalInverseTemperatures_pos_of_three_le_supportAffineDimension
    (simpleSymmetricStepDistribution d) ν (h.symm ▸ hd) a ha he).2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem criticalInverseTemperatures_pos_of_three_le_supportAffineDimension : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hd : 3 ≤ stepDistributionSupportAffineDimension p)
  (a : ℝ) (ha : 0 < a) (hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν),
  0 < l2CriticalInverseTemperature p ν ∧ 0 < criticalInverseTemperature p ν
)
```

## Related results

- [Theorem 2.2 · Finite collision sum for simple symmetric walks in dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md) · Random walks and collisions
- [Theorem 5.3 · Collision bound at the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md) · Free energy and critical points
- [Definition 3.4 · Critical inverse temperature for weak disorder](../results/DirectedPolymer.criticalInverseTemperature.md) · Martingales and disorder phases
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence
- [Definition 5.34 · Critical inverse temperature for bounded second moments](../results/DirectedPolymer.l2CriticalInverseTemperature.md) · Free energy and critical points
- [Theorem 5.45 · Positivity criterion for the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.46] · `\cite[Theorem~5.46]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.46 in the bibliography](../bibliography.html?q=5.46)

- [Francis Comets, Nobuo Yoshida · Theorem 1.1 (CY06)](../bibliography.html#thm-1-1)
- [Francis Comets, Nobuo Yoshida · Theorem 3.2 (CY06)](../bibliography.html#thm-3-2)
- [Stefan Junk, Hubert Lacoin · (2)–(5), pp. 89–91, and (9) with Theorem 2.9, pp. 93–94 (JL26a)](../bibliography.html#JL26a-se)

Affine dimension at least three suffices for the finiteness of the positive-time meeting sum. The walk need not have a finite second moment. Constant disorder is allowed.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(5), pp. 89–91, and (9) with Theorem 2.9, pp. 93–94

Junk and Lacoin use all exponential moments and normalize the variance in (2)–(3). Their definition (4) uses a non-strict inequality. The weaker assumption (9) concerns Theorem 2.9. Affine dimension at least three suffices for the finiteness of the positive-time meeting sum. The walk need not have a finite second moment. Constant disorder is allowed.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

Theorem A, (1.4), p. 1748, and Theorem 3.2(a), (3.9)–(3.11), pp. 1753–1754

Comets and Yoshida treat simple symmetric walk. Their weak-disorder threshold and the sufficient second-moment criterion play different roles. The behavior at the boundary of a finite exponential moment domain requires a separate argument.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Proof idea

In affine dimension at least three the collision sum is finite. For sufficiently small positive inverse temperature the variance of the normalized site weight times this sum is at most one half. This gives a positive lower bound for the second-moment threshold. The weak-disorder threshold is at least as large. The argument also covers constant disorder.

## Lean implementation

The proofs combine the library’s phase, second-moment and free-energy results. The source notes record the earlier companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.json)
