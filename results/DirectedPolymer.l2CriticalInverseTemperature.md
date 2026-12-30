# Definition 5.34 · Critical inverse temperature for bounded second moments

[Numbered index](../numbers.html#n5.34) · [DP, Definition 5.34]

Reader’s guide · Free energy and critical points · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.l2CriticalInverseTemperature
```

[Dependency map](../maps/DirectedPolymer.l2CriticalInverseTemperature.html) · [Text](../maps/DirectedPolymer.l2CriticalInverseTemperature.md) · [Data](../maps/DirectedPolymer.l2CriticalInverseTemperature.json)

## Mathematical statement

**Assumptions**

Take nonnegative β with finite exponential moment. The supremum lies in the extended nonnegative reals.

The second-moment threshold β₂ is the supremum of the admissible nonnegative parameters β satisfying σ(β)² G ≤ 1, where G is the expected positive-time meeting count. It may be infinite.

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.
- For two independent copies of the reference walk, rⱼ is the probability of a meeting at time j. G sums rⱼ over j ≥ 1 and excludes time zero. The variance of Y is σ(β)².

## Scope

- Taking the supremum over admissible β ≥ 0 with σ(β)² G < 1 gives the same β₂. For a fixed starting time and site, the second moments are bounded over all durations exactly when σ(β)² G < 1. At equality they tend to infinity.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.FreeEnergyAndL2.Definition

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergyAndL2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def l2CriticalInverseTemperature {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] : ℝ≥0∞ :=
  sSup {b : ℝ≥0∞ | ∃ (β : ℝ≥0)
    (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν),
    b = (β : ℝ≥0∞) ∧
    normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p ≤ 1}
```

## Related results

- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence
- [Theorem 5.43 · Second-moment threshold via uniform moment bounds](../results/DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.md) · Free energy and critical points
- [Theorem 5.3 · Collision bound at the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md) · Free energy and critical points
- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · Changes of measure and negative free energy

## Cite this result

[DP, Definition 5.34] · `\cite[Definition~5.34]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 5.34 in the bibliography](../bibliography.html?q=5.34)

- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)

The supremum for a uniform second-moment bound and the supremum for weak disorder are defined by different conditions. Their values may coincide.

**Convention** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Lean implementation

The proofs combine the library’s phase, second-moment and free-energy results. The source notes record the earlier companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.l2CriticalInverseTemperature.json)
