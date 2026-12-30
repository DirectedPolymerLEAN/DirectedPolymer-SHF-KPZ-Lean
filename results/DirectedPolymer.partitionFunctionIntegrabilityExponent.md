# Definition 11.17 · Integrability exponent of the normalized partition function

[Numbered index](../numbers.html#n11.17) · [DP, Definition 11.17]

Reader’s guide · Convex order and disorder phases · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
#check DirectedPolymer.partitionFunctionIntegrabilityExponent
```

[Dependency map](../maps/DirectedPolymer.partitionFunctionIntegrabilityExponent.html) · [Text](../maps/DirectedPolymer.partitionFunctionIntegrabilityExponent.md) · [Data](../maps/DirectedPolymer.partitionFunctionIntegrabilityExponent.json)

## Mathematical statement

**Assumptions**

Use a fixed increment law and a fixed disorder law at an admissible inverse temperature.

The integrability exponent is the supremum of the orders r ≥ 1 for which the moments of order r of W_n are bounded uniformly in n.

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The supremum over orders defining the exponent uses uniform bounds over all finite durations. Its endpoint need not satisfy such a bound.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
import DirectedPolymer.Frozen.PolymerComparisons.A1
import DirectedPolymer.Frozen.PolymerComparisons.A2
import DirectedPolymer.Frozen.PolymerComparisons.A4
import DirectedPolymer.Frozen.PolymerComparisons.A5
import DirectedPolymer.Frozen.PolymerComparisons.A6
import DirectedPolymer.Frozen.StoppedMoments.B3
import DirectedPolymer.Frozen.FirstCrossings.A1
import DirectedPolymer.Frozen.FirstCrossings.A2
import DirectedPolymer.Frozen.FirstCrossings.A3
import DirectedPolymer.Frozen.NegativeMoments.B3
import DirectedPolymer.Frozen.NegativeMoments.B4
import DirectedPolymer.Frozen.PolymerComparisons.B1
import DirectedPolymer.Frozen.PolymerComparisons.B2
import DirectedPolymer.Frozen.PolymerComparisons.B5
import DirectedPolymer.Frozen.PolymerComparisons.B4
import DirectedPolymer.Frozen.PolymerComparisons.B6
import DirectedPolymer.Frozen.PolymerComparisons.C6
import DirectedPolymer.Frozen.PolymerComparisons.B3
import DirectedPolymer.Frozen.PolymerComparisons.C7
import DirectedPolymer.Frozen.NegativeMoments.A3
import DirectedPolymer.Frozen.StoppedMoments.C3
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.A4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def partitionFunctionIntegrabilityExponent {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) : ℝ≥0∞ :=
  sSup {b : ℝ≥0∞ | ∃ r : ℝ, 1 ≤ r ∧ b = ENNReal.ofReal r ∧
    (⨆ N : ℕ, ∫⁻ w, (ENNReal.ofReal w) ^ r ∂normalizedPointToPlanePartitionFunctionLaw p ν β hExp N) < ∞}
```

## Related results

- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · Convex order and disorder phases
- [Theorem 11.18 · Comparison of integrability exponents by convex order](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · Convex order and disorder phases
- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · Convex order and disorder phases
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · Convex order and disorder phases

## Cite this result

[DP, Definition 11.17] · `\cite[Definition~11.17]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 11.17 in the bibliography](../bibliography.html?q=11.17)

- [Stefan Junk · Equation (4) (Jun25)](../bibliography.html#Jun25-r1)
- [Stefan Junk, Hubert Lacoin · Equation (2.6) and the following paragraph (JL25)](../bibliography.html#JL25-r1)

Junk uses a supremum over orders with a uniform moment bound. Junk and Lacoin use the infimum of orders with unbounded moments. Finiteness at any order implies finiteness at smaller positive orders, so the two thresholds agree without deciding the endpoint.

**Definition of the integrability exponent** · Stefan Junk · [Fluctuations of partition functions of directed polymers in weak disorder beyond the L²-phase](https://doi.org/10.1214/24-AOP1716) · [The Annals of Probability 53(2) (2025), 557–596](https://doi.org/10.1214/24-AOP1716) · Published text · [arXiv 2202.02907v3](https://arxiv.org/pdf/2202.02907v3)

Published version · (4), p. 559 · arXiv 2202.02907v3 · (4), p. 2 · Equation (4) has the same definition in both editions. The subsequent discussion of positive moments is separate.

Junk takes the supremum of the orders at least one with moments bounded uniformly over durations. This is the definition used here. It does not decide boundedness at the endpoint.

**Integrability exponent** · Stefan Junk, Hubert Lacoin · [The Tail Distribution of the Partition Function for Directed Polymers in the Weak Disorder Phase](https://doi.org/10.1007/s00220-025-05246-0) · [Communications in Mathematical Physics 406(3) (2025), article 48](https://doi.org/10.1007/s00220-025-05246-0) · Published text · [arXiv 2405.04335v3](https://arxiv.org/pdf/2405.04335v3)

Published version · Moment hypothesis (2.3), p. 3. Definition (2.6) and the following paragraph, p. 4 · arXiv 2405.04335v3 · (2.3) and (2.6) with the following paragraph, p. 3 · The relevant equation numbers agree. Page references differ.

Junk and Lacoin credit Junk for the exponent. They take the infimum of orders with unbounded moments. The library takes the supremum of uniformly bounded orders from one onward. Unit mean and monotonicity of moment norms identify the thresholds, including infinity, without deciding boundedness at the threshold.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Lean implementation

The implementation combines Mathlib convexity with local partition function and conditional expectation arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.partitionFunctionIntegrabilityExponent.json)
