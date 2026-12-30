# Definition 13.7 · Expectation under two independent polymer laws

[Numbered index](../numbers.html#n13.7) · [DP, Definition 13.7]

Reader’s guide · Spatial covariance and meetings of two paths · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.polymerPairExpectation
```

[Dependency map](../maps/DirectedPolymer.polymerPairExpectation.html) · [Text](../maps/DirectedPolymer.polymerPairExpectation.md) · [Data](../maps/DirectedPolymer.polymerPairExpectation.json)

## Mathematical statement

**Assumptions**

Use positive site weights and the two finite partition functions in the definition.

For positive site weights with both partition functions finite, average a nonnegative function of the two paths under the product of their polymer laws. The paths start at the same time and may have different starting sites and terminal times. The expectation can be infinite.

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.

## Scope

- For the pair expectation, the paths are independent once the weights have been fixed.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.MixedSecondMomentsAndOverlap.D4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.MixedSecondMomentsAndOverlap.D4
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A2
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A1
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A4
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A7
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B2
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A5
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A6
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B3
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B4
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B5
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B6
import DirectedPolymer.Frozen.RecurrentCollisions.A2
import DirectedPolymer.Frozen.RecurrentCollisions.A3
import DirectedPolymer.Frozen.RecurrentCollisions.A4
import DirectedPolymer.Frozen.StrongDisorderGap.A1
import DirectedPolymer.Frozen.StrongDisorderGap.A2
import DirectedPolymer.Frozen.StrongDisorderGap.A3
import DirectedPolymer.AlmostSureInvariance
import DirectedPolymer.Frozen.StrongDisorderGap.A4
import DirectedPolymer.Frozen.StrongDisorderGap.B4
import DirectedPolymer.Frozen.StrongDisorderGap.B5
import DirectedPolymer.Frozen.StrongDisorderGap.B6
import DirectedPolymer.Frozen.StrongDisorderGap.B7
import DirectedPolymer.Frozen.StrongDisorderGap.C1
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.C1
import DirectedPolymer.Frozen.StrongDisorderGap.C2
import DirectedPolymer.Frozen.StrongDisorderGap.C3
import DirectedPolymer.Frozen.StrongDisorderGap.C4
import DirectedPolymer.Frozen.StrongDisorderGap.C5
import DirectedPolymer.Frozen.StrongDisorderGap.C6
import DirectedPolymer.Frozen.StrongDisorderGap.C7
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def polymerPairExpectation {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n l : ℕ) (hmn : m ≤ n) (hml : m ≤ l) (x y : LatticeSite d)
    (hx : pointToPlanePartitionFunction p w m n hmn x ≠ ∞)
    (hy : pointToPlanePartitionFunction p w m l hml y ≠ ∞)
    (f : PathIncrements d (n - m) → PathIncrements d (l - m) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, ∑' b, polymerMeasure p w m n hmn x hx a *
    polymerMeasure p w m l hml y hy b * f a b
```

## Related results

- [Definition 13.6 · Meeting count for paths of different lengths](../results/DirectedPolymer.pathCollisionLocalTimeFromSites.md) · Spatial covariance and meetings of two paths
- [Theorem 13.8 · Meeting probability via the transition law of the difference walk](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Definition 13.7] · `\cite[Definition~13.7]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 13.7 in the bibliography](../bibliography.html?q=13.7)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, Remark 1.2, p. 316, and §2.1, Proposition 2.1, (17), p. 317 (CL17)](../bibliography.html#CL17-se)

Comets and Liu give the two-walk calculation for simple walk. Here the walks can start at different sites at the same time and end after different durations. Count meetings only on their common positive times.

**Spatial comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, Remark 1.2, p. 316, and §2.1, Proposition 2.1, (17), p. 317 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · For covariance compare (17) in both versions. Equations (18)–(19) concern the mean squared error.

Their spatial formula concerns the limiting covariance for simple symmetric walk under the assumptions of Proposition 2.1. At distinct starting sites the two independent initial weights have mean one. At the same site the common weight changes the second moment. Unequal durations and uniform error estimates require further steps.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Comets and Liu**. Two walks and spatial covariance. Comets and Liu, journal, (4)–(5) and Proposition 2.1. Comparison from the recorded source review. Check the initial weight. Here meetings are counted strictly after the start. Unequal durations, spatial averaging and the tilted estimates require additional calculations.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Lean implementation

The library extends its fixed-path averages, difference walk identities and renewal formulas.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerPairExpectation.json)
