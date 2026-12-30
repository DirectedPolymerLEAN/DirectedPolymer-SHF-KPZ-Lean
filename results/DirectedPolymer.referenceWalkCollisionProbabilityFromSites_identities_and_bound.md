# Theorem 13.8 · Meeting probability via the transition law of the difference walk

[Numbered index](../numbers.html#n13.8) · [DP, Theorem 13.8]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound
```

[Dependency map](../maps/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.html) · [Text](../maps/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md) · [Data](../maps/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.json)

## Mathematical statement

**Assumptions**

Use two independent copies of the same walk with the starting sites specified in the formula.

The meeting probability q_k(x,y) is the probability that the difference walk reaches y − x in k steps. It is at most q_k(0,0), with equality if x = y. For symmetric steps it is the 2k-step probability of going from x to y. For equal starts the Green function is G and, for equal durations, the count agrees with the earlier collision local time.

## Comparison with the literature

**Related argument**

The two-walk calculation compares positions through their difference and averages over the common disorder at simultaneous visits.

[Compare by topic](../comparisons.html#n13.8)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.
- The meeting probability at step k from x and y is written q_k(x,y). The second moment at duration k for a single start is b_k.
- L counts meetings of the two walks after time zero up to the shorter terminal time.

## Scope

- The time-zero meeting probability is defined separately. Accumulated collision counts in the library start at positive times.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A1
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
theorem referenceWalkCollisionProbabilityFromSites_identities_and_bound : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (x y : LatticeSite d) (k : ℕ),
  let q := referenceWalkCollisionProbabilityFromSites p
  q x y k = referenceWalkTransitionProbability (differenceStepDistribution p)
    0 k (Nat.zero_le k) 0 (y - x) ∧
  ((∀ z, p (-z) = p z) →
    q x y k = referenceWalkTransitionProbability p 0 (2 * k) (Nat.zero_le _) x y) ∧
  q x y k ≤ referenceWalkCollisionProbability p k ∧
  q x x k = referenceWalkCollisionProbability p k ∧
  referenceWalkCollisionGreenFunctionFromSites p x x = referenceWalkCollisionGreenFunction p ∧
  (∀ a b : PathIncrements d k, pathCollisionLocalTimeFromSites x x a b =
    pathCollisionLocalTime k a b)
)
```

## Related results

- [Definition 13.7 · Expectation under two independent polymer laws](../results/DirectedPolymer.polymerPairExpectation.md) · Spatial covariance and meetings of two paths
- [Theorem 13.9 · Averaging a weighted expectation over a pair of polymer paths](../results/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.8] · `\cite[Theorem~13.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.8 in the bibliography](../bibliography.html?q=13.8)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, Remark 1.2, p. 316, and §2.1, Proposition 2.1, (17), p. 317 (CL17)](../bibliography.html#CL17-se)

Comets and Liu give the two-walk calculation for simple walk. Here the walks can start at different sites at the same time and end after different durations. Count meetings only on their common positive times.

**Spatial comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, Remark 1.2, p. 316, and §2.1, Proposition 2.1, (17), p. 317 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · For covariance compare (17) in both versions. Equations (18)–(19) concern the mean squared error.

Their spatial formula concerns the limiting covariance for simple symmetric walk under the assumptions of Proposition 2.1. At distinct starting sites the two independent initial weights have mean one. At the same site the common weight changes the second moment. Unequal durations and uniform error estimates require further steps.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Liu**. Two walks and spatial covariance. Comets and Liu, journal, (4)–(5) and Proposition 2.1. Comparison from the recorded source review. Check the initial weight. Here meetings are counted strictly after the start. Unequal durations, spatial averaging and the tilted estimates require additional calculations.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Express a meeting as a prescribed displacement of the difference walk. Twice the product of two endpoint probabilities is at most the sum of their squares. Sum over sites and use translation invariance to identify both sums of squares with the meeting probability for equal starts. For symmetric steps reflection preserves the step law, giving the transition over twice the duration.

## Lean implementation

The library extends its fixed-path averages, difference walk identities and renewal formulas.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.json)
