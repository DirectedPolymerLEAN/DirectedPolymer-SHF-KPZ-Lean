# Definition 13.4 · Meeting probability at a fixed time from two starting sites

[Numbered index](../numbers.html#n13.4) · [DP, Definition 13.4]

Reader’s guide · Spatial covariance and meetings of two paths · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.referenceWalkCollisionProbabilityFromSites
```

[Dependency map](../maps/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.html) · [Text](../maps/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md) · [Data](../maps/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.json)

## Mathematical statement

**Assumptions**

Use two independent copies of the same walk with the starting sites specified in the formula.

At any k ≥ 0, q_k(x,y) is the sum over sites z of the product of the two k-step probabilities of reaching z from x and y. At k = 0 it equals one if x = y and zero otherwise.

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.
- The meeting probability at step k from x and y is written q_k(x,y). The second moment at duration k for a single start is b_k.

## Scope

- The time-zero meeting probability is defined separately. Accumulated collision counts in the library start at positive times.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.MixedSecondMomentsAndOverlap.D1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A2
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A1
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A4
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A7
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B2
import DirectedPolymer.Frozen.TransitionAveragedMoments.M1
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
noncomputable def referenceWalkCollisionProbabilityFromSites {d : ℕ+}
    (p : PMF (LatticeSite d)) (x y : LatticeSite d) (k : ℕ) : ℝ≥0∞ :=
  ∑' z : LatticeSite d,
    referenceWalkTransitionProbability p 0 k (Nat.zero_le k) x z *
    referenceWalkTransitionProbability p 0 k (Nat.zero_le k) y z
```

## Related results

- [Definition 13.5 · Collision Green function for two starting sites](../results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Definition 13.4] · `\cite[Definition~13.4]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 13.4 in the bibliography](../bibliography.html?q=13.4)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, Remark 1.2, p. 316, and §2.1, Proposition 2.1, (17), p. 317 (CL17)](../bibliography.html#CL17-se)
- [Path Overlap submission · Equation (A.2) and the identity after it, p. 28 (MS)](../bibliography.html#ms-ref-13-4)

Comets and Liu give the two-walk calculation for simple walk. Here the walks can start at different sites at the same time and end after different durations. Count meetings only on their common positive times.

Li, Sun, Wei and Zhang, submission copy, Equation (A.2) and the identity after it, p. 28. For the simple symmetric walk, the meeting probability equals a transition probability at twice the elapsed time. The library uses the two-walk formula for general increments. Only positive times contribute to the Green kernel.

**Spatial comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, Remark 1.2, p. 316, and §2.1, Proposition 2.1, (17), p. 317 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · For covariance compare (17) in both versions. Equations (18)–(19) concern the mean squared error.

Their spatial formula concerns the limiting covariance for simple symmetric walk under the assumptions of Proposition 2.1. At distinct starting sites the two independent initial weights have mean one. At the same site the common weight changes the second moment. Unequal durations and uniform error estimates require further steps.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Comets and Liu**. Two walks and spatial covariance. Comets and Liu, journal, (4)–(5) and Proposition 2.1. Comparison from the recorded source review. Check the initial weight. Here meetings are counted strictly after the start. Unequal durations, spatial averaging and the tilted estimates require additional calculations.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Lean implementation

The library extends its fixed-path averages, difference walk identities and renewal formulas.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkCollisionProbabilityFromSites.json)
