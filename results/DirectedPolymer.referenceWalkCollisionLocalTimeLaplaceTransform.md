# Definition 10.5 · Laplace transform of the collision count

[Numbered index](../numbers.html#n10.5) · [DP, Definition 10.5]

Reader’s guide · Collision and entropy criteria · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform
```

[Dependency map](../maps/DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform.html) · [Text](../maps/DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform.md) · [Data](../maps/DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform.json)

## Mathematical statement

**Assumptions**

Fix any step law, a duration n and a real parameter b.

Write L_n for the number of meetings of these two independent walks at times 1 through n. For any real b, H_n(b) is the expectation of exp(−b L_n).

## Setting and notation

- The two reference walks start together at the origin and have independent increments with the same step law.

## Scope

- The time-zero meeting probability is defined separately. Accumulated collision counts in the library start at positive times.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.RecurrentCollisions.A2
import DirectedPolymer.Frozen.RecurrentCollisions.A3
import DirectedPolymer.Frozen.RecurrentCollisions.A4
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def referenceWalkCollisionLocalTimeLaplaceTransform {d : ℕ+}
    (p : PMF (LatticeSite d)) (n : ℕ) (b : ℝ) : ℝ :=
  ∑' z : PathIncrements d n × PathIncrements d n,
    (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
      Real.exp (-b * (pathCollisionLocalTime n z.1 z.2 : ℝ))
```

## Related results

- [Definition 10.4 · Total variation under the one-site tilt](../results/DirectedPolymer.disorderTiltTotalVariationDistance.md) · Collision and entropy criteria
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria

## Cite this result

[DP, Definition 10.5] · `\cite[Definition~10.5]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 10.5 in the bibliography](../bibliography.html?q=10.5)

- [Stefan Junk, Hubert Lacoin · Theorem 2.9, p. 94, condition (9), p. 93, and §6, p. 109 (JL26a)](../bibliography.html#JL26a-si)

Junk and Lacoin prove the qualitative implication for the critical inverse temperatures under their positive exponential moment assumption. The proof here uses the event that a weight exceeds one and a quantitative fractional moment estimate. The fixed-parameter conclusion and the two threshold statements have different hypotheses.

**Convention** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Theorem 2.9, p. 94, condition (9), p. 93, and §6, p. 109

Theorem 2.9 uses (9). The quantitative estimate with a bounded statistic requires a separate argument.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Junk and Lacoin**. Recurrent collisions and the critical point. Junk and Lacoin, (9), p. 93, Theorem 2.9, p. 94, and §6, starting on p. 109. Comparison from the recorded source review. Theorem 2.9 assumes (9) and treats the implication between zero critical values. The fixed-temperature result and quantitative fractional moment bound use an additional argument with a bounded statistic.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Lean implementation

The local calculation combines collision estimates, exponential bounds for bounded variables and the library’s phase criteria.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/phases-more.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform.json)
