# Theorem 19.24 · Uniform comparison of expected point-to-plane and point-to-point suprema

[Numbered index](../numbers.html#n19.24) · [DP, Theorem 19.24]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.B4
#check DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform
```

[Dependency map](../maps/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.html) · [Text](../maps/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md) · [Data](../maps/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.json)

## Mathematical statement

**Assumptions**

Assume a positive cutoff, a finite nonnegative lower bound g for the truncated Green function and σ(β)² g > 1 for the fixed disorder law and parameter.

Fix the disorder law, β, a positive integer cutoff and a finite number g ≥ 0 with σ(β)² g > 1. If the expected number of positive-time meetings up to that cutoff for walks started together is at least g, the expected point-to-plane supremum is at most C times the expected point-to-point supremum. One finite constant works for all dimensions, step laws meeting this condition, probability spaces carrying the independent disorder field, deterministic starts and horizons.

## Comparison with the literature

**Manuscript comparison · Related argument**

The lemma fixes the dimension and the simple symmetric walk. The library fixes a cutoff and a lower bound on the expected collision count through that cutoff. With the stated strict inequality, one constant then works across dimensions and increment laws satisfying the bound.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n19.24)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- The two suprema range over durations. Only the point-to-point supremum includes optimization over the endpoint.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.StrongDisorderGap.B4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.B4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem expected_normalizedPartitionFunctionSuprema_comparison_uniform : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (n₀ : ℕ+) (g : ℝ≥0)
  (_hMargin : 1 < normalizedDisorderWeightVariance ν β hExp * (g : ℝ≥0∞)),
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ+) (p : PMF (LatticeSite d))
      (_hGreen : (g : ℝ≥0∞) ≤ truncatedCollisionGreenFunction p n₀.val 0 0)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m L : ℕ) (x : LatticeSite d),
      (∫⁻ η, normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P) ≤
        ENNReal.ofReal C * (∫⁻ η, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P)
)
```

## Related results

- [Theorem 19.18 · Almost everywhere measurability and mean bounds for suprema of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.md) · Changes of measure and negative free energy
- [Theorem 19.25 · Comparison of expected partition function suprema for a fixed walk](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.md) · Changes of measure and negative free energy
- [Theorem 19.26 · Infinite expectation of the supremum of normalized point-to-point partition functions](../results/DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md) · Changes of measure and negative free energy
- [Theorem 19.23 · Identities for the truncated collision Green function](../results/DirectedPolymer.truncatedCollisionGreenFunction_identities.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.24] · `\cite[Theorem~19.24]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.24 in the bibliography](../bibliography.html?q=19.24)

- [Stefan Junk, Hubert Lacoin · Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3 (JL26a)](../bibliography.html#JL26a-sk)
- [Path Overlap submission · Lemma A.1, (A.4), p. 29, and its proof on pp. 30–34 (MS)](../bibliography.html#ms-ref-19-24)

Compare the restart and short-block arguments of Junk and Lacoin and Appendix A of the accompanying manuscript. A maximum over endpoints and a maximum of the sum over endpoints are different random variables. Uniformity over walks requires the stated common bounds.

Li, Sun, Wei and Zhang, submission copy, Lemma A.1, (A.4), p. 29, and its proof on pp. 30–34.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang · Junk and Lacoin**. Endpoint maxima and the strong-disorder threshold. Li, Sun, Wei and Zhang, submission copy, Appendix A, pp. 28–34, especially (A.3)–(A.7) · Junk and Lacoin, Orbita Mathematicae 3 (2026), Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3, starting on p. 106. Comparison from the recorded source review. For the short-time tail bound compare Proposition 4.2 of the general-walk paper by Junk and Lacoin. The manuscript credits the iteration to their earlier work, author version 2402.02562v3, proof of Proposition 6.1, (29), pp. 12–13. Lemma A.1 allows infinite weight variance. The general-walk critical statement in the library requires a strict gap.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

First prove the comparison for finitely supported walks. The strict inequality lets us choose a slightly smaller lower bound on the expected number of meetings and fix the comparison constant before approximating the step law. Restrict the law to growing finite sets and renormalize. The smaller lower bound holds for all sufficiently large sets. At each fixed horizon, multiply both suprema by the retained step probability raised to that horizon. The scaled suprema increase to their original values, so monotone convergence gives the comparison.

## Lean implementation

The library adapts Path Overlap proofs for the martingale, truncation, restart and maximum estimates. Retain the companion and upstream credits.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.json)
