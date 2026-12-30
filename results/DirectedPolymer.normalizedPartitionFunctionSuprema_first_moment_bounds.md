# Theorem 19.18 · Almost everywhere measurability and mean bounds for suprema of normalized partition functions

[Numbered index](../numbers.html#n19.18) · [DP, Theorem 19.18]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A1
#check DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds
```

[Dependency map](../maps/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.html) · [Text](../maps/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.md) · [Data](../maps/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

Both suprema are almost everywhere measurable. At horizon L the expected point-to-point supremum is at least one and at most the expected point-to-plane supremum, which is at most L + 1.

## Comparison with the literature

**Manuscript comparison · Related argument**

Both suprema include the value one at duration zero. The sum of the expected normalized masses over all durations gives the elementary upper bound used in the library.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n19.18)

## Setting and notation

- The point-to-plane supremum ranges over durations up to the cutoff. For the point-to-point supremum, also vary the endpoint. Both use normalized partition functions. Both include duration zero.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- For restarting the strict threshold is important. The starting time and starting site are deterministic.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.StrongDisorderGap.A1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPartitionFunctionSuprema_first_moment_bounds : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m L : ℕ) (x : LatticeSite d),
  let M := fun η => normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x
  let Mpt := fun η => normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x
  AEMeasurable M P ∧ AEMeasurable Mpt P ∧
  1 ≤ (∫⁻ η, Mpt η ∂P) ∧ (∫⁻ η, Mpt η ∂P) ≤ (∫⁻ η, M η ∂P) ∧
  (∫⁻ η, M η ∂P) ≤ (L : ℝ≥0∞) + 1
)
```

## Related results

- [Theorem 19.24 · Uniform comparison of expected point-to-plane and point-to-point suprema](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md) · Changes of measure and negative free energy
- [Theorem 19.25 · Comparison of expected partition function suprema for a fixed walk](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.md) · Changes of measure and negative free energy
- [Theorem 19.26 · Infinite expectation of the supremum of normalized point-to-point partition functions](../results/DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md) · Changes of measure and negative free energy
- [Definition 19.17 · Supremum of the normalized point-to-point partition function over times and endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md) · Changes of measure and negative free energy
- [Theorem 19.19 · Restarting when a normalized point-to-point partition function exceeds a threshold](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.18] · `\cite[Theorem~19.18]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.18 in the bibliography](../bibliography.html?q=19.18)

- [Stefan Junk, Hubert Lacoin · Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3 (JL26a)](../bibliography.html#JL26a-sk)
- [Path Overlap submission · Equations (1.5) and (A.3), pp. 2 and 29 (MS)](../bibliography.html#ms-ref-19-18)

Compare the restart and short-block arguments of Junk and Lacoin and Appendix A of the accompanying manuscript. A maximum over endpoints and a maximum of the sum over endpoints are different random variables. Uniformity over walks requires the stated common bounds.

Li, Sun, Wei and Zhang, submission copy, Equations (1.5) and (A.3), pp. 2 and 29.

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

Take countable suprema of measurable versions. The empty path supplies the lower bound. At any duration each fixed-endpoint mass is at most the free-endpoint mass. Bound the maximum of the latter over durations by their sum and use mean one at each duration.

## Lean implementation

The library adapts Path Overlap proofs for the martingale, truncation, restart and maximum estimates. Retain the companion and upstream credits.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.json)
