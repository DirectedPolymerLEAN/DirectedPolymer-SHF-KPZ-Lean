# Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold

[Numbered index](../numbers.html#n19.2) · [DP, Theorem 19.2]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C4
#check DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt
```

[Dependency map](../maps/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.html) · [Text](../maps/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · [Data](../maps/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.json)

## Mathematical statement

**Assumptions**

Use integrable disorder, admissibility at the temperature in question and a finite moment of some positive order of the step length.

Assume integrable disorder and a finite moment of some positive order for the step length. At any admissible β ≥ 0, the normalized free energy is strictly negative exactly when β exceeds the critical inverse temperature for weak disorder.

## Comparison with the literature

**Manuscript comparison · Different hypotheses or conclusions**

For general increments the library identifies negative normalized free energy with being strictly above the weak-disorder threshold. The phase at that threshold is a separate question. The step length must have a finite moment of some positive order.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n19.2)

## Setting and notation

- β₂ is the threshold for bounded second moments. β_c is the threshold for weak disorder. Their definitions concern nonnegative inverse temperatures. G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- The inverse temperature is restricted to the nonnegative branch in the definition of the critical parameters.

## Scope

- The comparison with the critical inverse temperature is part of the conclusion. No gap between the two critical inverse temperatures is required.
- See Appendix A of Full-path overlap for directed polymers in strong disorder, pp. 28–34 of the 29 December 2026 submission copy.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.StrongDisorderGap.C4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hβ : 0 ≤ β) (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (_hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure),
  normalizedFreeEnergy p ν β hExp hAbs < 0 ↔ criticalInverseTemperature p ν < ENNReal.ofReal β
)
```

## Related results

- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy
- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · Changes of measure and negative free energy
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Definition 3.4 · Critical inverse temperature for weak disorder](../results/DirectedPolymer.criticalInverseTemperature.md) · Martingales and disorder phases
- [Definition 5.1 · Normalized limiting free energy](../results/DirectedPolymer.normalizedFreeEnergy.md) · Free energy and critical points
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.2] · `\cite[Theorem~19.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.2 in the bibliography](../bibliography.html?q=19.2)

- [Stefan Junk, Hubert Lacoin · Theorem 2.1 and Remark 2.2 (JL26a)](../bibliography.html#JL26a-r1)
- [Path Overlap submission · Proposition 1.1, p. 3, and Remark A.2, p. 30 (MS)](../bibliography.html#ms-ref-19-2)

Junk and Lacoin assume exponential moments at all real parameters in (2) and use nonnegative inverse temperatures. Theorem 2.1 and Remark 2.2 separate threshold equality from weak disorder at criticality under a strict gap. Here integrable disorder and a positive step moment suffice at each admissible nonnegative parameter, including an admissible endpoint of the moment domain.

Li, Sun, Wei and Zhang, submission copy, Proposition 1.1, p. 3, and Remark A.2, p. 30.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3

Junk and Lacoin assume that the step length has a finite moment of some positive order and that the nonconstant disorder has finite exponential moments at all real parameters. Theorem 2.1 identifies the weak-disorder threshold with the threshold for negative normalized free energy. At a finite critical inverse temperature strictly above the second-moment threshold, weak disorder holds. Remark 2.2 leaves the phase at equal positive thresholds undecided.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang · Junk and Lacoin**. Endpoint maxima and the strong-disorder threshold. Li, Sun, Wei and Zhang, submission copy, Appendix A, pp. 28–34, especially (A.3)–(A.7) · Junk and Lacoin, Orbita Mathematicae 3 (2026), Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3, starting on p. 106. Comparison from the recorded source review. For the short-time tail bound compare Proposition 4.2 of the general-walk paper by Junk and Lacoin. The manuscript credits the iteration to their earlier work, author version 2402.02562v3, proof of Proposition 6.1, (29), pp. 12–13. Lemma A.1 allows infinite weight variance. The general-walk critical statement in the library requires a strict gap.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

At or below the critical point the normalized free energy vanishes. Above it there is strong disorder, and the parameter is also strictly above the second-moment threshold. The equivalence in that range gives strict negativity.

## Lean implementation

The library adapts Path Overlap proofs for the martingale, truncation, restart and maximum estimates. Retain the companion and upstream credits.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.json)
