# Theorem 19.3 · Strong and very strong disorder for simple symmetric walk

[Numbered index](../numbers.html#n19.3) · [DP, Theorem 19.3]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C6
#check DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg
```

[Dependency map](../maps/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.html) · [Text](../maps/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · [Data](../maps/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.json)

## Mathematical statement

**Assumptions**

Use simple symmetric walk in positive dimension with integrable disorder and the stated admissibility.

For simple symmetric walk in any positive dimension with integrable disorder at admissible β ≥ 0, strong disorder holds exactly when the normalized free energy is negative.

## Comparison with the literature

**Manuscript comparison · Different hypotheses or conclusions**

For simple symmetric walk the library obtains the equivalence under integrability of the disorder and admissibility of the nonnegative inverse temperature. It uses recurrence in low dimensions and a separate moment estimate at the second-moment boundary in higher dimensions.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n19.3)

## Setting and notation

- β₂ is the threshold for bounded second moments. β_c is the threshold for weak disorder. Their definitions concern nonnegative inverse temperatures.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- The inverse temperature is restricted to the nonnegative branch in the definition of the critical parameters.
- Very strong disorder means strictly negative normalized free energy.

## Scope

- This equivalence holds for simple symmetric increments. The general walk statements impose additional conditions.
- See Appendix A of Full-path overlap for directed polymers in strong disorder, pp. 28–34 of the 29 December 2026 submission copy.
- For the implication from zero free energy to weak disorder, exclude strong disorder and use the zero-one law. The direct Lean application of that law needs measurable coordinates. One can also transfer both phases to the canonical product space.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.StrongDisorderGap.C6

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C6
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν) (x : LatticeSite d) (_hβ : 0 ≤ β),
  let p := simpleSymmetricStepDistribution d
  StrongDisorder p ν β hExp P ω x ↔ normalizedFreeEnergy p ν β hExp hAbs < 0
)
```

## Related results

- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · Changes of measure and negative free energy
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · Martingales and disorder phases
- [Definition 5.1 · Normalized limiting free energy](../results/DirectedPolymer.normalizedFreeEnergy.md) · Free energy and critical points
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Definition 3.4 · Critical inverse temperature for weak disorder](../results/DirectedPolymer.criticalInverseTemperature.md) · Martingales and disorder phases
- [Theorem 3.19 · Zero-one law for weak disorder](../results/DirectedPolymer.disorder_zero_one_law.md) · Martingales and disorder phases
- [Theorem 3.7 · Reduction of both disorder phases to the origin in the product environment](../results/DirectedPolymer.disorderPhases_iff_canonical.md) · Martingales and disorder phases

## Cite this result

[DP, Theorem 19.3] · `\cite[Theorem~19.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.3 in the bibliography](../bibliography.html?q=19.3)

- [Stefan Junk, Hubert Lacoin · Theorem 2.1 and Remark 2.2 (JL26a)](../bibliography.html#JL26a-r1)
- [Path Overlap submission · Proposition 1.1, p. 3, and Appendix A, pp. 28–30 (MS)](../bibliography.html#ms-ref-19-3)

Junk and Lacoin assume exponential moments at all real parameters in (2) and use nonnegative inverse temperatures. Theorem 2.1 and Remark 2.2 separate threshold equality from weak disorder at criticality under a strict gap. The simple symmetric specialization uses an additional boundary estimate.

Li, Sun, Wei and Zhang, submission copy, Proposition 1.1, p. 3, and Appendix A, pp. 28–30.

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

For the simple symmetric walk, strong disorder forces the product of the weight variance and the collision sum to exceed one. In low dimensions use recurrence and exclude zero variance. In higher dimensions use the strict comparison for this walk. Bounded steps give the moment condition for negative free energy. The converse holds for general walks.

## Lean implementation

The library adapts Path Overlap proofs for the martingale, truncation, restart and maximum estimates. Retain the companion and upstream credits. The uniform integrability argument adapts the Path Overlap companion to the manuscript by Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang. It uses Mathlib’s estimate on a restricted measure and allows an arbitrary index set, a finite measure and extended absolute moments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.json)
