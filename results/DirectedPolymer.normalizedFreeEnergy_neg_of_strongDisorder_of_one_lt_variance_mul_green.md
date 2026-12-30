# Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1

[Numbered index](../numbers.html#n19.29) · [DP, Theorem 19.29]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C2
#check DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green
```

[Dependency map](../maps/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.html) · [Text](../maps/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md) · [Data](../maps/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.json)

## Mathematical statement

**Assumptions**

Use integrable disorder, admissibility at the temperature in question and a finite moment of some positive order of the step length.

Assume integrable disorder and a finite moment of some positive order for the step length. At any admissible real β, strong disorder and σ(β)² G > 1 imply strictly negative normalized free energy.

### Compare statements and assumptions

- [Theorem 7.3 · Negative normalized free energy implies strong disorder](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md)
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md)



## Comparison with the literature

**Manuscript comparison · Different hypotheses or conclusions**

The paper uses bounded steps to pass from the tail estimate to negative free energy. The library needs a finite moment of some positive order for the step length and retains the strict collision condition for general walks.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n19.29)

## Setting and notation

- β₂ is the threshold for bounded second moments. β_c is the threshold for weak disorder. Their definitions concern nonnegative inverse temperatures. G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The strict product inequality concerns this particular inverse temperature. The result allows either sign of the parameter.
- See Appendix A of Full-path overlap for directed polymers in strong disorder, pp. 28–34 of the 29 December 2026 submission copy.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.StrongDisorderGap.C2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (_hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure)
  (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  normalizedFreeEnergy p ν β hExp hAbs < 0
)
```

## Related results

- [Theorem 19.28 · Short-block tails in strong disorder](../results/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md) · Changes of measure and negative free energy
- [Theorem 19.15 · Short-block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.md) · Changes of measure and negative free energy
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.29] · `\cite[Theorem~19.29]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.29 in the bibliography](../bibliography.html?q=19.29)

- [Stefan Junk, Hubert Lacoin · Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3 (JL26a)](../bibliography.html#JL26a-sk)
- [Path Overlap submission · Proof of Proposition 1.1, argument following (A.7), p. 30 (MS)](../bibliography.html#ms-ref-19-29)

Junk and Lacoin assume exponential moments at all real parameters in (2) and use nonnegative inverse temperatures. Theorem 2.1 and Remark 2.2 separate threshold equality from weak disorder at criticality under a strict gap. Here the implication concerns a fixed admissible parameter of either sign.

Li, Sun, Wei and Zhang, submission copy, Proof of Proposition 1.1, argument following (A.7), p. 30.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3

Read (2), p. 89 with Theorem 2.1. The exception to the standing exponential moment hypothesis concerns Theorem 2.9.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang · Junk and Lacoin**. Endpoint maxima and the strong-disorder threshold. Li, Sun, Wei and Zhang, submission copy, Appendix A, pp. 28–34, especially (A.3)–(A.7) · Junk and Lacoin, Orbita Mathematicae 3 (2026), Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3, starting on p. 106. Comparison from the recorded source review. For the short-time tail bound compare Proposition 4.2 of the general-walk paper by Junk and Lacoin. The manuscript credits the iteration to their earlier work, author version 2402.02562v3, proof of Proposition 6.1, (29), pp. 12–13. Lemma A.1 allows infinite weight variance. The general-walk critical statement in the library requires a strict gap.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Strong disorder and the strict collision inequality give the short-block tail bound. The positive moment of the step length permits the spatial estimate in the fractional moment argument. Apply the resulting negative free energy criterion.

## Lean implementation

The library adapts Path Overlap proofs for the martingale, truncation, restart and maximum estimates. Retain the companion and upstream credits.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.json)
