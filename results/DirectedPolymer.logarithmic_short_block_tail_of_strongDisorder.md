# Theorem 19.28 · Short-block tails in strong disorder

[Numbered index](../numbers.html#n19.28) · [DP, Theorem 19.28]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C1
#check DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder
```

[Dependency map](../maps/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.html) · [Text](../maps/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md) · [Data](../maps/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts. Assume strong disorder and σ(β)² G > 1.

Under strong disorder with σ(β)² G > 1, fix ε > 0. For every sufficiently large u there is a positive integer duration at most C log u at which the normalized point-to-plane partition function strictly exceeds u with probability at least u^(−1−ε). The constant and cutoff may depend on ε. For each u the same duration works for every deterministic start and every independent field with the given law.

## Comparison with the literature

**Manuscript comparison · Related argument**

For each sufficiently high level, a deterministic duration works for all starts. Junk and Lacoin give the short-time conclusion in Proposition 4.2 of their general-walk paper. The iteration follows their earlier proof of Proposition 6.1.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n19.28)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- The two suprema range over durations. Only the point-to-point supremum includes optimization over the endpoint.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.StrongDisorderGap.C1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem logarithmic_short_block_tail_of_strongDisorder : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 1 < U₀ ∧
    ∀ u : ℝ, U₀ ≤ u → ∃ s : ℕ+, (s.val : ℝ) ≤ C * Real.log u ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
        (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
        (m : ℕ) (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x),
        ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
          P {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction
            p ν β hExp (fun j => ω j η) m (m + s.val) (Nat.le_add_right m s.val) x}
)
```

## Related results

- [Theorem 19.15 · Short-block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.md) · Changes of measure and negative free energy
- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md) · Changes of measure and negative free energy
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.27 · Lower bounds for the tail of the point-to-point supremum at arbitrarily high levels](../results/DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.28] · `\cite[Theorem~19.28]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.28 in the bibliography](../bibliography.html?q=19.28)

- [Stefan Junk, Hubert Lacoin · Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3 (JL26a)](../bibliography.html#JL26a-sk)
- [Path Overlap submission · Proof of Proposition 1.1, (A.5)–(A.7) and the following argument, pp. 29–30 (MS)](../bibliography.html#ms-ref-19-28)

Compare the restart and short-block arguments of Junk and Lacoin and Appendix A of the accompanying manuscript. A maximum over endpoints and a maximum of the sum over endpoints are different random variables. Uniformity over walks requires the stated common bounds.

Li, Sun, Wei and Zhang, submission copy, Proof of Proposition 1.1, (A.5)–(A.7) and the following argument, pp. 29–30.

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

Apply the restart argument to the arbitrarily large levels supplied by divergence of the expected supremum. This gives one short deterministic duration for each sufficiently large level in the product environment. Equality of partition function laws transfers that duration to all the stated starts and environments.

## Lean implementation

The library adapts Path Overlap proofs for the martingale, truncation, restart and maximum estimates. Retain the companion and upstream credits.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.json)
