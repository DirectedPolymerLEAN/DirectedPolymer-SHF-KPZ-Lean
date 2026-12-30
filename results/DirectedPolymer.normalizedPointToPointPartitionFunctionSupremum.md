# Definition 19.17 · Supremum of the normalized point-to-point partition function over times and endpoints

[Numbered index](../numbers.html#n19.17) · [DP, Definition 19.17]

Reader’s guide · Changes of measure and negative free energy · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A1
#check DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.html) · [Text](../maps/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md) · [Data](../maps/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.json)

## Mathematical statement

**Assumptions**

The environment is fixed. Specify the step law, the disorder law, an admissible parameter, a start and a finite cutoff.

For a fixed start at time m and site x, take the supremum of the normalized point-to-point partition function over all destinations and durations from 0 through L. The endpoint can vary with the duration.

## Setting and notation

- The point-to-plane supremum ranges over durations up to the cutoff. For the point-to-point supremum, also vary the endpoint. Both use normalized partition functions. Both include duration zero.

## Scope

- For restarting the strict threshold is important. The starting time and starting site are deterministic.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.StrongDisorderGap.NormalizedPointToPointPartitionFunctionSupremum

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A1
import DirectedPolymer.Frozen.StrongDisorderGap.A2
import DirectedPolymer.Frozen.StrongDisorderGap.A3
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
noncomputable def normalizedPointToPointPartitionFunctionSupremum {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m L : ℕ) (x : LatticeSite d) : ℝ≥0∞ :=
  ⨆ j : Fin (L + 1), ⨆ y : LatticeSite d,
    normalizedPointToPointPartitionFunction p ν β hExp ω m (m + j.val)
      (Nat.le_add_right m j.val) x y
```

## Related results

- [Definition 19.16 · Supremum of the normalized point-to-plane partition function up to a fixed time](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum.md) · Changes of measure and negative free energy
- [Theorem 19.18 · Almost everywhere measurability and mean bounds for suprema of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Definition 19.17] · `\cite[Definition~19.17]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 19.17 in the bibliography](../bibliography.html?q=19.17)

- [Stefan Junk, Hubert Lacoin · Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3 (JL26a)](../bibliography.html#JL26a-sk)
- [Path Overlap submission · Second maximum in (A.3), p. 29 (MS)](../bibliography.html#ms-ref-19-17)

The second maximum in the paper ranges over endpoints as well as time.

Li, Sun, Wei and Zhang, submission copy, Second maximum in (A.3), p. 29. Both the time and the endpoint vary. The library takes a countable supremum to accommodate general increment laws. The empty path is included.

**Convention** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang · Junk and Lacoin**. Endpoint maxima and the strong-disorder threshold. Li, Sun, Wei and Zhang, submission copy, Appendix A, pp. 28–34, especially (A.3)–(A.7) · Junk and Lacoin, Orbita Mathematicae 3 (2026), Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3, starting on p. 106. Comparison from the recorded source review. For the short-time tail bound compare Proposition 4.2 of the general-walk paper by Junk and Lacoin. The manuscript credits the iteration to their earlier work, author version 2402.02562v3, proof of Proposition 6.1, (29), pp. 12–13. Lemma A.1 allows infinite weight variance. The general-walk critical statement in the library requires a strict gap.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Lean implementation

The library adapts Path Overlap proofs for the martingale, truncation, restart and maximum estimates. Retain the companion and upstream credits.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.json)
