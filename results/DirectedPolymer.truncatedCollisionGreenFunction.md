# Definition 19.22 · Truncated collision Green function

[Numbered index](../numbers.html#n19.22) · [DP, Definition 19.22]

Reader’s guide · Changes of measure and negative free energy · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.truncatedCollisionGreenFunction
```

[Dependency map](../maps/DirectedPolymer.truncatedCollisionGreenFunction.html) · [Text](../maps/DirectedPolymer.truncatedCollisionGreenFunction.md) · [Data](../maps/DirectedPolymer.truncatedCollisionGreenFunction.json)

## Mathematical statement

**Assumptions**

Use two independent copies of the same walk with the starting sites specified in the formula.

For two independent reference walks starting at x and y, sum their probabilities of meeting at times 1 through the cutoff. A cutoff of zero gives zero.

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.

## Scope

- The time-zero meeting probability is defined separately. Accumulated collision counts in the library start at positive times.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.StrongDisorderGap.TruncatedCollisionGreenFunction

Documented imports. Choose one. Other routes may exist.

```lean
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
noncomputable def truncatedCollisionGreenFunction {d : ℕ+}
    (p : PMF (LatticeSite d)) (n₀ : ℕ) (x y : LatticeSite d) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range n₀, referenceWalkCollisionProbabilityFromSites p x y (j + 1)
```

## Related results

- [Theorem 19.23 · Identities for the truncated collision Green function](../results/DirectedPolymer.truncatedCollisionGreenFunction_identities.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Definition 19.22] · `\cite[Definition~19.22]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 19.22 in the bibliography](../bibliography.html?q=19.22)

- [Stefan Junk, Hubert Lacoin · Theorem 2.1 and Remark 2.2, p. 92, Proposition 4.2 and Theorem 4.4, pp. 98–99, and §5.3 (JL26a)](../bibliography.html#JL26a-sk)
- [Path Overlap submission · Equation (A.2), p. 28 (MS)](../bibliography.html#ms-ref-19-22)

The library uses a two-walk definition that also works for nonsymmetric step laws.

Li, Sun, Wei and Zhang, submission copy, Equation (A.2), p. 28. The kernel sums meeting probabilities at positive times. The simple symmetric walk gives an equivalent formula using even times. The library definition works for arbitrary increments and includes a cutoff of zero.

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

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.truncatedCollisionGreenFunction.json)
