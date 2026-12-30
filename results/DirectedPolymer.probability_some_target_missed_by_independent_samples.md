# Theorem 7.40 · Probability of missing at least one target with a common set of independent samples

[Numbered index](../numbers.html#n7.40) · [DP, Theorem 7.40]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_some_target_missed_by_independent_samples
```

[Dependency map](../maps/DirectedPolymer.probability_some_target_missed_by_independent_samples.html) · [Text](../maps/DirectedPolymer.probability_some_target_missed_by_independent_samples.md) · [Data](../maps/DirectedPolymer.probability_some_target_missed_by_independent_samples.json)

## Mathematical statement

**Assumptions**

The probability space is fixed. For a product of failure probabilities use independent trials with events measurable up to null sets. In the sampling result the joint law is a product measure and the targets are measurable sets of pairs.

Draw a point and k candidates independently, with a common law for the candidates. Each target is a measurable set of pairs. A candidate hits a target if the drawn point and the candidate form a pair in that set. For each target, consider the probability that its conditional chance of a hit with one candidate, given the drawn point, is at most b. The sum of these probabilities plus the number of targets times exp(−kb) bounds the probability that at least one target is missed by all candidates.

## Comparison with the literature

**Deduction · Manuscript comparison**

Combine independent trials with a common lower bound or a union bound over targets, as appropriate.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n7.40)

## Setting and notation

- An event is evaluated under the indicated probability law. Check independence for the trials used in each estimate.

## Scope

- The cutoff b is an arbitrary real number. The same candidates may be used for every target. The error term from the conditional success probabilities is summed over the targets.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.IndependentTrials.ProbabilitySomeTargetMissedByIndependentSamples

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Spine
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem probability_some_target_missed_by_independent_samples : (
∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
  {κ : Type w} [Fintype κ] (A : κ → Set (X × Y)) (hA : ∀ j, MeasurableSet (A j))
  (k : ℕ) (b : ℝ),
  (μ.prod (Measure.pi (fun _ : Fin k => ν))).real
    {z | ∃ j, ∀ i, (z.1, z.2 i) ∉ A j} ≤
    (∑ j, μ.real {x | ν.real {y | (x, y) ∈ A j} ≤ b}) +
      (Fintype.card κ : ℝ) * Real.exp (-(k : ℝ) * b)
)
```

## Related results

- [Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](../results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md) · Changes of measure and coarse graining
- [Theorem 7.43 · Independence for disjoint coordinate sets](../results/DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.md) · Changes of measure and coarse graining
- [Theorem 7.39 · Bound on the probability of missing a target](../results/DirectedPolymer.probability_some_target_missed_le_card_mul_exp.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.40] · `\cite[Theorem~7.40]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.40 in the bibliography](../bibliography.html?q=7.40)

- [Erik Bates · Theorem 3.1 and the proof of Theorem 2.1 (Bat21)](../bibliography.html#Bat21-r1)
- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)
- [Path Overlap submission · Theorem 1.3 (MS)](../bibliography.html#PO-Theorem-1-3)

The bounds follow from independent trials and a union bound over the chosen targets. Bates provides context for several candidate paths. His localization theorem requires additional hypotheses.

Li, Sun, Wei and Zhang, submission copy, Proof of Theorem 1.3, (5.1)–(5.2), p. 27. The library allows a finite family of measurable targets with one sample of candidate paths. The paper uses time blocks. Bates’s subsequent joining of paths is a separate step in the companion.

**Comparison** · Erik Bates · [Full-path localization of directed polymers](https://doi.org/10.1214/21-ejp641) · [Electronic Journal of Probability 26 (2021), paper 74, 1–24](https://doi.org/10.1214/21-ejp641) · [Article text](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-26/issue-none/Full-path-localization-of-directed-polymers/10.1214/21-EJP641.pdf#page=8) · [arXiv 1910.12012v4](https://arxiv.org/pdf/1910.12012v4)

Published version · Theorem 3.1 and the proof of Theorem 2.1, (3.1), p. 8 · arXiv 1910.12012v4 · Theorem 3.1 and (3.1), pp. 8–9 · In the journal both items are on the same page.

For Gaussian disorder, at a positive inverse temperature where the limiting free energy is differentiable and its derivative is smaller than the inverse temperature, fix the number of regular subintervals. With high probability a finite family covers high polymer mass, allowing a different path on each subinterval. This provides context. The finite trial calculation uses independence.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**E. Bates**. Full-path localization of directed polymers. Journal article · Theorem 3.1 and the proof of Theorem 2.1, (3.1), p. 8. Passage checked. A finite collection of paths gives a high-probability covering statement under the paper’s hypotheses. This provides context for testing several targets. The finite sampling bound in the library is an elementary probabilistic tool and does not assert that localization theorem.

- Erik Bates · [Full-path localization of directed polymers](https://doi.org/10.1214/21-ejp641) · [Electronic Journal of Probability 26 (2021), paper 74, 1–24](https://doi.org/10.1214/21-ejp641) · [arXiv 1910.12012v4](https://arxiv.org/pdf/1910.12012v4) · [Article text](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-26/issue-none/Full-path-localization-of-directed-polymers/10.1214/21-EJP641.pdf) · [Passage](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-26/issue-none/Full-path-localization-of-directed-polymers/10.1214/21-EJP641.pdf#page=8)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

For each target condition on the drawn point. Set aside points for which the conditional hit probability is too small. Elsewhere independence of the candidates gives the exponential bound. Integrate over the point and sum over the targets.

## Lean implementation

The library uses finite tilts, product measures, independent blocks and earlier free-energy estimates. The source notes distinguish the companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.probability_some_target_missed_by_independent_samples.json)
