# Theorem 7.38 · Failure bound under a common lower bound on success

[Numbered index](../numbers.html#n7.38) · [DP, Theorem 7.38]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_no_success_le_pow_and_exp
```

[Dependency map](../maps/DirectedPolymer.probability_no_success_le_pow_and_exp.html) · [Text](../maps/DirectedPolymer.probability_no_success_le_pow_and_exp.md) · [Data](../maps/DirectedPolymer.probability_no_success_le_pow_and_exp.json)

## Mathematical statement

**Assumptions**

The probability space is fixed. For a product of failure probabilities use independent trials with events measurable up to null sets. In the sampling result the joint law is a product measure and the targets are measurable sets of pairs.

For k independent trials, if each success probability is at least p, the probability of no success is at most (1 − p)ᵏ, which is at most exp(−kp).

## Comparison with the literature

**Deduction · Manuscript comparison**

Combine independent trials with a common lower bound or a union bound over targets, as appropriate.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n7.38)

## Setting and notation

- An event is evaluated under the indicated probability law. Check independence for the trials used in each estimate.

## Scope

- The lower bound p is a real number. The useful range is 0 ≤ p ≤ 1. For multiple targets independence across trials is sufficient for each fixed target.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.IndependentTrials.ProbabilityNoSuccessLePowAndExp

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Spine
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem probability_no_success_le_pow_and_exp : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type v} [Fintype ι] (A : ι → Set Ω)
  (hA : ∀ i, NullMeasurableSet (A i) P) (hIndep : iIndepSet A P)
  (p : ℝ) (hp : ∀ i, p ≤ P.real (A i)),
  P.real (⋂ i, (A i)ᶜ) ≤ (1 - p) ^ Fintype.card ι ∧
  (1 - p) ^ Fintype.card ι ≤ Real.exp (-(Fintype.card ι : ℝ) * p)
)
```

## Related results

- [Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](../results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md) · Changes of measure and coarse graining
- [Theorem 7.43 · Independence for disjoint coordinate sets](../results/DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.md) · Changes of measure and coarse graining
- [Theorem 7.37 · Exponential bound for failure of all trials](../results/DirectedPolymer.probability_no_success_le_exp_neg_sum.md) · Changes of measure and coarse graining
- [Theorem 7.39 · Bound on the probability of missing a target](../results/DirectedPolymer.probability_some_target_missed_le_card_mul_exp.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.38] · `\cite[Theorem~7.38]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.38 in the bibliography](../bibliography.html?q=7.38)

- [Erik Bates · Theorem 3.1 and the proof of Theorem 2.1 (Bat21)](../bibliography.html#Bat21-r1)
- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)
- [Path Overlap submission · Theorem 1.3 (MS)](../bibliography.html#PO-Theorem-1-3)

The bounds follow from independent trials and a union bound over the chosen targets. Bates provides context for several candidate paths. His localization theorem requires additional hypotheses.

Li, Sun, Wei and Zhang, submission copy, Proof of Theorem 1.3 just before (5.2), p. 27. For a fixed path and time block, independent sampling gives an exponential bound on the chance that all candidates fail. The paper credits the sampling argument to Bates and Chatterjee.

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

Replace each failure probability in the product by one minus the common lower bound on success. Raise this upper bound to the number of trials and apply the exponential inequality.

## Lean implementation

The library uses finite tilts, product measures, independent blocks and earlier free-energy estimates. The source notes distinguish the companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.probability_no_success_le_pow_and_exp.json)
