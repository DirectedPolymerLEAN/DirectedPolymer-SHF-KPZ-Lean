# Theorem 2.6 · Meeting probability via return at a fixed time

[Numbered index](../numbers.html#n2.6) · [DP, Theorem 2.6]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability
```

[Dependency map](../maps/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.html) · [Text](../maps/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md) · [Data](../maps/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.json)

## Mathematical statement

**Assumptions**

Take a probability law on integer increments. The affine dimension d′ is computed in the real vector space containing the support.

The meeting probability at time n equals the return probability of the difference walk.

## Comparison with the literature

**Deduction**

Independent increments give the composition formula. For two independent walks, meeting at a given time means that their difference is zero.

[Compare by topic](../comparisons.html#n2.6)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- The affine dimension d′ is that of the support of p over the reals. The collision sum G counts meetings strictly after time zero in expectation.

## Scope

- The even-time formula requires symmetry. Composition and the difference law do not.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionDifferenceReturn

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.ReferenceWalk.Estimates
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkCollisionProbability_eq_difference_return_probability : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ),
  referenceWalkCollisionProbability p n =
    referenceWalkTransitionProbability (differenceStepDistribution p)
      0 n (Nat.zero_le n) 0 0
)
```

## Related results

- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · Paths and partition functions
- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · Paths and partition functions
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · Second moments and convergence
- [Theorem 2.5 · Composition of reference walk transitions](../results/DirectedPolymer.referenceWalkTransitionProbability_concatenation.md) · Random walks and collisions
- [Theorem 2.7 · Meeting probability via even-time return for symmetric increments](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.6] · `\cite[Theorem~2.6]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.6 in the bibliography](../bibliography.html?q=2.6)

- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)
- [Gregory F. Lawler, Vlada Limic · §1.1, pp. 1–3 (LL10)](../bibliography.html#LL10-sc)

At the specified time the two positions agree exactly when their difference is zero.

**Walk with independent increments** · Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · Book · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf#page=1) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Published version · §1.1, pp. 1–3 · Authors’ copy · §1.1, PDF pp. 9–10 · Cambridge pagination is given first. The authors’ PDF uses different pages.

Subtract two independent paths step by step. At a fixed time they agree exactly when the difference is zero. This deduction allows arbitrary increments and includes time zero.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**G. F. Lawler and V. Limic**. Random Walk: A Modern Introduction. Cambridge edition, §§1.1–1.4, pp. 1–3, 7–8 and 11, Theorems 2.1.3 and 2.3.9, pp. 25 and 41, Propositions 2.4.4 and 2.4.6, pp. 54–56, Theorem 4.1.1, pp. 87–88, and §4.2, pp. 90–91. Passage checked. First returns start at time one. The Green function in (4.1) counts the initial visit too. For the simple walk, account for parity. For two independent walks, apply the recurrence criterion to their difference on the lattice generated by step differences. A deterministic step gives a separate trivial case.

- Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf) · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf) · [Passage](https://doi.org/10.1017/cbo9780511750854)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Sum the squared endpoint probabilities of one walk. This is the mass at zero of the convolution of the endpoint law with its reflection, which is the return probability of the difference walk.

## Lean implementation

The walk estimates use earlier companion arguments on binomial and product estimates. The provenance of four lines concerning finite kernels remains unresolved.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.json)
