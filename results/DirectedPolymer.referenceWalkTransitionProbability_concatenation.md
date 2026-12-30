# Theorem 2.5 · Composition of reference walk transitions

[Numbered index](../numbers.html#n2.5) · [DP, Theorem 2.5]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkTransitionProbability_concatenation
```

[Dependency map](../maps/DirectedPolymer.referenceWalkTransitionProbability_concatenation.html) · [Text](../maps/DirectedPolymer.referenceWalkTransitionProbability_concatenation.md) · [Data](../maps/DirectedPolymer.referenceWalkTransitionProbability_concatenation.json)

## Mathematical statement

**Assumptions**

Take a probability law on integer increments. The affine dimension d′ is computed in the real vector space containing the support.

Transition probabilities compose by summing over the position at an intermediate time.

## Comparison with the literature

**Deduction**

For any step law, independent increments on the two intervals give the Chapman–Kolmogorov equation by convolution. No symmetry is required.

[Compare by topic](../comparisons.html#n2.5)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- The affine dimension d′ is that of the support of p over the reals. The collision sum G counts meetings strictly after time zero in expectation.

## Scope

- The even-time formula requires symmetry. Composition and the difference law do not.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.ReferenceWalkEstimates.TransitionConcatenation

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.ReferenceWalk.Estimates
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkTransitionProbability_concatenation : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n)
    (x y : LatticeSite d),
  referenceWalkTransitionProbability p m n (Nat.le_trans hmk hkn) x y =
    ∑' z : LatticeSite d,
      referenceWalkTransitionProbability p m k hmk x z *
        referenceWalkTransitionProbability p k n hkn z y
)
```

## Related results

- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · Paths and partition functions
- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · Paths and partition functions
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · Second moments and convergence
- [Definition 2.1 · Affine dimension of the step support](../results/DirectedPolymer.stepDistributionSupportAffineDimension.md) · Random walks and collisions
- [Theorem 2.6 · Meeting probability via return at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.5] · `\cite[Theorem~2.5]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.5 in the bibliography](../bibliography.html?q=2.5)

- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)
- [Gregory F. Lawler, Vlada Limic · §1.1, p. 3, and remark at the end of §1.2, p. 7 (LL10)](../bibliography.html#LL10-sg)

Condition on the intermediate position. The second part uses independent increments, so summing over the intermediate sites gives the transition rule.

**Transition probabilities** · Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · Book · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf#page=3) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Published version · §1.1, p. 3, and remark at the end of §1.2, p. 7 · Authors’ copy · §1.1, PDF p. 10, and remark at the end of §1.2, PDF p. 13 · Cambridge pagination is given first. The authors’ PDF uses different pages.

Sum the joint probability at the intermediate and final times over all intermediate sites. Independence of increments gives the product. The library allows any step law, including a time interval of length zero.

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

Split the increments at the intermediate time. Independence gives a convolution of the two displacement laws. Sum over the intermediate site, multiplying the probability of reaching it by the probability of going from that site to the prescribed endpoint. Either interval may have length zero.

## Lean implementation

The walk estimates use earlier companion arguments on binomial and product estimates. The provenance of four lines concerning finite kernels remains unresolved.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkTransitionProbability_concatenation.json)
