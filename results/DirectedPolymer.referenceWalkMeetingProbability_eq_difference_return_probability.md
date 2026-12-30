# Theorem 1.45 · Meeting probability via the difference walk

[Numbered index](../numbers.html#n1.45) · [DP, Theorem 1.45]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability
```

[Dependency map](../maps/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.html) · [Text](../maps/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · [Data](../maps/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.json)

## Mathematical statement

**Assumptions**

Take independent walks with the same step law. A first return or further meeting is always at a strictly positive time.

The probability π(p) of a further meeting equals the probability that the difference walk ever returns after time zero. It lies in (0,1]. It is positive because both walks can take the same first step of positive probability.

## Comparison with the literature

**Deduction**

The return calculation applies to the difference walk. After a common start, the first meeting counted is at a positive time.

[Compare by topic](../comparisons.html#n1.45)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- Meetings concern the two walks at the same time. A further meeting excludes the start.

## Scope

- A single walk can fail to return even when two copies always meet. The simple symmetric case uses the even-time identity.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PolymerAndWalkIdentities.C3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkMeetingProbability_eq_difference_return_probability : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  0 < referenceWalkMeetingProbability p ∧
  referenceWalkMeetingProbability p ≤ 1 ∧
  referenceWalkMeetingProbability p = referenceWalkReturnProbability (differenceStepDistribution p)
)
```

## Related results

- [Theorem 2.6 · Meeting probability via return at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md) · Random walks and collisions
- [Theorem 2.7 · Meeting probability via even-time return for symmetric increments](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric.md) · Random walks and collisions
- [Theorem 2.14 · Meeting and even-time return for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md) · Random walks and collisions
- [Theorem 1.44 · First meeting and first return of the difference walk](../results/DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.md) · Paths and partition functions
- [Theorem 1.46 · Meeting probability for simple symmetric walks](../results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.45] · `\cite[Theorem~1.45]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.45 in the bibliography](../bibliography.html?q=1.45)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (8) and (10), pp. 314–315 (CL17)](../bibliography.html#CL17-sa)
- [Gregory F. Lawler, Vlada Limic · §4.2, first visit distribution, p. 90 (LL10)](../bibliography.html#LL10-sa)

The return event for the difference walk records a further meeting. A common first step has positive probability for every lattice step law.

**Total return probability** · Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · Book · [Cambridge chapter 4](https://doi.org/10.1017/CBO9780511750854.005) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Published version · §4.2, first visit distribution, p. 90 · Authors’ copy · §4.2, PDF pp. 77–78 · Both editions count only positive visit times. The series for all visits also counts time zero.

For the difference walk a return is a meeting. A common first step of positive probability gives strict positivity. The sum of the disjoint first return probabilities is at most one.

**Simple walk comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (8) and (10), pp. 314–315 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

For simple symmetric walk in dimension at least three the difference of two independent walks has the law of one walk at even times. The initial meeting is certain. Subtract it to count only positive-time meetings. For general increments use the difference walk.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**G. F. Lawler and V. Limic**. Random Walk: A Modern Introduction. Cambridge edition, §§1.1–1.4, pp. 1–3, 7–8 and 11, Theorems 2.1.3 and 2.3.9, pp. 25 and 41, Propositions 2.4.4 and 2.4.6, pp. 54–56, Theorem 4.1.1, pp. 87–88, and §4.2, pp. 90–91. Passage checked. First returns start at time one. The Green function in (4.1) counts the initial visit too. For the simple walk, account for parity. For two independent walks, apply the recurrence criterion to their difference on the lattice generated by step differences. A deterministic step gives a separate trivial case.

- Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf) · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf) · [Passage](https://doi.org/10.1017/cbo9780511750854)

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is our Wₙ times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Sum the first-meeting probabilities over all positive times and use the first-return identity for the difference walk. A meeting already has positive probability at the first step because both walks can choose the same step.

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.json)
