# Definition 1.42 · Probability that two walks meet again

[Numbered index](../numbers.html#n1.42) · [DP, Definition 1.42]

Reader’s guide · Paths and partition functions · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkMeetingProbability
```

[Dependency map](../maps/DirectedPolymer.referenceWalkMeetingProbability.html) · [Text](../maps/DirectedPolymer.referenceWalkMeetingProbability.md) · [Data](../maps/DirectedPolymer.referenceWalkMeetingProbability.json)

## Mathematical statement

**Assumptions**

Take independent walks with the same step law. A first return or further meeting is always at a strictly positive time.

Start the two independent walks at the origin with common step law p. Take the supremum over finite durations of the probability that they meet at least once after time zero. Denote this probability by π(p).

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- Meetings concern the two walks at the same time. A further meeting excludes the start.

## Scope

- A single walk can fail to return even when two copies always meet. The simple symmetric case uses the even-time identity.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.PolymerAndWalkIdentities.D7

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def referenceWalkMeetingProbability {d : ℕ+}
    (p : PMF (LatticeSite d)) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
    if 0 < pathCollisionLocalTime n a b
    then referencePathProbability p a * referencePathProbability p b else 0
```

## Related results

- [Theorem 2.6 · Meeting probability via return at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md) · Random walks and collisions
- [Theorem 2.7 · Meeting probability via even-time return for symmetric increments](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric.md) · Random walks and collisions
- [Theorem 2.14 · Meeting and even-time return for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md) · Random walks and collisions
- [Definition 1.41 · Probability of return to the origin](../results/DirectedPolymer.referenceWalkReturnProbability.md) · Paths and partition functions
- [Theorem 1.43 · First return decomposition](../results/DirectedPolymer.referenceWalk_first_return_renewal.md) · Paths and partition functions

## Cite this result

[DP, Definition 1.42] · `\cite[Definition~1.42]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 1.42 in the bibliography](../bibliography.html?q=1.42)

- [Gregory F. Lawler, Vlada Limic · §4.2, first visit distribution, p. 90 (LL10)](../bibliography.html#LL10-sa)

Only meetings at positive times count. Increasing the horizon exhausts the event of a later meeting.

**First return of the difference walk** · Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · Book · [Cambridge chapter 4](https://doi.org/10.1017/CBO9780511750854.005) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Published version · §4.2, first visit distribution, p. 90 · Authors’ copy · §4.2, PDF pp. 77–78 · Both editions count only positive visit times. The series for all visits also counts time zero.

The source defines a first visit for one walk. Apply it to the difference of independent walks started together. Increasing the observation time gives the probability of a further meeting.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**G. F. Lawler and V. Limic**. Random Walk: A Modern Introduction. Cambridge edition, §§1.1–1.4, pp. 1–3, 7–8 and 11, Theorems 2.1.3 and 2.3.9, pp. 25 and 41, Propositions 2.4.4 and 2.4.6, pp. 54–56, Theorem 4.1.1, pp. 87–88, and §4.2, pp. 90–91. Passage checked. First returns start at time one. The Green function in (4.1) counts the initial visit too. For the simple walk, account for parity. For two independent walks, apply the recurrence criterion to their difference on the lattice generated by step differences. A deterministic step gives a separate trivial case.

- Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf) · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf) · [Passage](https://doi.org/10.1017/cbo9780511750854)

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is our Wₙ times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkMeetingProbability.json)
