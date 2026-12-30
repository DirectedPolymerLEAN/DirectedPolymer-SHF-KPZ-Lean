# Theorem 1.46 · Meeting probability for simple symmetric walks

[Numbered index](../numbers.html#n1.46) · [DP, Theorem 1.46]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability
```

[Dependency map](../maps/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.html) · [Text](../maps/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md) · [Data](../maps/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.json)

## Mathematical statement

**Assumptions**

Take independent walks with the same step law. A first return or further meeting is always at a strictly positive time.

In any positive dimension, the probability of a further meeting equals the probability that one simple symmetric walk ever returns. The difference walk has the law of the original walk observed at even times, and all returns have even times. For a deterministic nonzero step two walks always meet but a single walk never returns.

## Comparison with the literature

**Specialization**

For simple symmetric walk the return calculation reduces to even times, by symmetry and parity.

[Compare by topic](../comparisons.html#n1.46)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- Meetings concern the two walks at the same time. A further meeting excludes the start.

## Scope

- A single walk can fail to return even when two copies always meet. The simple symmetric case uses the even-time identity.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PolymerAndWalkIdentities.C4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability : (
∀ d : ℕ+,
  referenceWalkMeetingProbability (simpleSymmetricStepDistribution d) =
    referenceWalkReturnProbability (simpleSymmetricStepDistribution d)
)
```

## Related results

- [Theorem 2.6 · Meeting probability via return at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md) · Random walks and collisions
- [Theorem 2.7 · Meeting probability via even-time return for symmetric increments](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric.md) · Random walks and collisions
- [Theorem 2.14 · Meeting and even-time return for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md) · Random walks and collisions
- [Theorem 1.45 · Meeting probability via the difference walk](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.46] · `\cite[Theorem~1.46]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.46 in the bibliography](../bibliography.html?q=1.46)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (8) and (10), pp. 314–315 (CL17)](../bibliography.html#CL17-sa)
- [Gregory F. Lawler, Vlada Limic · §1.1, pp. 1–3 (LL10)](../bibliography.html#LL10-sc)

The simple walk can return only at even times. Sampling those times gives the law of the difference walk as a process.

**Parity of simple random walk** · Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · Book · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf#page=1) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Published version · §1.1, pp. 1–3 · Authors’ copy · §1.1, PDF pp. 9–11 · Cambridge pagination is given first. The authors’ PDF uses different pages.

By symmetry the difference process at integer times has the law of a simple walk sampled at even times. Every return to the origin has even time, so sampling this way misses no return.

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

The difference walk has the return probabilities of the simple walk at even times. The simple walk cannot return at odd times, so their Green functions agree. The first-return formula then gives the same probability of ever returning.

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.json)
