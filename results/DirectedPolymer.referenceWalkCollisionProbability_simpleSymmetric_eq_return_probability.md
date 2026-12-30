# Theorem 2.14 · Meeting and even-time return for simple symmetric walk

[Numbered index](../numbers.html#n2.14) · [DP, Theorem 2.14]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability
```

[Dependency map](../maps/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.html) · [Text](../maps/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md) · [Data](../maps/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.json)

## Mathematical statement

**Assumptions**

Use the nearest-neighbor walk, with probability 1/(2d) in each signed coordinate direction.

Two simple symmetric walks meet at time n with the return probability at time 2n.

## Comparison with the literature

**Specialization**

Opposite steps span the coordinate directions. Symmetry gives the even-time return identity in this case.

[Compare by topic](../comparisons.html#n2.14)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- The affine dimension d′ is that of the support of p over the reals. The collision sum G counts meetings strictly after time zero in expectation.

## Scope

- Thresholds for the weighted sums depend on d. No claim of convergence at the borderline follows from an upper estimate alone.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.ReferenceWalkEstimates.SimpleSymmetricCollisionReturn

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.ReferenceWalk.Estimates
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability : (
∀ (d : ℕ+) (n : ℕ),
  referenceWalkCollisionProbability (simpleSymmetricStepDistribution d) n =
    referenceWalkTransitionProbability (simpleSymmetricStepDistribution d)
      0 (2 * n) (Nat.zero_le (2 * n)) 0 0
)
```

## Related results

- [Theorem 2.7 · Meeting probability via even-time return for symmetric increments](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric.md) · Random walks and collisions
- [Theorem 2.9 · Sufficient condition for summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.md) · Random walks and collisions
- [Theorem 2.3 · Summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md) · Random walks and collisions
- [Theorem 2.13 · Affine dimension for simple symmetric walk](../results/DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric.md) · Random walks and collisions
- [Theorem 2.15 · Transition bound for simple symmetric walk](../results/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.14] · `\cite[Theorem~2.14]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.14 in the bibliography](../bibliography.html?q=2.14)

- [Francis Comets, Quansheng Liu · §1.2, (4), (8), and the paragraph preceding (10), pp. 314–315 (CL17)](../bibliography.html#CL17-sb)
- [Gregory F. Lawler, Vlada Limic · §1.1, pp. 1–3 (LL10)](../bibliography.html#LL10-sc)

In the simple symmetric case one walk at twice the time has the same return probability as the difference walk at the original time.

**Symmetry of simple random walk** · Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · Book · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf#page=1) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Published version · §1.1, pp. 1–3 · Authors’ copy · §1.1, PDF pp. 9–11 · Cambridge pagination is given first. The authors’ PDF uses different pages.

Negating an independent copy preserves its law. A meeting at step n thus has the probability of a return after twice as many steps. This identity also covers time zero.

**Reference walk comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4), (8), and the paragraph preceding (10), pp. 314–315 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

For simple symmetric walk the meeting probability equals the even-time return probability. Estimates of this probability and summability with a time factor require further walk bounds.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**G. F. Lawler and V. Limic**. Random Walk: A Modern Introduction. Cambridge edition, §§1.1–1.4, pp. 1–3, 7–8 and 11, Theorems 2.1.3 and 2.3.9, pp. 25 and 41, Propositions 2.4.4 and 2.4.6, pp. 54–56, Theorem 4.1.1, pp. 87–88, and §4.2, pp. 90–91. Passage checked. First returns start at time one. The Green function in (4.1) counts the initial visit too. For the simple walk, account for parity. For two independent walks, apply the recurrence criterion to their difference on the lattice generated by step differences. A deterministic step gives a separate trivial case.

- Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf) · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf) · [Passage](https://doi.org/10.1017/cbo9780511750854)

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is our Wₙ times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Negation preserves the simple symmetric step law. Apply the identity for symmetric steps that relates a meeting of two walks to a return of one walk in twice as many steps.

## Lean implementation

The walk estimates use earlier companion arguments on binomial and product estimates. The provenance of four lines concerning finite kernels remains unresolved.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.json)
