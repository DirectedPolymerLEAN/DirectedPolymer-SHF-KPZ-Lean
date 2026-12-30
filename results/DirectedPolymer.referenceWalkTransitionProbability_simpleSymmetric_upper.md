# Theorem 2.15 · Transition bound for simple symmetric walk

[Numbered index](../numbers.html#n2.15) · [DP, Theorem 2.15]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper
```

[Dependency map](../maps/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.html) · [Text](../maps/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.md) · [Data](../maps/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.json)

## Mathematical statement

**Assumptions**

Use the nearest-neighbor walk, with probability 1/(2d) in each signed coordinate direction.

For every d ≥ 1 there is C > 0 depending only on d such that for duration t ≥ 1 every transition probability of simple symmetric walk is at most C t^(−d/2).

## Comparison with the literature

**Specialization**

For simple symmetric walk, the even-time local central limit estimate supplies the decay needed for the indicated dimension.

[Compare by topic](../comparisons.html#n2.15)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- The affine dimension d′ is that of the support of p over the reals. The collision sum G counts meetings strictly after time zero in expectation.

## Scope

- Thresholds for the weighted sums depend on d. No claim of convergence at the borderline follows from an upper estimate alone.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.ReferenceWalkEstimates.SimpleSymmetricTransitionUpperBound

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.ReferenceWalk.Estimates
```

## Choose a transition bound before the starting point

Use the bound from time zero for every duration and pair of sites with one constant.

```lean
import DirectedPolymer.ReferenceWalk.Estimates

open DirectedPolymer

example (d : ℕ+) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ x y : LatticeSite d,
      referenceWalkTransitionProbability (simpleSymmetricStepDistribution d)
        0 n (Nat.zero_le n) x y ≤
      ENNReal.ofReal (C * Real.rpow (n : ℝ) (-((d : ℕ) : ℝ) / 2)) := by
  obtain ⟨C, hC, h⟩ := referenceWalkTransitionProbability_simpleSymmetric_upper d
  refine ⟨C, hC, ?_⟩
  intro n hn x y
  simpa only [Nat.sub_zero] using h 0 n (Nat.zero_le n) hn x y
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkTransitionProbability_simpleSymmetric_upper : (
∀ (d : ℕ+), ∃ C : ℝ, 0 < C ∧
  ∀ (m n : ℕ) (hmn : m ≤ n), m < n →
    ∀ (x y : LatticeSite d),
      referenceWalkTransitionProbability (simpleSymmetricStepDistribution d)
        m n hmn x y ≤
          ENNReal.ofReal
            (C * Real.rpow ((n - m : ℕ) : ℝ) (-((d : ℕ) : ℝ) / 2))
)
```

## Related results

- [Theorem 2.7 · Meeting probability via even-time return for symmetric increments](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric.md) · Random walks and collisions
- [Theorem 2.9 · Sufficient condition for summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.md) · Random walks and collisions
- [Theorem 2.3 · Summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md) · Random walks and collisions
- [Theorem 2.14 · Meeting and even-time return for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md) · Random walks and collisions
- [Theorem 2.16 · Weighted collision sum for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.15] · `\cite[Theorem~2.15]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.15 in the bibliography](../bibliography.html?q=2.15)

- [Francis Comets, Quansheng Liu · §1.2, (4), (8), and the paragraph preceding (10), pp. 314–315 (CL17)](../bibliography.html#CL17-sb)
- [Gregory F. Lawler, Vlada Limic · Theorem 2.1.3, equation (2.8) (LL10)](../bibliography.html#LL10-r2)

The local central limit comparison is for simple symmetric walk, including its parity. The meeting probability at each time uses the even-time return probability. Weighted summability follows by summing the resulting powers.

**Local bound with parity** · Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · Book · [Cambridge chapter 2](https://doi.org/10.1017/CBO9780511750854.003) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Published version · §1.1, p. 3, and Theorem 2.1.3, (2.8), p. 25 · Authors’ copy · §1.1, PDF p. 11, Theorem 2.1.3, (2.8), PDF p. 27 · Both editions use the sum at consecutive times to account for parity.

For simple symmetric walk the theorem controls the sum of the probabilities at two consecutive times. Nonnegativity bounds each term, uniformly in displacement. Translation gives the estimate from every site.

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

Apply the uniform transition bound to the simple symmetric step law. Its support has full affine dimension, so the exponent uses the entire lattice dimension.

## Lean implementation

The walk estimates use earlier companion arguments on binomial and product estimates. The provenance of four lines concerning finite kernels remains unresolved.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.json)
