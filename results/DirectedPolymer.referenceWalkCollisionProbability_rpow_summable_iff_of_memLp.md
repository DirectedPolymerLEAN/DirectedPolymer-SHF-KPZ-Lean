# Theorem 2.3 · Summability of weighted collision probabilities

[Numbered index](../numbers.html#n2.3) · [DP, Theorem 2.3]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.WeightedCollisionSummability
#check DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp
```

[Dependency map](../maps/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.html) · [Text](../maps/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md) · [Data](../maps/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.json)

## Mathematical statement

**Assumptions**

Fix a step law with square-integrable coordinates and let d′ be its support’s affine dimension.

Let rₙ be the probability that two independent walks starting at the origin meet at time n. If each step coordinate has finite second moment, the series with terms n^q rₙ over positive integers n converges exactly when q < d′/2 − 1. Here q is real and d′ is the affine dimension of the step support. At equality the series diverges.

## Comparison with the literature

**Deduction**

The equivalence requires matching upper and lower estimates in the affine dimension of the support. The lower estimate decides the borderline case.

[Compare by topic](../comparisons.html#n2.3)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- The affine dimension d′ is that of the support of p over the reals. The collision sum G counts meetings strictly after time zero in expectation.

## Scope

- This is a deduction from the meeting bounds. The walk reference provides context for the decay exponent.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.WeightedCollisionSummability.Criterion

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.WeightedCollisionSummability
```

## Exclude summability at the boundary exponent

Take the exponent given by the affine dimension. The strict inequality would say that a number is smaller than itself.

```lean
import DirectedPolymer.WeightedCollisionSummability

open MeasureTheory DirectedPolymer

example {d : ℕ+} (p : PMF (LatticeSite d))
    (h : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure) :
    let q := (stepDistributionSupportAffineDimension p : ℝ) / 2 - 1
    ¬ Summable (fun n : ℕ+ => Real.rpow (n : ℝ) q *
      (referenceWalkCollisionProbability p (n : ℕ)).toReal) := by
  intro q hs
  exact lt_irrefl q ((referenceWalkCollisionProbability_rpow_summable_iff_of_memLp
    p q h).mp hs)
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkCollisionProbability_rpow_summable_iff_of_memLp : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (q : ℝ)
  (hL2 : ∀ b : Fin d.val,
    MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure),
  let d' := stepDistributionSupportAffineDimension p
  Summable (fun n : ℕ+ =>
    Real.rpow (n : ℝ) q *
      (referenceWalkCollisionProbability p (n : ℕ)).toReal) ↔
    q < (d' : ℝ) / 2 - 1
)
```

## Related results

- [Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](../results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md) · Second moments and convergence
- [Theorem 4.22 · Two-sided power bounds for the mean squared error](../results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md) · Second moments and convergence
- [Theorem 2.9 · Sufficient condition for summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.md) · Random walks and collisions
- [Theorem 2.18 · Two-sided bounds on the probability of meeting at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.3] · `\cite[Theorem~2.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.3 in the bibliography](../bibliography.html?q=2.3)

- [Gregory F. Lawler, Vlada Limic · Theorem 2.3.9, equation (2.32) (LL10)](../bibliography.html#LL10-r3)
- [Frank Spitzer · Chapter II, §7, P5–P6 (Spi76)](../bibliography.html#Spi76-r1)

The conclusion uses both an upper and a lower collision estimate in the dimension generated by step differences. The upper estimate alone cannot give the divergent side, including equality.

**Finite second moments of the difference walk** · Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · Book · [Cambridge chapter 2](https://doi.org/10.1017/CBO9780511750854.003) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Published version · §1.4, p. 11, and Theorem 2.3.9, (2.32), p. 41 · Authors’ copy · §1.4, PDF p. 17, Theorem 2.3.9, (2.32), PDF p. 39 · The numbering agrees. The first location gives the printed Cambridge pages.

Finite coordinate second moments allow the local central limit comparison for the difference walk in positive rank. The library uses two-sided bounds at all positive times. The time-weighted series diverges at equality. For rank zero every step is deterministic.

**Comparison** · Frank Spitzer · [Principles of Random Walk, Chapter II, Harmonic Analysis](https://doi.org/10.1007/978-1-4757-4229-9_2) · [Springer, 2nd edition (1976), 54–104](https://doi.org/10.1007/978-1-4757-4229-9_2) · Book

Chapter II, §7, P5 and P6, pp. 70–73, especially P6 (3)–(4) and footnote 3 on p. 72

Use the lattice generated by differences of possible steps.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**G. F. Lawler and V. Limic**. Random Walk: A Modern Introduction. Cambridge edition, §§1.1–1.4, pp. 1–3, 7–8 and 11, Theorems 2.1.3 and 2.3.9, pp. 25 and 41, Propositions 2.4.4 and 2.4.6, pp. 54–56, Theorem 4.1.1, pp. 87–88, and §4.2, pp. 90–91. Passage checked. First returns start at time one. The Green function in (4.1) counts the initial visit too. For the simple walk, account for parity. For two independent walks, apply the recurrence criterion to their difference on the lattice generated by step differences. A deterministic step gives a separate trivial case.

- Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf) · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf) · [Passage](https://doi.org/10.1017/cbo9780511750854)

## Proof idea

Apply both sides of the two-sided meeting estimate and compare with the series of powers of n.

## Lean implementation

These proofs use the library’s walk estimates and Mathlib probability inequalities. The weighted threshold combines two library comparisons.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.json)
