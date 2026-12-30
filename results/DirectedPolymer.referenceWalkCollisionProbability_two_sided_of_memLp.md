# Theorem 2.18 · Two-sided bounds on the probability of meeting at a fixed time

[Numbered index](../numbers.html#n2.18) · [DP, Theorem 2.18]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.ReferenceWalkExtensions
#check DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp
```

[Dependency map](../maps/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.html) · [Text](../maps/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md) · [Data](../maps/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.json)

## Mathematical statement

**Assumptions**

For the two-sided meeting estimate use finite coordinate second moments. For the exponential estimates require E[exp(tX)] ≤ exp(ct²/2) for each step coordinate X and all real t, with c > 0. Use i < j for a time interval.

Suppose each step coordinate has finite second moment. For two independent copies from the origin, the probability of meeting at time n lies between positive multiples of n^(−d′/2) for every n ≥ 1. Here d′ is the affine dimension of the step support. The lower multiplier is 9/(16(4√M + 1)^(d′)), where M is the expected squared Euclidean step length. Drift is allowed.

## Comparison with the literature

**Related argument**

The lower estimate counts likely endpoints near the mean. Cauchy–Schwarz converts this count to a bound on the meeting probability.

[Compare by topic](../comparisons.html#n2.18)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- The affine dimension d′ is that of the support of p over the reals. The collision sum G counts meetings strictly after time zero in expectation.

## Scope

- The collision estimate allows drift. The exponential bound as stated forces each coordinate to have mean zero.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.ReferenceWalkExtensions.CollisionTwoSided

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.ReferenceWalkExtensions
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkCollisionProbability_two_sided_of_memLp : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (hL2 : ∀ b : Fin d.val,
    MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure),
  let s := stepDistributionSupportAffineDimension p
  let M := ∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ+,
    let a := Real.rpow (n : ℝ) (-(s : ℝ) / 2)
    let q := referenceWalkCollisionProbability p (n : ℕ)
    ENNReal.ofReal ((9 / (16 * (4 * Real.sqrt M + 1) ^ s)) * a) ≤ q ∧
      q ≤ ENNReal.ofReal (C * a)
)
```

## Related results

- [Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](../results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md) · Second moments and convergence
- [Theorem 2.8 · Transition bound in terms of affine dimension](../results/DirectedPolymer.referenceWalkTransitionProbability_upper.md) · Random walks and collisions
- [Theorem 2.22 · Kolmogorov’s maximal inequality for vectors](../results/DirectedPolymer.kolmogorov_maximal_inequality.md) · Random walks and collisions
- [Theorem 2.3 · Summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md) · Random walks and collisions
- [Theorem 2.19 · Gaussian upper bound for transition probabilities](../results/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.18] · `\cite[Theorem~2.18]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.18 in the bibliography](../bibliography.html?q=2.18)

- [Gregory F. Lawler, Vlada Limic · Theorem 2.3.9, equation (2.32) (LL10)](../bibliography.html#LL10-r3)

The lower bound comes from counting likely endpoints near the mean and applying Cauchy–Schwarz. The difference walk gives a comparison with the finite second moment local central limit theorem.

**Finite second moments of the difference walk** · Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · Book · [Cambridge chapter 2](https://doi.org/10.1017/CBO9780511750854.003) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Published version · §1.4, p. 11, and Theorem 2.3.9, (2.32), p. 41 · Authors’ copy · §1.4, PDF p. 17, Theorem 2.3.9, (2.32), PDF p. 39 · The numbering agrees. The first location gives the printed Cambridge pages.

Apply the local central limit theorem at zero to the difference walk on its own lattice. Its mean is zero even if the original walk has drift. The library also gives an explicit lower constant at every positive time. For a deterministic step the collision probability is one.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**G. F. Lawler and V. Limic**. Random Walk: A Modern Introduction. Cambridge edition, §§1.1–1.4, pp. 1–3, 7–8 and 11, Theorems 2.1.3 and 2.3.9, pp. 25 and 41, Propositions 2.4.4 and 2.4.6, pp. 54–56, Theorem 4.1.1, pp. 87–88, and §4.2, pp. 90–91. Passage checked. First returns start at time one. The Green function in (4.1) counts the initial visit too. For the simple walk, account for parity. For two independent walks, apply the recurrence criterion to their difference on the lattice generated by step differences. A deterministic step gives a separate trivial case.

- Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf) · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf) · [Passage](https://doi.org/10.1017/cbo9780511750854)

**S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon**. Time-uniform Chernoff bounds via nonnegative supermartingales. Probability Surveys 17 (2020) · Definition 1, p. 265, Lemma 1 (2.11)–(2.12), p. 270, Fact 1(a) and Lemma 3(c), p. 281, proof of Lemma 1, p. 298. Journal and arXiv v9 compared. Ville’s inequality bounds the chance that a nonnegative supermartingale ever reaches a given threshold. An exponential supermartingale yields the one-coordinate crossing bound. The two signs and d coordinates account for the prefactor 2d. At a fixed time a direct exponential estimate suffices. For a single bounded centered coordinate, use the bounded-increment estimate in Lemma 3(c). The distance between cells and the summation over offsets are separate steps.

- Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · [Time-uniform Chernoff bounds via nonnegative supermartingales](https://doi.org/10.1214/18-ps321) · [Probability Surveys 17 (2020), 257–317](https://doi.org/10.1214/18-ps321) · [arXiv 1808.03204v9](https://arxiv.org/pdf/1808.03204v9) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf) · [Passage](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf#page=14)

- Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · [Time-uniform Chernoff bounds via nonnegative supermartingales](https://doi.org/10.1214/18-ps321) · [Probability Surveys 17 (2020), 257–317](https://doi.org/10.1214/18-ps321) · [arXiv 1808.03204v9](https://arxiv.org/pdf/1808.03204v9) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf) · [Passage](https://arxiv.org/pdf/1808.03204v9#page=15)

## Proof idea

The second moment bound puts a fixed fraction of the mass in a cube about the mean. Count the possible endpoints there using the affine dimension and apply Cauchy–Schwarz to bound the sum of squared probabilities from below. The uniform transition estimate gives the upper bound.

## Lean implementation

Ahmed Bou-Rabee’s Lattice-Probability estimate for simple symmetric walk supplied the concentration and Cauchy–Schwarz idea. The library treats a general step distribution.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.json)
