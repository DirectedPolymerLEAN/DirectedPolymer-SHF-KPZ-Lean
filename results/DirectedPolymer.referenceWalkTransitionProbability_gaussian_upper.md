# Theorem 2.19 · Gaussian upper bound for transition probabilities

[Numbered index](../numbers.html#n2.19) · [DP, Theorem 2.19]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.ReferenceWalkExtensions
#check DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper
```

[Dependency map](../maps/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.html) · [Text](../maps/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md) · [Data](../maps/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.json)

## Mathematical statement

**Assumptions**

For the two-sided meeting estimate use finite coordinate second moments. For the exponential estimates require E[exp(tX)] ≤ exp(ct²/2) for each step coordinate X and all real t, with c > 0. Use i < j for a time interval.

Fix the step law. One constant C > 0 works for every admissible subgaussian parameter c > 0, every duration t = n − m > 0 and all sites x,y. The probability of going from x to y in t steps is at most C t^(−d′/2) exp(−‖y − x‖∞²/(4ct)), where d′ is the affine dimension of the step support.

## Comparison with the literature

**Related argument**

Split the time interval in two and combine a displacement estimate on one part with a pointwise transition bound on the other.

[Compare by topic](../comparisons.html#n2.19)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For a statement about simple symmetric walk the increments choose uniformly among the nearest neighbours.

## Scope

- The collision estimate allows drift. The exponential bound as stated forces each coordinate to have mean zero.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.ReferenceWalkExtensions.GaussianUpper

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.ReferenceWalkExtensions
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkTransitionProbability_gaussian_upper : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  ∃ C : ℝ, 0 < C ∧
    ∀ (c : ℝ≥0) (hc : 0 < c)
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (m n : ℕ) (hmn : m < n) (x y : LatticeSite d),
      let t : ℝ := ((n - m : ℕ) : ℝ)
      let s := stepDistributionSupportAffineDimension p
      referenceWalkTransitionProbability p m n hmn.le x y ≤
        ENNReal.ofReal (C * Real.rpow t (-(s : ℝ) / 2) *
          Real.exp (-(‖y - x‖ ^ 2) / (4 * (c : ℝ) * t)))
)
```

## Related results

- [Theorem 2.8 · Transition bound in terms of affine dimension](../results/DirectedPolymer.referenceWalkTransitionProbability_upper.md) · Random walks and collisions
- [Theorem 2.22 · Kolmogorov’s maximal inequality for vectors](../results/DirectedPolymer.kolmogorov_maximal_inequality.md) · Random walks and collisions
- [Theorem 2.3 · Summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md) · Random walks and collisions
- [Theorem 2.18 · Two-sided bounds on the probability of meeting at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md) · Random walks and collisions
- [Theorem 2.20 · Exponential bound for the maximum displacement](../results/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.19] · `\cite[Theorem~2.19]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.19 in the bibliography](../bibliography.html?q=2.19)

- [Gregory F. Lawler, Vlada Limic · Propositions 2.4.4 and 2.4.6 (LL10)](../bibliography.html#LL10-r4)

Split the duration into two nearly equal parts. A long displacement forces one part to have a large displacement. Apply a tail estimate to that part and a pointwise bound to the other.

**Splitting the walk to bound a transition probability** · Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · Book · [Cambridge chapter 2](https://doi.org/10.1017/CBO9780511750854.003) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Published version · Proposition 2.4.4, p. 54, and Proposition 2.4.6 and its proof, pp. 55–56 · Authors’ copy · Propositions 2.4.4 and 2.4.6, PDF pp. 49–50 · The comparison uses the first bound and the splitting argument. The power bound (2.52) is a separate consequence.

The book splits a walk into two blocks and combines a pointwise bound with a tail bound. The library uses coordinate subgaussian estimates, the supremum norm and the affine dimension. For a fixed law the prefactor is uniform over all admissible positive subgaussian parameters.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**G. F. Lawler and V. Limic**. Random Walk: A Modern Introduction. Cambridge edition, §§1.1–1.4, pp. 1–3, 7–8 and 11, Theorems 2.1.3 and 2.3.9, pp. 25 and 41, Propositions 2.4.4 and 2.4.6, pp. 54–56, Theorem 4.1.1, pp. 87–88, and §4.2, pp. 90–91. Passage checked. First returns start at time one. The Green function in (4.1) counts the initial visit too. For the simple walk, account for parity. For two independent walks, apply the recurrence criterion to their difference on the lattice generated by step differences. A deterministic step gives a separate trivial case.

- Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf) · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf) · [Passage](https://doi.org/10.1017/cbo9780511750854)

**S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon**. Time-uniform Chernoff bounds via nonnegative supermartingales. Probability Surveys 17 (2020) · Definition 1, p. 265, Lemma 1 (2.11)–(2.12), p. 270, Fact 1(a) and Lemma 3(c), p. 281, proof of Lemma 1, p. 298. Journal and arXiv v9 compared. Ville’s inequality bounds the chance that a nonnegative supermartingale ever reaches a given threshold. An exponential supermartingale yields the one-coordinate crossing bound. The two signs and d coordinates account for the prefactor 2d. At a fixed time a direct exponential estimate suffices. For a single bounded centered coordinate, use the bounded-increment estimate in Lemma 3(c). The distance between cells and the summation over offsets are separate steps.

- Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · [Time-uniform Chernoff bounds via nonnegative supermartingales](https://doi.org/10.1214/18-ps321) · [Probability Surveys 17 (2020), 257–317](https://doi.org/10.1214/18-ps321) · [arXiv 1808.03204v9](https://arxiv.org/pdf/1808.03204v9) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf) · [Passage](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf#page=14)

- Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · [Time-uniform Chernoff bounds via nonnegative supermartingales](https://doi.org/10.1214/18-ps321) · [Probability Surveys 17 (2020), 257–317](https://doi.org/10.1214/18-ps321) · [arXiv 1808.03204v9](https://arxiv.org/pdf/1808.03204v9) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf) · [Passage](https://arxiv.org/pdf/1808.03204v9#page=15)

## Proof idea

Split the walk into two parts of nearly equal duration. Choose displacement thresholds proportional to the square roots of the two durations, with sum at most the required displacement in the maximum norm. At least one part reaches its threshold. Use a subgaussian tail bound for that part and the uniform point probability bound for the other. Treat a single step separately.

## Lean implementation

These proofs use the library’s walk estimates and Mathlib probability inequalities. The weighted threshold combines two library comparisons.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.json)
