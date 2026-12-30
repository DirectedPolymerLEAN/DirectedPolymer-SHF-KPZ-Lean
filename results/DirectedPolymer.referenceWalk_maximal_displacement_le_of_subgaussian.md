# Theorem 2.20 · Exponential bound for the maximum displacement

[Numbered index](../numbers.html#n2.20) · [DP, Theorem 2.20]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.ReferenceWalkExtensions
#check DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian
```

[Dependency map](../maps/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.html) · [Text](../maps/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.md) · [Data](../maps/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.json)

## Mathematical statement

**Assumptions**

For the two-sided meeting estimate use finite coordinate second moments. For the exponential estimates require E[exp(tX)] ≤ exp(ct²/2) for each step coordinate X and all real t, with c > 0. Use i < j for a time interval.

Distance between two sites means the largest absolute difference between their corresponding coordinates. Suppose every step coordinate satisfies the same subgaussian bound with c > 0. For any r ≥ 0 the probability that the distance from Sᵢ reaches or exceeds r at any time from i through j is at most 2d exp(−r²/(2c(j − i))). The prefactor is independent of the interval length.

## Comparison with the literature

**Related argument**

Exponential bounds for the increments give a fixed-time estimate. Controlling a maximum over time additionally uses the martingale argument.

[Compare by topic](../comparisons.html#n2.20)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For a statement about simple symmetric walk the increments choose uniformly among the nearest neighbours.

## Scope

- The collision estimate allows drift. The exponential bound as stated forces each coordinate to have mean zero.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.ReferenceWalkExtensions.MaximalDisplacement

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.ReferenceWalkExtensions
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalk_maximal_displacement_le_of_subgaussian : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (c : ℝ≥0) (hc : 0 < c)
  (hSub : ∀ b : Fin d.val,
    HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (r : ℝ) (hr : 0 ≤ r),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  μ.real {a | ∃ k : Set.Icc m n, i.val ≤ k.val ∧ k.val ≤ j.val ∧
    r ≤ ‖pathPosition m n x a k - pathPosition m n x a i‖} ≤
    2 * (d.val : ℝ) *
      Real.exp (-(r ^ 2) / (2 * (c : ℝ) * ((j.val - i.val : ℕ) : ℝ)))
)
```

## Related results

- [Theorem 2.8 · Transition bound in terms of affine dimension](../results/DirectedPolymer.referenceWalkTransitionProbability_upper.md) · Random walks and collisions
- [Theorem 2.22 · Kolmogorov’s maximal inequality for vectors](../results/DirectedPolymer.kolmogorov_maximal_inequality.md) · Random walks and collisions
- [Theorem 2.3 · Summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md) · Random walks and collisions
- [Theorem 2.19 · Gaussian upper bound for transition probabilities](../results/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.20] · `\cite[Theorem~2.20]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.20 in the bibliography](../bibliography.html?q=2.20)

- [Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · Lemma 1, equation (2.11) (HRMS20)](../bibliography.html#HRMS20-r1)
- [Jean Ville · Theorem 1, equation (15) (Vil39)](../bibliography.html#Vil39-r1)

Ville gives the discrete martingale inequality. Howard and coauthors present the supermartingale version and the exponential argument. The proof here is a direct finite-time calculation.

**Exponential maximal inequality** · Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · [Time-uniform Chernoff bounds via nonnegative supermartingales](https://doi.org/10.1214/18-ps321) · [Probability Surveys 17 (2020), 257–317](https://doi.org/10.1214/18-ps321) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf) · [arXiv 1808.03204v9](https://arxiv.org/pdf/1808.03204v9)

Published version · Definition 1 (2.1), p. 265, Lemma 1 (2.11)–(2.12), p. 270, and §6.1 (6.1), p. 298 · arXiv 1808.03204v9 · Definition 1 (2.1), Lemma 1 (2.11)–(2.12) and §6.1 (6.1), internal pp. 8, 14 and 44, PDF pp. 9, 15 and 45 · The journal appeared in 2020. The second location refers to the later arXiv v9. The relevant statements agree. PDF page numbers in v9 are one higher than its internal numbers.

Apply the nonnegative supermartingale bound separately to each sign of each coordinate over the chosen interval. Optimize using the interval length. The library proves the finite-time estimate by stopping the exponential process at the first crossing.

**Discrete martingale inequality** · Jean Ville · [Étude critique de la notion de collectif](https://www.numdam.org/item/THESE_1939__218__1_0/) · [Thèse, Faculté des sciences de Paris, Gauthier-Villars (1939)](https://www.numdam.org/item/THESE_1939__218__1_0/) · Doctoral thesis · [Thesis scan](https://www.numdam.org/issue/THESE_1939__218__1_0.pdf#page=86)

Definition 1 (14), p. 83, and Theorem 1 (15) with proof, pp. 84–85

Ville treats a nonnegative discrete martingale starting at one and a threshold greater than one. Howard and coauthors give the supermartingale form used for the comparison.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**G. F. Lawler and V. Limic**. Random Walk: A Modern Introduction. Cambridge edition, §§1.1–1.4, pp. 1–3, 7–8 and 11, Theorems 2.1.3 and 2.3.9, pp. 25 and 41, Propositions 2.4.4 and 2.4.6, pp. 54–56, Theorem 4.1.1, pp. 87–88, and §4.2, pp. 90–91. Passage checked. First returns start at time one. The Green function in (4.1) counts the initial visit too. For the simple walk, account for parity. For two independent walks, apply the recurrence criterion to their difference on the lattice generated by step differences. A deterministic step gives a separate trivial case.

- Gregory F. Lawler, Vlada Limic · [Random Walk: A Modern Introduction](https://doi.org/10.1017/cbo9780511750854) · [Cambridge Studies in Advanced Mathematics 123, Cambridge University Press (2010)](https://doi.org/10.1017/cbo9780511750854) · [Authors’ copy](https://www.math.uchicago.edu/~lawler/srwbook.pdf) · [Cambridge excerpt](https://assets.cambridge.org/97805215/19182/excerpt/9780521519182_excerpt.pdf) · [Passage](https://doi.org/10.1017/cbo9780511750854)

**S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon**. Time-uniform Chernoff bounds via nonnegative supermartingales. Probability Surveys 17 (2020) · Definition 1, p. 265, Lemma 1 (2.11)–(2.12), p. 270, Fact 1(a) and Lemma 3(c), p. 281, proof of Lemma 1, p. 298. Journal and arXiv v9 compared. Ville’s inequality bounds the chance that a nonnegative supermartingale ever reaches a given threshold. An exponential supermartingale yields the one-coordinate crossing bound. The two signs and d coordinates account for the prefactor 2d. At a fixed time a direct exponential estimate suffices. For a single bounded centered coordinate, use the bounded-increment estimate in Lemma 3(c). The distance between cells and the summation over offsets are separate steps.

- Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · [Time-uniform Chernoff bounds via nonnegative supermartingales](https://doi.org/10.1214/18-ps321) · [Probability Surveys 17 (2020), 257–317](https://doi.org/10.1214/18-ps321) · [arXiv 1808.03204v9](https://arxiv.org/pdf/1808.03204v9) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf) · [Passage](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf#page=14)

- Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · [Time-uniform Chernoff bounds via nonnegative supermartingales](https://doi.org/10.1214/18-ps321) · [Probability Surveys 17 (2020), 257–317](https://doi.org/10.1214/18-ps321) · [arXiv 1808.03204v9](https://arxiv.org/pdf/1808.03204v9) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf) · [Passage](https://arxiv.org/pdf/1808.03204v9#page=15)

## Proof idea

Fix a coordinate and a sign. Let Xₖ be the signed displacement in that coordinate over the first k steps after time i. For r > 0 and t > 0, stop exp(tXₖ − ct²k/2) when Xₖ first reaches or exceeds r, or after j − i steps if there is no crossing. Independence and the subgaussian bound keep the expectation at most one. Choose t = r/(c(j − i)) and sum the crossing bounds over both signs and all coordinates. At r = 0 the bound is immediate.

## Lean implementation

These proofs use the library’s walk estimates and Mathlib probability inequalities. The weighted threshold combines two library comparisons.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.json)
