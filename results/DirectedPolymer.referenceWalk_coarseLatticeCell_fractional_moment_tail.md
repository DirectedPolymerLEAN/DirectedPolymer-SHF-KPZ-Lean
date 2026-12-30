# Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells

[Numbered index](../numbers.html#n2.32) · [DP, Theorem 2.32]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail
```

[Dependency map](../maps/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.html) · [Text](../maps/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md) · [Data](../maps/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.json)

## Mathematical statement

**Assumptions**

Use i < j for displacements. A common parameter c means E[exp(tX)] ≤ exp(ct²/2) for every real t and every coordinate X. In the cell estimates the duration is at most the square of the side length.

Fix d, a common subgaussian parameter c > 0, θ > 0 and ε > 0. For each destination cell I_(u+y), take the supremum over starts in I_(u) of the probability of ending there at time n. Raise each supremum to the power θ. The sum over ‖y‖∞ ≥ R is at most ε for one positive integer R that works for every such step law, starting cell, side length ℓ and time 1 ≤ n ≤ ℓ².

## Comparison with the literature

**Uniformity · Different setting**

Lacoin treats simple walks in dimensions one and two. Here the cutoff works for every step law with the given subgaussian bound, every starting cell and width, and every permitted duration.

[Lacoin (2010) · equations (3.14) and (4.23)](https://doi.org/10.1007/s00220-009-0957-3)

Lacoin uses simple walks in dimensions one and two. Fix the dimension, subgaussian bound, power and tolerance. One cutoff then works for every such step law, starting cell, width and duration up to the square of the width. Maximize over starts separately for each destination before summing.

[Compare by topic](../comparisons.html#n2.32)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For a statement about simple symmetric walk the increments choose uniformly among the nearest neighbours.

## Scope

- In the tail over cells, take the supremum over starting sites separately for each destination cell before summing.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.WalkBounds.CellTail

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.WalkBounds
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalk_coarseLatticeCell_fractional_moment_tail : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c)
  (θ ε : ℝ) (hθ : 0 < θ) (hε : 0 < ε),
  ∃ R : ℕ, 0 < R ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2) (u : LatticeSite d),
      let μ := Measure.pi (fun _ : Fin (n.val - 0) => p.toMeasure)
      (∑' y : {y : LatticeSite d // (R : ℝ) ≤ ‖y‖},
        (⨆ x : ↥(coarseLatticeCell l u),
          μ {a | pathPosition 0 n.val x.val a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈
            coarseLatticeCell l (u + y.val)}) ^ θ) ≤ ENNReal.ofReal ε
)
```

## Related results

- [Theorem 2.19 · Gaussian upper bound for transition probabilities](../results/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md) · Random walks and collisions
- [Definition 2.21 · Half-open lattice cells](../results/DirectedPolymer.coarseLatticeCell.md) · Random walks and collisions
- [Theorem 7.6 · Weighted block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md) · Changes of measure and coarse graining
- [Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.32] · `\cite[Theorem~2.32]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For the uniform cutoff in the sum over distant cells we use [DP, Theorem 2.32]. Compare the simple walk estimates in Lacoin (2010, equations (3.14) and (4.23)).

~~~tex
For the uniform cutoff in the sum over distant cells we use~\cite[Theorem~2.32]{DirectedPolymer010}. Compare the simple walk estimates in Lacoin~\cite[equations (3.14) and (4.23)]{Lacoin2010}.
~~~

[Paper and library BibTeX](../citations/theorem-2.32.bib)

## Mathematical sources

[Find Theorem 2.32 in the bibliography](../bibliography.html?q=2.32)

- [Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · Definition 1 (2.1), p. 265, (2.12), p. 270, and Fact 1(a), p. 281 (HRMS20)](../bibliography.html#HRMS20-sb)
- [Hubert Lacoin · (3.14), p. 480, and (4.23), p. 486 (Lac10)](../bibliography.html#Lac10-sb)

Taking the supremum before summation requires a bound uniform over the starting cell. The tail comparison gives a cutoff independent of the side length and duration.

**Input to the summable tail estimate** · Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · [Time-uniform Chernoff bounds via nonnegative supermartingales](https://doi.org/10.1214/18-ps321) · [Probability Surveys 17 (2020), 257–317](https://doi.org/10.1214/18-ps321) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf) · [arXiv 1808.03204v9](https://arxiv.org/pdf/1808.03204v9)

Published version · Definition 1 (2.1), p. 265, (2.12), p. 270, and Fact 1(a), p. 281 · arXiv 1808.03204v9 · Definition 1 (2.1), (2.12) and Fact 1(a), internal pp. 8, 14 and 24, PDF pp. 9, 15 and 25 · The journal appeared in 2020. The second location refers to the later arXiv v9. The relevant statements agree. PDF page numbers in v9 are one higher than its internal numbers.

The exponential estimate controls a single displacement. The library takes the supremum over starting sites in a cell, raises it to any fixed positive power and sums a common summable bound. The cutoff is uniform over the step laws with the specified parameter, starting cells, side lengths and allowed durations.

**Application to distant cells** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · (3.14), p. 480, and (4.23), p. 486 · arXiv 0901.0699v3 · (3.14), p. 10, and (4.23), p. 15 · The relevant equation numbers agree. Page references differ.

Take the supremum over starts separately for each destination before taking the power and summing. Lacoin uses simple walk in dimensions one and two. The library chooses one cutoff for fixed dimension, subgaussian bound, power and tolerance, uniformly over the step law, starting cell, width and permitted duration.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

**S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon**. Time-uniform Chernoff bounds via nonnegative supermartingales. Probability Surveys 17 (2020) · Definition 1, p. 265, Lemma 1 (2.11)–(2.12), p. 270, Fact 1(a) and Lemma 3(c), p. 281, proof of Lemma 1, p. 298. Journal and arXiv v9 compared. Ville’s inequality bounds the chance that a nonnegative supermartingale ever reaches a given threshold. An exponential supermartingale yields the one-coordinate crossing bound. The two signs and d coordinates account for the prefactor 2d. At a fixed time a direct exponential estimate suffices. For a single bounded centered coordinate, use the bounded-increment estimate in Lemma 3(c). The distance between cells and the summation over offsets are separate steps.

- Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · [Time-uniform Chernoff bounds via nonnegative supermartingales](https://doi.org/10.1214/18-ps321) · [Probability Surveys 17 (2020), 257–317](https://doi.org/10.1214/18-ps321) · [arXiv 1808.03204v9](https://arxiv.org/pdf/1808.03204v9) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf) · [Passage](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf#page=14)

- Steven R. Howard, Aaditya Ramdas, Jon McAuliffe, Jasjeet Sekhon · [Time-uniform Chernoff bounds via nonnegative supermartingales](https://doi.org/10.1214/18-ps321) · [Probability Surveys 17 (2020), 257–317](https://doi.org/10.1214/18-ps321) · [arXiv 1808.03204v9](https://arxiv.org/pdf/1808.03204v9) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/PS/ps/include/PS-2018-321+id1445.pdf) · [Passage](https://arxiv.org/pdf/1808.03204v9#page=15)

## Proof idea

The exponential estimate for one destination cell is uniform over all sites in the starting cell. For sufficiently large ‖y‖∞, raising this bound to the power θ gives at most (1 + ‖y‖∞)^(−(d + 2)). This bound is summable over the lattice. Choose the cutoff so that the remaining sum is at most ε.

## Lean implementation

These proofs use the library’s walk estimates and Mathlib probability inequalities. The weighted threshold combines two library comparisons.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.json)
