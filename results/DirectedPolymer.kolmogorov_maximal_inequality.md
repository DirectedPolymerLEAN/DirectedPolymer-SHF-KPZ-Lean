# Theorem 2.22 · Kolmogorov’s maximal inequality for vectors

[Numbered index](../numbers.html#n2.22) · [DP, Theorem 2.22]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.kolmogorov_maximal_inequality
```

[Dependency map](../maps/DirectedPolymer.kolmogorov_maximal_inequality.html) · [Text](../maps/DirectedPolymer.kolmogorov_maximal_inequality.md) · [Data](../maps/DirectedPolymer.kolmogorov_maximal_inequality.json)

## Mathematical statement

**Assumptions**

For the displacement bounds take i < j. The walk distance is the largest absolute coordinate difference. The second moment controlling it uses the Euclidean norm.

For a finite sequence of independent centered square-integrable Euclidean vectors, the probability that some partial sum has Euclidean norm at least r > 0 is at most the sum of their second moments divided by r². Each second moment is the expected squared Euclidean norm. The vectors may have different laws.

## Comparison with the literature

**Different setting**

The cited maximal inequality is scalar. Here one first bounds the Euclidean norm of a vector sum. Coordinates of a single step may be dependent.

**Outstanding reference question**

- Compare with chapter 2 of the fifth Cambridge edition before using its page or theorem number.

[Compare by topic](../comparisons.html#n2.22)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For a statement about simple symmetric walk the increments choose uniformly among the nearest neighbours.

## Scope

- The simple symmetric step has squared Euclidean length one regardless of the dimension.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.WalkBounds.KolmogorovMaximal

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.WalkBounds
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem kolmogorov_maximal_inequality : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
  (hIndep : iIndepFun X P) (hL2 : ∀ i, MemLp (X i) 2 P)
  (hMean : ∀ i, (∫ η, X i η ∂P) = 0) (r : ℝ) (hr : 0 < r),
  P.real {η | ∃ k : ℕ, k ≤ n ∧
    r ≤ ‖∑ i : Fin n, if i.val < k then X i η else 0‖} ≤
    (∑ i : Fin n, ∫ η, ‖X i η‖ ^ 2 ∂P) / r ^ 2
)
```

## Related results

- [Theorem 2.20 · Exponential bound for the maximum displacement](../results/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.md) · Random walks and collisions
- [Theorem 2.28 · Exponential bound for displacement between two times](../results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md) · Random walks and collisions
- [Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · Random walks and collisions
- [Definition 2.21 · Half-open lattice cells](../results/DirectedPolymer.coarseLatticeCell.md) · Random walks and collisions
- [Theorem 2.23 · Tail bound for the maximum displacement of a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_maximal_displacement_le.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.22] · `\cite[Theorem~2.22]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.22 in the bibliography](../bibliography.html?q=2.22)

- [Rick Durrett · Theorem 2.5.5 (Dur19)](../bibliography.html#Dur19-r1)
- [A. Kolmogoroff · Satz I (Kol28)](../bibliography.html#Kol28-r1)

Kolmogoroff’s original proof and Durrett’s account concern scalar sums. The library uses the corresponding Euclidean estimate before comparing norms.

**Scalar proof and vector extension** · Rick Durrett · [Probability: Theory and Examples](https://doi.org/10.1017/9781108591034) · [Cambridge University Press, 5th edition (2019)](https://doi.org/10.1017/9781108591034) · [Passage checked in Author copy, version 5, 11 January 2019](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf)

§2.5, Theorem 2.5.5 and proof, p. 84, PDF p. 92 · The location refers to the author copy dated 11 January 2019. The published chapter remains to be compared.

Durrett presents Kolmogorov’s scalar inequality for independent centered variables of finite variance. The vector proof uses a stopped partial sum and the vanishing mean of its inner product with the next independent increment. The bound uses the sum of expected squared Euclidean norms.

**Original scalar maximal inequality** · A. Kolmogoroff · [Über die Summen durch den Zufall bestimmter unabhängiger Größen](https://doi.org/10.1007/BF01459098) · [Mathematische Annalen 99 (1928), 309–319](https://doi.org/10.1007/BF01459098) · [Article text](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0099/LOG_0019.pdf#page=2)

§§1–2, notation on pp. 309–310 and Satz I with proof on pp. 310–311

Kolmogoroff centers independent scalar variables and splits according to the first crossing. The library replaces products by Euclidean inner products. Independence is required between increments. Coordinates within one increment may be dependent.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**R. Durrett**. Probability: Theory and Examples. Author copy, version 5, 11 January 2019 · §2.5, Theorem 2.5.5 and proof, p. 84 (PDF p. 92). Author copy checked. Kolmogoroff’s Satz I and Durrett’s theorem concern independent centered scalar increments with finite variance. Splitting at the first crossing removes the mixed term in expectation. For vectors the mixed term is an inner product. Bounding the largest coordinate by the Euclidean norm avoids a factor for dimension. The one-step calculation for simple symmetric walk follows from symmetry and unit length.

- Rick Durrett · [Probability: Theory and Examples](https://doi.org/10.1017/9781108591034) · [Cambridge University Press, 5th edition (2019)](https://doi.org/10.1017/9781108591034) · [Author copy, version 5, 11 January 2019](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf) · [Passage](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=92)

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

## Proof idea

Stop the partial sum at its first crossing. In the expansion of the squared Euclidean norm, each cross term has mean zero. It pairs the current sum, set to zero if a crossing has occurred, with the next independent centered increment.

## Lean implementation

These proofs use the library’s walk estimates and Mathlib probability inequalities. The weighted threshold combines two library comparisons.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.kolmogorov_maximal_inequality.json)
