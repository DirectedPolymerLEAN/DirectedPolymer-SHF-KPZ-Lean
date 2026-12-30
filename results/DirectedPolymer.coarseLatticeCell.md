# Definition 2.21 · Half-open lattice cells

[Numbered index](../numbers.html#n2.21) · [DP, Definition 2.21]

Reader’s guide · Random walks and collisions · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.coarseLatticeCell
```

[Dependency map](../maps/DirectedPolymer.coarseLatticeCell.html) · [Text](../maps/DirectedPolymer.coarseLatticeCell.md) · [Data](../maps/DirectedPolymer.coarseLatticeCell.json)

## Mathematical statement

**Assumptions**

For the displacement bounds take i < j. The walk distance is the largest absolute coordinate difference. The second moment controlling it uses the Euclidean norm.

For an integer side length ℓ ≥ 1 and lattice label y, the cell I_(y) consists of the sites x satisfying ℓy_(b) ≤ x_(b) < ℓ(y_(b) + 1) in every coordinate b. The lower face is included and the upper face is excluded.

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For a statement about simple symmetric walk the increments choose uniformly among the nearest neighbours.

## Scope

- The simple symmetric step has squared Euclidean length one regardless of the dimension.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.ReferenceWalk.CoarseLatticeCell

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.WalkBounds
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
def coarseLatticeCell {d : ℕ+} (l : ℕ+) (y : LatticeSite d) :
    Set (LatticeSite d) :=
  {x | ∀ j : Fin d.val, (l.val : ℤ) * y j ≤ x j ∧
    x j < (l.val : ℤ) * (y j + 1)}
```

## Related results

- [Theorem 2.20 · Exponential bound for the maximum displacement](../results/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.md) · Random walks and collisions
- [Theorem 2.28 · Exponential bound for displacement between two times](../results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md) · Random walks and collisions
- [Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · Random walks and collisions
- [Theorem 2.22 · Kolmogorov’s maximal inequality for vectors](../results/DirectedPolymer.kolmogorov_maximal_inequality.md) · Random walks and collisions

## Cite this result

[DP, Definition 2.21] · `\cite[Definition~2.21]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 2.21 in the bibliography](../bibliography.html?q=2.21)

- [Hubert Lacoin · §3 before (3.1), p. 478, and §4 before (4.1), p. 482 (Lac10)](../bibliography.html#Lac10-sa)
- [Path Overlap submission · Proof of Proposition 1.1 after (A.7), p. 30 (MS)](../bibliography.html#ms-ref-2-21)

The half-open intervals in each coordinate assign every lattice site to exactly one cell. The width is a positive integer independent of the dimension.

Li, Sun, Wei and Zhang, submission copy, Proof of Proposition 1.1 after (A.7), p. 30. The paper refers to a separate change-of-measure argument. The half-open cells used in its formalization are an auxiliary convention of the library.

**Cell convention** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · §3 before (3.1), p. 478, and §4 before (4.1), p. 482 · arXiv 0901.0699v3 · §3 before (3.1), p. 7, and §4 before (4.1), p. 12 · Both versions use a square block duration.

The intervals have width equal to the square root of the block duration. On the lattice the last integer allowed in each coordinate is one below the excluded upper boundary. The library permits any positive integer side length in any positive dimension.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**R. Durrett**. Probability: Theory and Examples. Author copy, version 5, 11 January 2019 · §2.5, Theorem 2.5.5 and proof, p. 84 (PDF p. 92). Author copy checked. Kolmogoroff’s Satz I and Durrett’s theorem concern independent centered scalar increments with finite variance. Splitting at the first crossing removes the mixed term in expectation. For vectors the mixed term is an inner product. Bounding the largest coordinate by the Euclidean norm avoids a factor for dimension. The one-step calculation for simple symmetric walk follows from symmetry and unit length.

- Rick Durrett · [Probability: Theory and Examples](https://doi.org/10.1017/9781108591034) · [Cambridge University Press, 5th edition (2019)](https://doi.org/10.1017/9781108591034) · [Author copy, version 5, 11 January 2019](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf) · [Passage](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=92)

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

## Lean implementation

These proofs use the library’s walk estimates and Mathlib probability inequalities. The weighted threshold combines two library comparisons.

Axioms reported for this declaration and its dependencies — none reported.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.coarseLatticeCell.json)
