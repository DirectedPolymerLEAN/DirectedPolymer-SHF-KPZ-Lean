# Theorem 2.23 · Tail bound for the maximum displacement of a centered walk with finite step variance

[Numbered index](../numbers.html#n2.23) · [DP, Theorem 2.23]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_maximal_displacement_le
```

[Dependency map](../maps/DirectedPolymer.referenceWalk_maximal_displacement_le.html) · [Text](../maps/DirectedPolymer.referenceWalk_maximal_displacement_le.md) · [Data](../maps/DirectedPolymer.referenceWalk_maximal_displacement_le.json)

## Mathematical statement

**Assumptions**

For the displacement bounds take i < j. The walk distance is the largest absolute coordinate difference. The second moment controlling it uses the Euclidean norm.

For centered steps with finite second moments, let M be the expected squared Euclidean length of one step. For C > 0 the probability that the maximum distance from Sᵢ over times i through j is at least C√(j − i) is at most M/C². Distance here uses the largest absolute coordinate.

## Comparison with the literature

**Different setting**

The cited maximal inequality is scalar. Here one first bounds the Euclidean norm of a vector sum. Coordinates of a single step may be dependent.

**Outstanding reference question**

- Compare with chapter 2 of the fifth Cambridge edition before using its page or theorem number.

[Compare by topic](../comparisons.html#n2.23)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For a statement about simple symmetric walk the increments choose uniformly among the nearest neighbours.

## Scope

- The simple symmetric step has squared Euclidean length one regardless of the dimension.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.WalkBounds.MaximalDisplacement

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.WalkBounds
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalk_maximal_displacement_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (hMean : ∀ b : Fin d.val, (∫ z, (z b : ℝ) ∂p.toMeasure) = 0)
  (hL2 : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (C : ℝ) (hC : 0 < C),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  μ.real {a | ∃ k : Set.Icc m n, i.val ≤ k.val ∧ k.val ≤ j.val ∧
    C * Real.sqrt ((j.val - i.val : ℕ) : ℝ) ≤
      ‖pathPosition m n x a k - pathPosition m n x a i‖} ≤
    (∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure) / C ^ 2
)
```

## Related results

- [Theorem 2.20 · Exponential bound for the maximum displacement](../results/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.md) · Random walks and collisions
- [Theorem 2.28 · Exponential bound for displacement between two times](../results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md) · Random walks and collisions
- [Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · Random walks and collisions
- [Theorem 2.22 · Kolmogorov’s maximal inequality for vectors](../results/DirectedPolymer.kolmogorov_maximal_inequality.md) · Random walks and collisions
- [Theorem 2.24 · Tail bound for displacement between two times for a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_displacement_le.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.23] · `\cite[Theorem~2.23]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.23 in the bibliography](../bibliography.html?q=2.23)

- [Rick Durrett · Theorem 2.5.5 (Dur19)](../bibliography.html#Dur19-r1)

The walk has independent increments. Each step can have dependent coordinates. Comparing norms after using the vector inequality avoids an extra factor for dimension.

**Application to a walk** · Rick Durrett · [Probability: Theory and Examples](https://doi.org/10.1017/9781108591034) · [Cambridge University Press, 5th edition (2019)](https://doi.org/10.1017/9781108591034) · [Passage checked in Author copy, version 5, 11 January 2019](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf)

§2.5, Theorem 2.5.5 and proof, p. 84, PDF p. 92 · The location refers to the author copy dated 11 January 2019. The published chapter remains to be compared.

The scalar inequality supplies the proof pattern. Apply the vector bound on the chosen time interval, then bound the maximum coordinate by the Euclidean norm. The second moment is that of the entire step.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**R. Durrett**. Probability: Theory and Examples. Author copy, version 5, 11 January 2019 · §2.5, Theorem 2.5.5 and proof, p. 84 (PDF p. 92). Author copy checked. Kolmogoroff’s Satz I and Durrett’s theorem concern independent centered scalar increments with finite variance. Splitting at the first crossing removes the mixed term in expectation. For vectors the mixed term is an inner product. Bounding the largest coordinate by the Euclidean norm avoids a factor for dimension. The one-step calculation for simple symmetric walk follows from symmetry and unit length.

- Rick Durrett · [Probability: Theory and Examples](https://doi.org/10.1017/9781108591034) · [Cambridge University Press, 5th edition (2019)](https://doi.org/10.1017/9781108591034) · [Author copy, version 5, 11 January 2019](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf) · [Passage](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=92)

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

## Proof idea

Use the vector maximal inequality for the steps in the interval. The largest absolute coordinate is bounded by the Euclidean norm. The duration in the sum of second moments cancels the duration in the squared threshold.

## Lean implementation

These proofs use the library’s walk estimates and Mathlib probability inequalities. The weighted threshold combines two library comparisons.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalk_maximal_displacement_le.json)
