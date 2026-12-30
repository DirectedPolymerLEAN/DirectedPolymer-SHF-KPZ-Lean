# Theorem 2.25 · First and second moments of a simple symmetric step

[Numbered index](../numbers.html#n2.25) · [DP, Theorem 2.25]

Reader’s guide · Random walks and collisions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment
```

[Dependency map](../maps/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.html) · [Text](../maps/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md) · [Data](../maps/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.json)

## Mathematical statement

**Assumptions**

For the displacement bounds take i < j. The walk distance is the largest absolute coordinate difference. The second moment controlling it uses the Euclidean norm.

In every positive dimension, each coordinate of a simple symmetric step has mean zero and finite second moment. The sum of the coordinate second moments is one.

## Comparison with the literature

**Specialization**

For simple symmetric walk the sum of coordinate second moments is one, independently of dimension.

**Outstanding reference question**

- Compare with chapter 2 of the fifth Cambridge edition before using its page or theorem number.

[Compare by topic](../comparisons.html#n2.25)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For a statement about simple symmetric walk the increments choose uniformly among the nearest neighbours.

## Scope

- The simple symmetric step has squared Euclidean length one regardless of the dimension.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.WalkBounds
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem simpleSymmetricStepDistribution_mean_and_second_moment : (
∀ (d : ℕ+),
  let p := simpleSymmetricStepDistribution d
  (∀ b : Fin d.val, (∫ z, (z b : ℝ) ∂p.toMeasure) = 0) ∧
  (∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure) ∧
  (∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure) = 1
)
```

## Related results

- [Theorem 2.20 · Exponential bound for the maximum displacement](../results/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.md) · Random walks and collisions
- [Theorem 2.28 · Exponential bound for displacement between two times](../results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md) · Random walks and collisions
- [Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · Random walks and collisions
- [Theorem 2.24 · Tail bound for displacement between two times for a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_displacement_le.md) · Random walks and collisions
- [Theorem 2.26 · Tail bound for the maximum displacement of a simple symmetric walk](../results/DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.md) · Random walks and collisions

## Cite this result

[DP, Theorem 2.25] · `\cite[Theorem~2.25]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 2.25 in the bibliography](../bibliography.html?q=2.25)

- [Rick Durrett · §2.5, Theorem 2.5.5 and proof, p. 84, PDF p. 92 (Dur19)](../bibliography.html#Dur19-sa)

Symmetry and unit step length give the input to the simple symmetric walk estimates.

**Context for the later application** · Rick Durrett · [Probability: Theory and Examples](https://doi.org/10.1017/9781108591034) · [Cambridge University Press, 5th edition (2019)](https://doi.org/10.1017/9781108591034) · [Passage checked in Author copy, version 5, 11 January 2019](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf)

§2.5, Theorem 2.5.5 and proof, p. 84, PDF p. 92 · The location refers to the author copy dated 11 January 2019. The published chapter remains to be compared.

The scalar theorem gives context for the displacement estimates. The one-step calculation is elementary. Opposite steps have equal probability, each coordinate is bounded, and the squared Euclidean length is one.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**R. Durrett**. Probability: Theory and Examples. Author copy, version 5, 11 January 2019 · §2.5, Theorem 2.5.5 and proof, p. 84 (PDF p. 92). Author copy checked. Kolmogoroff’s Satz I and Durrett’s theorem concern independent centered scalar increments with finite variance. Splitting at the first crossing removes the mixed term in expectation. For vectors the mixed term is an inner product. Bounding the largest coordinate by the Euclidean norm avoids a factor for dimension. The one-step calculation for simple symmetric walk follows from symmetry and unit length.

- Rick Durrett · [Probability: Theory and Examples](https://doi.org/10.1017/9781108591034) · [Cambridge University Press, 5th edition (2019)](https://doi.org/10.1017/9781108591034) · [Author copy, version 5, 11 January 2019](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf) · [Passage](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=92)

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

## Proof idea

Pair each step with its negative for the mean. Every coordinate is bounded and exactly one coordinate of each step is nonzero, with square one.

## Lean implementation

These proofs use the library’s walk estimates and Mathlib probability inequalities. The weighted threshold combines two library comparisons.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/walks.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.json)
