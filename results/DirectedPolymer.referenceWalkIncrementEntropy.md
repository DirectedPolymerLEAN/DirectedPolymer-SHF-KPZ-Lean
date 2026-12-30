# Definition 10.10 · Entropy of the increment distribution

[Numbered index](../numbers.html#n10.10) · [DP, Definition 10.10]

Reader’s guide · Collision and entropy criteria · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.EntropyCriteria.A3
#check DirectedPolymer.referenceWalkIncrementEntropy
```

[Dependency map](../maps/DirectedPolymer.referenceWalkIncrementEntropy.html) · [Text](../maps/DirectedPolymer.referenceWalkIncrementEntropy.md) · [Data](../maps/DirectedPolymer.referenceWalkIncrementEntropy.json)

## Mathematical statement

**Assumptions**

Use a probability mass function on the lattice.

The increment entropy is the expectation of the negative logarithm of a step probability.

## Setting and notation

- The sum ranges over lattice increments.

## Scope

- A zero step probability contributes zero to entropy. Entropy can be infinite.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.EntropyCriteria.ReferenceWalkIncrementEntropy

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.EntropyCriteria.A3
import DirectedPolymer.Frozen.EntropyCriteria.B4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def referenceWalkIncrementEntropy {d : ℕ+}
    (p : PMF (LatticeSite d)) : ℝ≥0∞ :=
  ∑' z : LatticeSite d, ENNReal.ofReal (Real.negMulLog (p z).toReal)
```

## Related results

- [Definition 10.9 · Disorder mass at its essential supremum](../results/DirectedPolymer.disorderMassAtEssentialSupremum.md) · Collision and entropy criteria
- [Theorem 10.11 · Strong disorder and divergence in probability of Wₙ under size bias](../results/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md) · Collision and entropy criteria
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria

## Cite this result

[DP, Definition 10.10] · `\cite[Definition~10.10]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 10.10 in the bibliography](../bibliography.html?q=10.10)

- [Francis Comets · Proposition 5.1 (Com07)](../bibliography.html#Com07-r1)
- [Roberto Viveros · Theorem 1.2 and Proposition 3.2 (Viv23)](../bibliography.html#Viv23-r1)

The step entropy uses every step with positive probability, including a possible step of length zero. Its value may be infinite.

**Convention** · Roberto Viveros · [Directed polymer for very heavy tailed random walks](https://doi.org/10.1214/22-aap1821) · [The Annals of Applied Probability 33(1) (2023), 490–506](https://doi.org/10.1214/22-aap1821) · Published text · [arXiv 2003.14280v1](https://arxiv.org/pdf/2003.14280v1)

Published version · Theorem 1.2, (13), p. 493, and (60) and (65), p. 500 · arXiv 2003.14280v1 · Theorem 1.2, (1.13), p. 4, and (3.16), p. 12 · Both editions use the full step law for the theorem and for the expectation. The intermediate sum in (60), formerly (3.10), runs only over positive integers.

The entropy sums over all integers, including negative jumps and holding steps. Use (13) and (65) for the full distribution.

**Entropy convention** · Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [Passage checked in arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1)

pp. 5 and 14–15 · (2.4), Proposition 5.1 (5.24) and the following discussion · Use the numbering of arXiv math/0603390v1 only. The published passage remains to be checked.

Sum over the entire increment distribution, including a possible holding step. Comets works with finite entropy. The library assigns zero to a zero-probability term and permits infinite total entropy.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Viveros · Comets · Lacoin**. Entropy, size bias and strong disorder. Viveros, Theorem 1.2, (13), p. 493, and Lemma 3.1, p. 499 · math/0603390v1, Proposition 5.1 (5.24) and proof, pp. 14–16 · Lacoin, journal, Propositions 4.1–4.2, pp. 11–12. Comparison from the recorded source review. Viveros uses the full step law in (13) and (65), including negative jumps and holding steps. Comets proves negative normalized free energy under the strict entropy inequality in the stable domain of attraction with all exponential moments. The library obtains strong disorder using relative entropy at the chosen parameter. The relative entropy may be infinite. The published size-biased criterion assumes an almost sure limit, which the polymer martingale has.

- Roberto Viveros · [Directed polymer for very heavy tailed random walks](https://doi.org/10.1214/22-aap1821) · [The Annals of Applied Probability 33(1) (2023), 490–506](https://doi.org/10.1214/22-aap1821) · [arXiv 2003.14280v1](https://arxiv.org/pdf/2003.14280v1) · [Passage](https://doi.org/10.1214/22-aap1821)

- Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1) · [Passage](https://arxiv.org/pdf/math/0603390v1#page=14)

- Hubert Lacoin · [Existence of an intermediate phase for oriented percolation](https://doi.org/10.1214/ejp.v17-1761) · [Electronic Journal of Probability 17 (2012), paper 41, 1–17](https://doi.org/10.1214/ejp.v17-1761) · [arXiv 1201.4552v3](https://arxiv.org/pdf/1201.4552v3) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1761/1761-10188-1-PB.pdf) · [Passage](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1761/1761-10188-1-PB.pdf#page=11)

## Lean implementation

The library uses its size-biased environment law and a spine coupling. The entropy definition uses Mathlib’s negative x log x function.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/phases-more.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkIncrementEntropy.json)
