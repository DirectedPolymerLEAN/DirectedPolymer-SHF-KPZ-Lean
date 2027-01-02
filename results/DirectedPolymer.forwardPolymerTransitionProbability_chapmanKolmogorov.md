# Theorem 1.38 · Composition of forward polymer transitions

[Numbered index](../numbers.html#n1.38) · [DP, Theorem 1.38]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov
```

[Dependency map](../maps/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.html) · [Text](../maps/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md) · [Data](../maps/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.json)

## Mathematical statement

**Assumptions**

Ordered times and positive weights. The relevant path or bridge law must have positive finite mass. Condition only on events of positive probability.

For s ≤ t ≤ u ≤ N, sum the products of the transition probabilities from s to t and from t to u over the intermediate site. This equals the direct transition probability from s to u with the original endpoint condition. A site where the second law is undefined has zero probability of being reached.

## Comparison with the literature

**Different setting**

The forward transition retains the step probability as well as the ratio of partition functions in the comparison with Comets and Yoshida.

[Compare by topic](../comparisons.html#n1.38)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- The increment law need not be symmetric. For a backward transition keep the original forward direction of the step probability.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PolymerAndWalkIdentities.B6

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem forwardPolymerTransitionProbability_chapmanKolmogorov : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (s u N : ℕ) (hsu : s ≤ u) (huN : u ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v)
    (hf : partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v ≠ ∞)
    (t : ℕ) (hst : s ≤ t) (htu : t ≤ u) (z : LatticeSite d),
  forwardPolymerTransitionProbability p w s u N hsu huN x v hp hf z =
    ∑' y : LatticeSite d,
      if h : 0 < partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v ∧
             partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v ≠ ∞ then
        forwardPolymerTransitionProbability p w s t N hst (htu.trans huN) x v hp hf y *
        forwardPolymerTransitionProbability p w t u N htu huN y v h.1 h.2 z
      else 0
)
```

## Related results

- [Theorem 1.20 · Concatenation with fixed endpoints](../results/DirectedPolymer.pointToPointPartitionFunction_concatenation.md) · Paths and partition functions
- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Theorem 6.18 · Bridge law of a segment given the exterior](../results/DirectedPolymer.pathSegmentIncrements_given_exterior.md) · Visits and overlap
- [Theorem 1.37 · One-step backward polymer transition](../results/DirectedPolymer.backwardPolymerTransitionProbability_one_step.md) · Paths and partition functions
- [Theorem 1.39 · Composition of backward polymer transitions](../results/DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.38] · `\cite[Theorem~1.38]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.38 in the bibliography](../bibliography.html?q=1.38)

- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Francis Comets, Nobuo Yoshida · § 4 · (4.1)–(4.3) (CY06)](../bibliography.html#r-prefix)

Comets and Yoshida describe the forward transition through a ratio of future partition functions. Here the ratio includes the reference transition probability. Conditional statements are restricted to the indicated reachable histories.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, before and at (4.1), p. 1756

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=4) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**C. Janjigian and F. Rassoul-Agha**. Uniqueness and ergodicity of stationary directed polymers on ℤ². Journal article · §2, (2.1)–(2.3), p. 674. Passage checked. Compare the bridge and the backward transition ratio for up-right paths. Their geometry determines the allowed increments. The library keeps the step probabilities explicit and proves conditional identities for countable path laws with free or prescribed endpoints. This comparison concerns the finite path construction.

- Christopher Janjigian, Firas Rassoul-Agha · [Uniqueness and Ergodicity of Stationary Directed Polymers on ℤ²](https://doi.org/10.1007/s10955-020-02541-z) · [Journal of Statistical Physics 179(3) (2020), 672–689](https://doi.org/10.1007/s10955-020-02541-z) · [arXiv 1812.08864v2](https://arxiv.org/pdf/1812.08864v2) · [Article text](https://www.math.utah.edu/~firas/Papers/UniqErgodPolymer.pdf) · [Passage](https://www.math.utah.edu/~firas/Papers/UniqErgodPolymer.pdf#page=3)

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

## Proof idea

Expand the forward transition as a ratio of partition functions and split its point-to-point factor at the intermediate time. For each contributing site the continuation factor cancels between the two transitions. Sites with zero or infinite continuation mass contribute zero.

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.json)
