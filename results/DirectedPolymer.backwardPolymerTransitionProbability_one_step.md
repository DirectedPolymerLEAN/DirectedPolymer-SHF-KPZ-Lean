# Theorem 1.37 · One-step backward polymer transition

[Numbered index](../numbers.html#n1.37) · [DP, Theorem 1.37]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.backwardPolymerTransitionProbability_one_step
```

[Dependency map](../maps/DirectedPolymer.backwardPolymerTransitionProbability_one_step.html) · [Text](../maps/DirectedPolymer.backwardPolymerTransitionProbability_one_step.md) · [Data](../maps/DirectedPolymer.backwardPolymerTransitionProbability_one_step.json)

## Mathematical statement

**Assumptions**

Ordered times and positive weights. The relevant path or bridge law must have positive finite mass. Condition only on events of positive probability.

Given z at time s + 1, the probability of y at time s equals the partition function from the start to (s,y), multiplied by p(z − y) and the arrival weight at (s + 1,z), divided by the partition function from the start to (s + 1,z). The step probability is evaluated in the forward direction even for a nonsymmetric walk.

## Comparison with the literature

**Different setting**

Compared with the backward chain for up-right paths, the step probabilities enter the transition explicitly. Switching from departure to arrival weights cancels in a bridge with fixed endpoints.

[Compare by topic](../comparisons.html#n1.37)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- The increment law need not be symmetric. For a backward transition keep the original forward direction of the step probability.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PolymerAndWalkIdentities.B5

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem backwardPolymerTransitionProbability_one_step : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m s : ℕ) (hms : m ≤ s) (x z : LatticeSite d)
    (hp : 0 < pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z)
    (hf : pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z ≠ ∞)
    (y : LatticeSite d),
  backwardPolymerTransitionProbability p w m s (s+1) hms (Nat.le_succ s) x z hp hf y =
    pointToPointPartitionFunction p w m s hms x y * p (z - y) *
      ENNReal.ofReal (w (⟨s+1, Nat.succ_pos s⟩, z)).val /
      pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z
)
```

## Related results

- [Theorem 1.20 · Concatenation with fixed endpoints](../results/DirectedPolymer.pointToPointPartitionFunction_concatenation.md) · Paths and partition functions
- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Theorem 6.18 · Bridge law of a segment given the exterior](../results/DirectedPolymer.pathSegmentIncrements_given_exterior.md) · Visits and overlap
- [Theorem 1.36 · One-step forward polymer transition](../results/DirectedPolymer.forwardPolymerTransitionProbability_one_step.md) · Paths and partition functions
- [Theorem 1.38 · Composition of forward polymer transitions](../results/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.37] · `\cite[Theorem~1.37]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.37 in the bibliography](../bibliography.html?q=1.37)

- [Christopher Janjigian, Firas Rassoul-Agha · §2.2, p. 782, and Lemma 3.11, p. 788 (JR20a)](../bibliography.html#JR20a-sa)
- [Christopher Janjigian, Firas Rassoul-Agha · Equations (2.1)–(2.3) (JR20b)](../bibliography.html#JR20b-r1)

Janjigian and Rassoul-Agha give a backward chain for up-right paths. Their telescoping argument is the relevant comparison. Here the transition ratios retain the reference step probabilities, and conditioning only identifies transitions on reachable histories.

**Earlier argument** · Christopher Janjigian, Firas Rassoul-Agha · [Busemann functions and Gibbs measures in directed polymer models on ℤ²](https://doi.org/10.1214/19-AOP1375) · [The Annals of Probability 48(2) (2020), 778–816](https://doi.org/10.1214/19-AOP1375) · [Article text](https://www.math.utah.edu/~firas/Papers/DLR.pdf#page=11) · [arXiv 1810.03580v3](https://arxiv.org/pdf/1810.03580v3)

Published version · §2.2, p. 782, and Lemma 3.11, p. 788 · arXiv 1810.03580v3 · Lemma 3.11, p. 12, proof on p. 47 · The journal gives the statement. See Appendix C of the preprint for the telescoping proof.

These up-right paths weight the departure and omit the last site. For fixed endpoints, switching to arrivals changes every weight by the same factor. It cancels in the bridge. This does not justify the same switch for a free endpoint.

**Comparison** · Christopher Janjigian, Firas Rassoul-Agha · [Uniqueness and Ergodicity of Stationary Directed Polymers on ℤ²](https://doi.org/10.1007/s10955-020-02541-z) · [Journal of Statistical Physics 179(3) (2020), 672–689](https://doi.org/10.1007/s10955-020-02541-z) · [Article text](https://www.math.utah.edu/~firas/Papers/UniqErgodPolymer.pdf#page=3) · [arXiv 1812.08864v2](https://arxiv.org/pdf/1812.08864v2)

Published version · §2, (2.1)–(2.3), p. 674 · arXiv 1812.08864v2 · (2.1)–(2.2) and backward Markov description, pp. 2–3 · The published display (2.3) specifies the backward transition.

The up-right paths weight each arrival, including the last. In the backward transition the weight is at the current site. The library includes the reference step probabilities explicitly.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**C. Janjigian and F. Rassoul-Agha**. Uniqueness and ergodicity of stationary directed polymers on ℤ². Journal article · §2, (2.1)–(2.3), p. 674. Passage checked. Compare the bridge and the backward transition ratio for up-right paths. Their geometry determines the allowed increments. The library keeps the step probabilities explicit and proves conditional identities for countable path laws with free or prescribed endpoints. This comparison concerns the finite path construction.

- Christopher Janjigian, Firas Rassoul-Agha · [Uniqueness and Ergodicity of Stationary Directed Polymers on ℤ²](https://doi.org/10.1007/s10955-020-02541-z) · [Journal of Statistical Physics 179(3) (2020), 672–689](https://doi.org/10.1007/s10955-020-02541-z) · [arXiv 1812.08864v2](https://arxiv.org/pdf/1812.08864v2) · [Article text](https://www.math.utah.edu/~firas/Papers/UniqErgodPolymer.pdf) · [Passage](https://www.math.utah.edu/~firas/Papers/UniqErgodPolymer.pdf#page=3)

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

## Proof idea

Use the marginal of the bridge to the given arrival site. The last step contributes its reference probability and the arrival weight. The earlier segment contributes the partition function to the proposed predecessor.

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.backwardPolymerTransitionProbability_one_step.json)
