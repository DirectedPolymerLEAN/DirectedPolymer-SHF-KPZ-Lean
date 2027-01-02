# Theorem 6.17 · Conditional independence of three bridge segments

[Numbered index](../numbers.html#n6.17) · [DP, Theorem 6.17]

Reader’s guide · Visits and overlap · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions
```

[Dependency map](../maps/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.html) · [Text](../maps/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.md) · [Data](../maps/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.json)

## Mathematical statement

**Assumptions**

Keep fixed positive weights and ordered times. For each path probability use the positive finite normalizer for that terminal condition. Conditioning requires a positive-probability event.

Given two positions in a bridge, the three successive segments have the product of the corresponding bridge laws. The conditioning event must have positive probability.

## Comparison with the literature

**Different setting**

The bridge formulas use arrival weights and condition only on events of positive probability. With fixed endpoints the change from departure weights cancels, as in the comparison with the up-right model.

[Compare by topic](../comparisons.html#n6.17)

## Setting and notation

- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- For a fixed terminal time N, the visit probability at a time j ≤ N uses the polymer law up to N. An interval from a to b includes both endpoints.

## Scope

- The endpoint mass of a bridge may be finite when the unrestricted sum is infinite. A site of zero reference probability remains unreachable.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.LocalizationAndBridges.B7

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.LocalizationAndBridges
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem pointToPointPolymerMeasure_filter_two_positions : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x v : LatticeSite d)
    (hPos : 0 < pointToPointPartitionFunction p w m n hmn x v)
    (hFinite : pointToPointPartitionFunction p w m n hmn x v ≠ ∞)
    (s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (hun : u ≤ n)
    (y z : LatticeSite d),
  let μ := pointToPointPolymerMeasure p w m n hmn x v hPos hFinite
  let E : Set (PathIncrements d (n - m)) := {a |
    pathPosition m n x a ⟨s, hms, hsu.trans hun⟩ = y ∧
    pathPosition m n x a ⟨u, hms.trans hsu, hun⟩ = z}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hp₁ : 0 < pointToPointPartitionFunction p w m s hms x y)
      (hf₁ : pointToPointPartitionFunction p w m s hms x y ≠ ∞)
      (hp₂ : 0 < pointToPointPartitionFunction p w s u hsu y z)
      (hf₂ : pointToPointPartitionFunction p w s u hsu y z ≠ ∞)
      (hp₃ : 0 < pointToPointPartitionFunction p w u n hun z v)
      (hf₃ : pointToPointPartitionFunction p w u n hun z v ≠ ∞),
      ∀ (a : PathIncrements d (s - m)) (b : PathIncrements d (u - s))
        (c : PathIncrements d (n - u)),
        PMF.map (fun q =>
          (pathSegmentIncrements m n m s le_rfl hms (hsu.trans hun) q,
           pathSegmentIncrements m n s u hms hsu hun q,
           pathSegmentIncrements m n u n (hms.trans hsu) hun le_rfl q))
          (μ.filter E h) (a,b,c) =
          pointToPointPolymerMeasure p w m s hms x y hp₁ hf₁ a *
          pointToPointPolymerMeasure p w s u hsu y z hp₂ hf₂ b *
          pointToPointPolymerMeasure p w u n hun z v hp₃ hf₃ c
)
```

## Related results

- [Theorem 1.20 · Concatenation with fixed endpoints](../results/DirectedPolymer.pointToPointPartitionFunction_concatenation.md) · Paths and partition functions
- [Theorem 1.33 · Forward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_future_given_past.md) · Paths and partition functions
- [Theorem 1.34 · Backward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_past_given_future.md) · Paths and partition functions
- [Theorem 6.16 · Conditional independence of three polymer segments](../results/DirectedPolymer.polymerMeasure_filter_two_positions.md) · Visits and overlap
- [Theorem 6.18 · Bridge law of a segment given the exterior](../results/DirectedPolymer.pathSegmentIncrements_given_exterior.md) · Visits and overlap

## Cite this result

[DP, Theorem 6.17] · `\cite[Theorem~6.17]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 6.17 in the bibliography](../bibliography.html?q=6.17)

- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Christopher Janjigian, Firas Rassoul-Agha · §2.2, p. 782, and Lemma 3.11, p. 788 (JR20a)](../bibliography.html#JR20a-sa)
- [Christopher Janjigian, Firas Rassoul-Agha · §2, (2.1)–(2.3), p. 674 (JR20b)](../bibliography.html#JR20b-sa)

Compare the backward Markov description and its telescoping proof for up-right polymers. The library cuts the path at one or two times and identifies the bridge on the middle segment, with the stated restrictions on the conditioning event.

**Earlier argument** · Christopher Janjigian, Firas Rassoul-Agha · [Busemann functions and Gibbs measures in directed polymer models on ℤ²](https://doi.org/10.1214/19-AOP1375) · [The Annals of Probability 48(2) (2020), 778–816](https://doi.org/10.1214/19-AOP1375) · [Article text](https://www.math.utah.edu/~firas/Papers/DLR.pdf#page=11) · [arXiv 1810.03580v3](https://arxiv.org/pdf/1810.03580v3)

Published version · §2.2, p. 782, and Lemma 3.11, p. 788 · arXiv 1810.03580v3 · Lemma 3.11, p. 12, proof on p. 47 · The journal gives the statement. See Appendix C of the preprint for the telescoping proof.

These up-right paths weight the departure and omit the last site. For fixed endpoints, switching to arrivals changes every weight by the same factor. It cancels in the bridge. This does not justify the same switch for a free endpoint.

**Comparison** · Christopher Janjigian, Firas Rassoul-Agha · [Uniqueness and Ergodicity of Stationary Directed Polymers on ℤ²](https://doi.org/10.1007/s10955-020-02541-z) · [Journal of Statistical Physics 179(3) (2020), 672–689](https://doi.org/10.1007/s10955-020-02541-z) · [Article text](https://www.math.utah.edu/~firas/Papers/UniqErgodPolymer.pdf#page=3) · [arXiv 1812.08864v2](https://arxiv.org/pdf/1812.08864v2)

Published version · §2, (2.1)–(2.3), p. 674 · arXiv 1812.08864v2 · (2.1)–(2.2) and backward Markov description, pp. 2–3 · The published display (2.3) specifies the backward transition.

The up-right paths weight each arrival, including the last. In the backward transition the weight is at the current site. The library includes the reference step probabilities explicitly.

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

The terminal site is fixed as well as the two intermediate positions. The restricted mass factors into three fixed-endpoint weights. Normalizing each factor separately gives the product of the three bridge laws.

## Lean implementation

These definitions and proofs extend the library’s finite-volume path construction and visit identities.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/overlap.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.json)
