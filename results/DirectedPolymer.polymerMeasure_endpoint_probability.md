# Theorem 1.2 · Endpoint distribution of a finite polymer

[Numbered index](../numbers.html#n1.2) · [DP, Theorem 1.2]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FiniteVolume.Identities
#check DirectedPolymer.polymerMeasure_endpoint_probability
```

[Dependency map](../maps/DirectedPolymer.polymerMeasure_endpoint_probability.html) · [Text](../maps/DirectedPolymer.polymerMeasure_endpoint_probability.md) · [Data](../maps/DirectedPolymer.polymerMeasure_endpoint_probability.json)

## Mathematical statement

**Assumptions**

Fix positive weights and ordered times. To take a probability under the free polymer law assume the free partition function is finite.

If the point-to-plane partition function is finite, the probability of ending at y is the point-to-point partition function divided by the point-to-plane partition function.

## Comparison with the literature

**Deduction**

The path decomposition of Comets and Vargas also gives these identities by allowing a segment of length zero and keeping track of the terminal condition.

[Compare by topic](../comparisons.html#n1.2)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- The sum identities allow infinite masses. The endpoint probability formula assumes the point-to-plane partition function is finite. Finite step support is one way to prove this.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FiniteVolumeIdentities.PolymerMeasureEndpointProbability

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FiniteVolume.Identities
```

## Start from a finite partition function

With finiteness already established, use this single import for any step law. The next example proves finiteness from finite support before using the same formula.

```lean
import DirectedPolymer.FiniteVolume.Identities

open DirectedPolymer
open scoped ENNReal

-- Finiteness is enough. No assumption on the support appears here.
example {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (h : m ≤ n) (x y : LatticeSite d)
    (hf : pointToPlanePartitionFunction p w m n h x ≠ ∞) :
    (PMF.map (fun a : PathIncrements d (n - m) =>
      pathPosition m n x a ⟨n, h, le_rfl⟩) (polymerMeasure p w m n h x hf)) y =
    pointToPointPartitionFunction p w m n h x y /
      pointToPlanePartitionFunction p w m n h x := by
  exact polymerMeasure_endpoint_probability p w m n h x y hf
```

## Obtain the endpoint law for a walk of finite support

For fixed positive weights, the endpoint formula in DirectedPolymer.FiniteVolume.Identities applies once the point-to-plane partition function is finite. This example uses DirectedPolymer.FiniteVolume to prove finiteness from finite support of the step law. If you already have a proof of finiteness, the identities import alone suffices. The local proof h establishes finiteness. The pair ⟨h, …⟩ supplies this proof and the endpoint formula for the resulting polymer measure.

```lean
import DirectedPolymer.FiniteVolume
import DirectedPolymer.FiniteVolume.Identities

open DirectedPolymer
open scoped ENNReal

example {d : ℕ+} (p : PMF (LatticeSite d)) (hp : p.support.Finite)
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (n : ℕ) (x y : LatticeSite d) :
    ∃ h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞,
      (PMF.map (fun a : PathIncrements d (n - 0) =>
        pathPosition 0 n x a ⟨n, Nat.zero_le n, le_rfl⟩)
        (polymerMeasure p w 0 n (Nat.zero_le n) x h)) y =
      pointToPointPartitionFunction p w 0 n (Nat.zero_le n) x y /
        pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x := by
  have h := pointToPlanePartitionFunction_ne_top_of_finite_support
    p hp w 0 n (Nat.zero_le n) x
  exact ⟨h, polymerMeasure_endpoint_probability p w 0 n (Nat.zero_le n) x y h⟩
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymerMeasure_endpoint_probability : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x y : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  (PMF.map
    (fun a : PathIncrements d (N - m) =>
      pathPosition m N x a ⟨N, hmN, le_rfl⟩)
    (polymerMeasure p w m N hmN x hFinite)) y =
    pointToPointPartitionFunction p w m N hmN x y /
      pointToPlanePartitionFunction p w m N hmN x
)
```

## Related results

- [Theorem 6.1 · Predictive and endpoint overlap at successive times](../results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md) · Visits and overlap
- [Theorem 6.3 · Polymer bridge by conditioning on the endpoint](../results/DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.md) · Visits and overlap
- [Theorem 1.16 · Finiteness of the point-to-plane partition function for finitely supported steps](../results/DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support.md) · Paths and partition functions
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · Paths and partition functions
- [Theorem 1.33 · Forward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_future_given_past.md) · Paths and partition functions
- [Theorem 5.15 · Visit probability from two partition functions](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md) · Free energy and critical points
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.2] · `\cite[Theorem~1.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.2 in the bibliography](../bibliography.html?q=1.2)

- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Christopher Janjigian, Firas Rassoul-Agha · §2.2, p. 782, and Lemma 3.11, p. 788 (JR20a)](../bibliography.html#JR20a-sa)

The decomposition used by Comets and Vargas is the starting comparison. Cutting an increment sequence leaves two pieces with independent reference probabilities. A zero-length piece carries no arrival weight.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=4) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

**Earlier argument** · Christopher Janjigian, Firas Rassoul-Agha · [Busemann functions and Gibbs measures in directed polymer models on ℤ²](https://doi.org/10.1214/19-AOP1375) · [The Annals of Probability 48(2) (2020), 778–816](https://doi.org/10.1214/19-AOP1375) · [Article text](https://www.math.utah.edu/~firas/Papers/DLR.pdf#page=11) · [arXiv 1810.03580v3](https://arxiv.org/pdf/1810.03580v3)

Published version · §2.2, p. 782, and Lemma 3.11, p. 788 · arXiv 1810.03580v3 · Lemma 3.11, p. 12, proof on p. 47 · The journal gives the statement. See Appendix C of the preprint for the telescoping proof.

These up-right paths weight the departure and omit the last site. For fixed endpoints, switching to arrivals changes every weight by the same factor. It cancels in the bridge. This does not justify the same switch for a free endpoint.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

**C. Janjigian and F. Rassoul-Agha**. Uniqueness and ergodicity of stationary directed polymers on ℤ². Journal article · §2, (2.1)–(2.3), p. 674. Passage checked. Compare the bridge and the backward transition ratio for up-right paths. Their geometry determines the allowed increments. The library keeps the step probabilities explicit and proves conditional identities for countable path laws with free or prescribed endpoints. This comparison concerns the finite path construction.

- Christopher Janjigian, Firas Rassoul-Agha · [Uniqueness and Ergodicity of Stationary Directed Polymers on ℤ²](https://doi.org/10.1007/s10955-020-02541-z) · [Journal of Statistical Physics 179(3) (2020), 672–689](https://doi.org/10.1007/s10955-020-02541-z) · [arXiv 1812.08864v2](https://arxiv.org/pdf/1812.08864v2) · [Article text](https://www.math.utah.edu/~firas/Papers/UniqErgodPolymer.pdf) · [Passage](https://www.math.utah.edu/~firas/Papers/UniqErgodPolymer.pdf#page=3)

## Proof idea

Sum the polymer probabilities of the paths ending at the specified site. All have the same normalizing denominator. The sum of their unnormalized weights is the point-to-point partition function.

## Lean implementation

The finite-path construction uses Mathlib probability mass functions and extended nonnegative sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerMeasure_endpoint_probability.json)
