# Theorem 7.6 · Weighted block criterion for negative normalized free energy

[Numbered index](../numbers.html#n7.6) · [DP, Theorem 7.6]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.CoarseGraining
#check DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction
```

[Dependency map](../maps/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.html) · [Text](../maps/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md) · [Data](../maps/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.json)

## Mathematical statement

**Assumptions**

Use admissible β and a positive integer duration. For the conclusions about free energy assume integrable disorder. The cell iteration uses measurable positive weights in the product environment and a positive factor q.

Assume integrable disorder and an admissible inverse temperature. Fix the dimension, a common positive subgaussian parameter for the step coordinates, 0 < θ < 1 and a positive bound on the moments of order −θ/(1 − θ) of the weights. One positive threshold works for every admissible model and every block length n at most the square of the cell side length. If the expected weighted normalized partition function is at most this threshold for every start in every cell, the normalized free energy is at most log(1/2) divided by θn.

## Comparison with the literature

**Related argument**

The decomposition over cells separates the fractional moment iteration from the estimate needed on a single block.

[Compare by topic](../comparisons.html#n7.6)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- The iteration controls moments at multiples of the chosen duration. The criterion using distant cells requires the indicated uniform control and strictly positive weights.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.CoarseGraining.SmallWeightedPartitionFunction

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.CoarseGraining
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c) (θ C : ℝ)
  (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C),
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (hAbs : Integrable (fun r : ℝ => |r|) ν)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
      (g : LatticeSite d → ((ℕ+ × LatticeSite d) → ℝ) → ℝ)
      (hMeas : ∀ i, Measurable (g i))
      (hPos : ∀ i η, 0 < g i η),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
      (∀ i, (∫⁻ η, (ENNReal.ofReal (g i η)) ^ (-θ / (1 - θ)) ∂P) ≤
        ENNReal.ofReal C) →
      (∀ i, ∀ x ∈ coarseLatticeCell l i,
        (∫⁻ η, ENNReal.ofReal (g i η) *
          normalizedPointToPlanePartitionFunction p ν β hExp η
            0 n.val (Nat.zero_le _) x ∂P) ≤ ENNReal.ofReal δ) →
      normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log (1 / 2) / (θ * (n.val : ℝ)) ∧
        normalizedFreeEnergy p ν β hExp hAbs < 0
)
```

## Related results

- [Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells](../results/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md) · Random walks and collisions
- [Theorem 5.27 · Negative normalized free energy from fractional moments of point-to-point partition functions](../results/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.md) · Free energy and critical points
- [Theorem 7.8 · Hölder’s inequality with a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md) · Changes of measure and coarse graining
- [Theorem 7.5 · Fractional moment iteration over a partition into cells](../results/DirectedPolymer.fractional_moment_bound_of_coarse_graining.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.6] · `\cite[Theorem~7.6]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.6 in the bibliography](../bibliography.html?q=7.6)

- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Hubert Lacoin · Section 3, equations (3.1)–(3.3) and (3.7)–(3.15) (Lac10)](../bibliography.html#Lac10-r2)
- [Fabio Lucio Toninelli · Section 3, equations (3.8)–(3.9) (Ton09)](../bibliography.html#Ton09-r1)

Compare the endpoint decomposition of Comets and Vargas and the fractional-moment argument of Lacoin. Subadditivity of a power below one and Hölder’s inequality handle the path sum and change of law. The free-energy conclusion needs decay over blocks.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=7) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

**Uniform estimate on a cell** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · (3.13)–(3.15), p. 480, (4.23)–(4.24), p. 486, and (4.46)–(4.48), p. 489 · arXiv 0901.0699v3 · (3.13)–(3.15), p. 10, (4.23)–(4.24), p. 15, and (4.46)–(4.48), p. 18 · For the maximum norm, the exact number of planar integer labels strictly within an integer radius R is (2R − 1)². Only finiteness at fixed radius is needed here.

Separate nearby destinations from the tail. Count the nearby cells for the chosen norm. The library takes one threshold for fixed dimension, subgaussian parameter, fractional power and cost bound, before choosing a model, side length or duration. The hypothesis must hold throughout every starting cell.

**Earlier copolymer argument** · Fabio Lucio Toninelli · [Coarse graining, fractional moments and the critical slope of random copolymers](https://doi.org/10.1214/EJP.v14-612) · [Electronic Journal of Probability 14 (2009), paper 20, 531–547](https://doi.org/10.1214/EJP.v14-612) · Published text

§3, (3.8)–(3.9), p. 536, (3.13)–(3.15), p. 537, and (3.22)–(3.23), p. 538

Toninelli groups contributions by blocks in a random copolymer model and applies Hölder’s inequality after selecting blocks. Lacoin explicitly credits this inspiration on p. 478, citing [25]. The directed polymer argument uses cells for the spatial positions at successive block boundaries.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

## Proof idea

Truncate the weights at one to retain control of their negative moments. Combine the assumed small weighted mean for nearby cells with subgaussian bounds for distant cells. Choose the threshold so each block reduces the fractional moment bound by a factor of one half, then apply the free energy estimate.

## Lean implementation

The proofs use earlier results on paths, fractional moments, changes of measure and sums in Mathlib. The short-block deduction uses the library’s construction along a distinguished path.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.json)
