# Theorem 7.4 · Normalized free energy bound from geometric bounds on moments

[Numbered index](../numbers.html#n7.4) · [DP, Theorem 7.4]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.CoarseGraining
#check DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound
```

[Dependency map](../maps/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.html) · [Text](../maps/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.md) · [Data](../maps/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.json)

## Mathematical statement

**Assumptions**

Use admissible β and a positive integer duration. For the conclusions about free energy assume integrable disorder. The cell iteration uses measurable positive weights in the product environment and a positive factor q.

Assume integrable disorder and an admissible inverse temperature. Fix a starting site and a positive block length n. Suppose that for all positive integers k the moment of order θ > 0 of the normalized partition function at duration kn is at most C qᵏ, with C and q fixed and positive. Then the normalized free energy is at most log q divided by θn, hence negative if q < 1.

## Comparison with the literature

**Related argument**

The decomposition over cells separates the fractional moment iteration from the estimate needed on a single block.

[Compare by topic](../comparisons.html#n7.4)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- The iteration controls moments at multiples of the chosen duration. The criterion using distant cells requires the indicated uniform control and strictly positive weights.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.CoarseGraining.GeometricMomentBound

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.CoarseGraining
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFreeEnergy_le_of_geometric_moment_bound : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (n : ℕ+) (θ C q : ℝ) (hθ : 0 < θ) (hC : 0 < C) (hq : 0 < q)
  (hMoment : ∀ k : ℕ+,
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 (k.val * n.val) (Nat.zero_le _) x) ^ θ ∂P) ≤ ENNReal.ofReal C * (ENNReal.ofReal q) ^ k.val),
  normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log q / (θ * (n.val : ℝ)) ∧
    (q < 1 → normalizedFreeEnergy p ν β hExp hAbs < 0)
)
```

## Related results

- [Theorem 5.26 · Deterministic limit of the logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.md) · Free energy and critical points
- [Theorem 7.3 · Negative normalized free energy implies strong disorder](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · Changes of measure and coarse graining
- [Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells](../results/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md) · Random walks and collisions
- [Theorem 5.27 · Negative normalized free energy from fractional moments of point-to-point partition functions](../results/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.md) · Free energy and critical points
- [Theorem 7.8 · Hölder’s inequality with a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md) · Changes of measure and coarse graining
- [Theorem 7.5 · Fractional moment iteration over a partition into cells](../results/DirectedPolymer.fractional_moment_bound_of_coarse_graining.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.4] · `\cite[Theorem~7.4]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.4 in the bibliography](../bibliography.html?q=7.4)

- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Hubert Lacoin · Proposition 1.3 and equations (2.1)–(2.7) (Lac10)](../bibliography.html#Lac10-r1)

Compare the endpoint decomposition of Comets and Vargas and the fractional-moment argument of Lacoin. Subadditivity of a power below one and Hölder’s inequality handle the path sum and change of law. The free-energy conclusion needs decay over blocks.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=7) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

**Fractional moments and free energy** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · Proposition 1.3, p. 473, (2.1)–(2.3), p. 475, and (2.6)–(2.7), p. 476 · arXiv 0901.0699v3 · Proposition 1.3, p. 3, (2.1)–(2.3), p. 5, and (2.6)–(2.7), p. 6 · The relevant equation numbers agree. Page references differ.

Use Jensen for the logarithm and pass to multiples of a fixed block length. A fixed prefactor disappears after division by duration. The library permits any positive order for this implication. The separate subadditivity argument needs an order at most one.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

## Proof idea

Apply Jensen’s inequality to the logarithm of the given positive power. Substitute the geometric moment bound and divide by the power and the total duration. Along multiples of the block length the contribution of the fixed prefactor tends to zero.

## Lean implementation

The proofs use earlier results on paths, fractional moments, changes of measure and sums in Mathlib. The short-block deduction uses the library’s construction along a distinguished path.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.json)
