# Theorem 5.27 · Negative normalized free energy from fractional moments of point-to-point partition functions

[Numbered index](../numbers.html#n5.27) · [DP, Theorem 5.27]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one
```

[Dependency map](../maps/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.html) · [Text](../maps/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.md) · [Data](../maps/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.json)

## Mathematical statement

**Assumptions**

Use integrable disorder and admissible β. The almost sure and mean convergence result adds an exponential moment in the opposite direction. The endpoint criterion uses a sum of fractional moments.

For integrable disorder and admissible β, fix a duration N ≥ 1 and an exponent 0 < γ < 1. Sum the moments of order γ of the normalized point-to-point partition functions over all endpoints. If this sum A is less than one at one starting site, the limiting normalized free energy is at most (log A)/(γN) < 0 at every starting site.

## Comparison with the literature

**Deduction**

The fractional moment criterion follows by splitting at the intermediate endpoint, using subadditivity of a fractional power and separating successive time blocks.

[Compare by topic](../comparisons.html#n5.27)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- These are separate ways of using the finite-volume estimates. A fractional moment of the total partition function is different from a sum of fractional moments of point-to-point partition functions.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FreeEnergy.EndpointFractionalMomentCriterion

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergy
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P)
  (x : LatticeSite d) (N : ℕ+) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1),
  let A : ℝ≥0∞ := normalizedPointToPointPartitionFunctionMomentSum
    p ν β hExp P ω hLaw x (N : ℕ) γ hγ
  A < 1 →
    ∃ F : ℝ,
      (∀ z : LatticeSite d,
        Tendsto (fun n : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep z n) atTop (nhds F)) ∧
      F ≤ Real.log A.toReal / (γ * (N : ℝ)) ∧ F < 0
)
```

## Related results

- [Definition 5.21 · Sum of moments of normalized point-to-point partition functions over endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum.md) · Free energy and critical points
- [Theorem 5.30 · Almost sure and mean convergence to normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md) · Free energy and critical points
- [Theorem 7.4 · Normalized free energy bound from geometric bounds on moments](../results/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.md) · Changes of measure and coarse graining
- [Theorem 5.26 · Deterministic limit of the logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.27] · `\cite[Theorem~5.27]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.27 in the bibliography](../bibliography.html?q=5.27)

- [Erik Bates · §2.1, Lemma 2.2, (2.2)–(2.3), pp. 9–10 (Bat18)](../bibliography.html#Bat18-sg)
- [Francis Comets, Vincent Vargas · Proof of Theorem 3.3, equation (3.4) (CV06)](../bibliography.html#CV06-r2)
- [Quansheng Liu, Frédérique Watbled · §6, (6.1)–(6.3), pp. 3119–3120 (LW09)](../bibliography.html#LW09-sa)

The intermediate endpoint decomposition isolates the endpoint masses. For a power strictly between zero and one, subadditivity of that power and independence of successive time blocks yield the fractional moment criterion. This step is separate from the concentration estimate.

**Endpoint decomposition** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §2.1, Lemma 2.2, (2.2)–(2.3), pp. 9–10 · arXiv 1708.03713v4 · §2.1, Lemma 2.2 and proof, pp. 8–9 · Section 2.1 occupies pp. 9–10 in print and pp. 7–9 in the preprint.

The decomposition at an intermediate site explains the endpoint contributions. The sum of their fractional moments and the block criterion for negative free energy need a separate argument.

**Normalization and context** · Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · Published text · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1)

Published version · §6, (6.1)–(6.3), pp. 3119–3120 · arXiv 0812.1719v1 · §6, (6.1)–(6.3), p. 15 · The normalized partition function is (6.3) in both versions.

Liu and Watbled use the normalized partition function of a simple walk. Their concentration estimate supports a separate random limit. This entry concerns a definition or an expected value and does not require that concentration estimate.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=4) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

**Q. Liu and F. Watbled**. Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment. Stochastic Processes and their Applications 119 · Theorem 1.4, p. 3105 · Theorem 6.1, (6.4)–(6.5), p. 3120 · Lemma 6.4 and proof, pp. 3121–3122. Pilot comparison. For simple random walk, Liu and Watbled remove one time layer to bound a conditional exponential moment. In print, (6.9) is the martingale decomposition and (6.10) is the conditional estimate. The paper assumes the full two-sided moment. The library allows a smaller exponent in the opposite direction. The maximum bound follows by summing over signs and intervals.

- Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1) · [Passage](https://doi.org/10.1016/j.spa.2009.05.001)

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

## Proof idea

Superadditivity of the expected logarithm gives convergence of n⁻¹ E[log Wₙ]. Translation invariance makes the limit the same at every starting site. For k ≥ 1, split a path into k blocks of length N and sum over intermediate endpoints. Subadditivity of the power γ and independence of successive blocks give E[(W_(kN))^γ] ≤ A^k at the specified starting site. Jensen’s inequality for the logarithm gives E[log W_(kN)]/(kN) ≤ (log A)/(γN). Pass to the common limit and use 0 < A < 1.

## Lean implementation

The library uses earlier concentration arguments adapted from Google DeepMind’s formal-papers project and its own work on countable endpoint sums. Theorem 5.27 uses the limit of the expected logarithm per step and the estimates for sums over endpoints. The concentration argument credited here applies to the convergence result in Theorem 5.26.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.json)
