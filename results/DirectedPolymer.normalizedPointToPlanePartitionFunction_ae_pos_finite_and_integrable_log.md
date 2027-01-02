# Theorem 5.22 · Positivity and log integrability of the partition function

[Numbered index](../numbers.html#n5.22) · [DP, Theorem 5.22]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.json)

## Mathematical statement

**Assumptions**

For the free energy use integrable disorder and an admissible real β. The separate sum of moments of point-to-point partition functions uses a positive exponent.

With integrable disorder and admissible β, almost surely Wₙ is positive and finite for every starting site and duration. Its logarithm is integrable for each fixed site and duration.

## Comparison with the literature

**Deduction**

Jensen’s inequality and the normalization give the logarithmic bounds. The lower estimate per step is independent of the duration.

[Compare by topic](../comparisons.html#n5.22)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- F is the normalized limit. Adding λ(β) gives the unnormalized limit f. These have different signs and convexity properties.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FreeEnergy.LogIntegrability

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergy
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  (∀ᵐ η ∂P, ∀ (x : LatticeSite d) (n : ℕ),
    0 < (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ∧
      (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) < ⊤) ∧
  ∀ (x : LatticeSite d) (n : ℕ),
    Integrable (fun η => Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal)) P
)
```

## Related results

- [Definition 5.1 · Normalized limiting free energy](../results/DirectedPolymer.normalizedFreeEnergy.md) · Free energy and critical points
- [Theorem 5.28 · Limit, supremum and bounds for normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_characterization.md) · Free energy and critical points
- [Theorem 5.33 · Limit of the unnormalized free energy](../results/DirectedPolymer.original_expected_log_partition_function_tendsto.md) · Free energy and critical points
- [Definition 5.21 · Sum of moments of normalized point-to-point partition functions over endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum.md) · Free energy and critical points
- [Theorem 5.23 · Bounds on normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy_bounds.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.22] · `\cite[Theorem~5.22]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.22 in the bibliography](../bibliography.html?q=5.22)

- [Erik Bates · Lemma 2.2 and its proof (Bat18)](../bibliography.html#Bat18-r2)
- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Quansheng Liu, Frédérique Watbled · §6, (6.1)–(6.3), pp. 3119–3120 (LW09)](../bibliography.html#LW09-sa)

Pathwise Jensen gives the lower bound on the expected logarithm and the mean-one property gives the upper bound. The library assumes integrability directly and treats all starting sites and durations.

**Log integrability** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §2.1, (2.1), Lemma 2.2, (2.2), and proof, pp. 9–10 · arXiv 1708.03713v4 · §1.1, p. 2, and §2.1, (2.1), Lemma 2.2, (2.2) and proof, pp. 7–9 · Section 2.1 occupies pp. 9–10 in print and pp. 7–9 in the preprint.

Bates uses finite exponential moments at both signs to obtain integrability of the disorder. The library assumes that integrability directly and needs only the chosen exponential moment. The simultaneous almost sure statement uses countability of sites and durations.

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

## Proof idea

One path of positive reference probability bounds the partition function below and gives an integrable lower bound for its logarithm. Mean one gives almost sure finiteness and controls the positive part of the logarithm. Intersect the full-probability events over sites and durations.

## Lean implementation

The library uses earlier concentration arguments adapted from Google DeepMind’s formal-papers project and its own work on countable endpoint sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.json)
