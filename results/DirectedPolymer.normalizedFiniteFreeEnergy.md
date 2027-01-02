# Definition 5.20 · Normalized finite-volume free energy

[Numbered index](../numbers.html#n5.20) · [DP, Definition 5.20]

Reader’s guide · Free energy and critical points · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.normalizedFiniteFreeEnergy
```

[Dependency map](../maps/DirectedPolymer.normalizedFiniteFreeEnergy.html) · [Text](../maps/DirectedPolymer.normalizedFiniteFreeEnergy.md) · [Data](../maps/DirectedPolymer.normalizedFiniteFreeEnergy.json)

## Mathematical statement

**Assumptions**

Use an independent field with law ν at each site, admissible β and a finite first absolute moment of the disorder. Start at time zero.

For integrable disorder, admissible β and duration N ≥ 1, the normalized finite-volume free energy is E[log W_(N)]/N. The expectation is over the disorder.

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- F is the normalized limit. Adding λ(β) gives the unnormalized limit f. These have different signs and convexity properties.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.FreeEnergy.NormalizedFiniteFreeEnergy

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergy
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
@[expose] noncomputable def normalizedFiniteFreeEnergy
    {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (_hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (_hIndep : iIndepFun ω P)
    (x : LatticeSite d) (N : ℕ+) : ℝ :=
  (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le (N : ℕ)) x).toReal) ∂P) / (N : ℝ)
```

## Related results

- [Definition 5.1 · Normalized limiting free energy](../results/DirectedPolymer.normalizedFreeEnergy.md) · Free energy and critical points
- [Theorem 5.28 · Limit, supremum and bounds for normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_characterization.md) · Free energy and critical points
- [Theorem 5.33 · Limit of the unnormalized free energy](../results/DirectedPolymer.original_expected_log_partition_function_tendsto.md) · Free energy and critical points
- [Definition 5.21 · Sum of moments of normalized point-to-point partition functions over endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum.md) · Free energy and critical points

## Cite this result

[DP, Definition 5.20] · `\cite[Definition~5.20]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 5.20 in the bibliography](../bibliography.html?q=5.20)

- [Erik Bates · §1.1, p. 3, and §2.1, (2.1)–(2.2), p. 9 (Bat18)](../bibliography.html#Bat18-se)
- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Quansheng Liu, Frédérique Watbled · §6, (6.1)–(6.3), pp. 3119–3120 (LW09)](../bibliography.html#LW09-sa)

Bates uses the unnormalized partition function. Liu and Watbled use the normalized one for a simple walk. The library takes the expectation of the normalized logarithm per step.

**Normalization** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §1.1, p. 3, and §2.1, (2.1)–(2.2), p. 9 · arXiv 1708.03713v4 · §1.1, p. 2, and §2.1, (2.1), Lemma 2.2, (2.2) and proof, pp. 7–9 · Section 2.1 occupies pp. 9–10 in print and pp. 7–9 in the preprint.

Bates divides the random log partition function by the positive duration. For the library’s deterministic finite-volume value take the disorder expectation and subtract the one-site log moment generating function. The same subtraction converts the limit.

**Normalization and context** · Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · Published text · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1)

Published version · §6, (6.1)–(6.3), pp. 3119–3120 · arXiv 0812.1719v1 · §6, (6.1)–(6.3), p. 15 · The normalized partition function is (6.3) in both versions.

Liu and Watbled use the normalized partition function of a simple walk. Their concentration estimate supports a separate random limit. This entry concerns a definition or an expected value and does not require that concentration estimate.

**Convention** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=4) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

**Q. Liu and F. Watbled**. Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment. Stochastic Processes and their Applications 119 · Theorem 1.4, p. 3105 · Theorem 6.1, (6.4)–(6.5), p. 3120 · Lemma 6.4 and proof, pp. 3121–3122. Pilot comparison. For simple random walk, Liu and Watbled remove one time layer to bound a conditional exponential moment. In print, (6.9) is the martingale decomposition and (6.10) is the conditional estimate. The paper assumes the full two-sided moment. The library allows a smaller exponent in the opposite direction. The maximum bound follows by summing over signs and intervals.

- Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1) · [Passage](https://doi.org/10.1016/j.spa.2009.05.001)

## Lean implementation

The library uses earlier concentration arguments adapted from Google DeepMind’s formal-papers project and its own work on countable endpoint sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFiniteFreeEnergy.json)
