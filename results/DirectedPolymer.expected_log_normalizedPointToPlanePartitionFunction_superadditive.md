# Theorem 5.24 · Superadditivity of the expected log partition function

[Numbered index](../numbers.html#n5.24) · [DP, Theorem 5.24]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive
```

[Dependency map](../maps/DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive.html) · [Text](../maps/DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive.md) · [Data](../maps/DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive.json)

## Mathematical statement

**Assumptions**

For the free energy use integrable disorder and an admissible real β. The separate sum of moments of point-to-point partition functions uses a positive exponent.

For integrable disorder and admissible β, the expected log of the normalized partition function at duration m + n is at least the sum of the corresponding expectations at durations m and n.

## Comparison with the literature

**Different setting**

Bates extends the superadditivity argument to general increments. The library keeps the countable mixture over the intermediate endpoint and allows arbitrary starting sites.

[Compare by topic](../comparisons.html#n5.24)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- F is the normalized limit. Adding λ(β) gives the unnormalized limit f. These have different signs and convexity properties.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FreeEnergy.Superadditivity

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergy
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem expected_log_normalizedPointToPlanePartitionFunction_superadditive : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  ∀ (x : LatticeSite d) (m n : ℕ+),
    (m : ℝ) * normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x m +
      (n : ℝ) * normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x n ≤
      ((m + n : ℕ+) : ℝ) * normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x (m + n)
)
```

## Related results

- [Definition 5.1 · Normalized limiting free energy](../results/DirectedPolymer.normalizedFreeEnergy.md) · Free energy and critical points
- [Theorem 5.28 · Limit, supremum and bounds for normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_characterization.md) · Free energy and critical points
- [Theorem 5.33 · Limit of the unnormalized free energy](../results/DirectedPolymer.original_expected_log_partition_function_tendsto.md) · Free energy and critical points
- [Theorem 5.23 · Bounds on normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy_bounds.md) · Free energy and critical points
- [Theorem 5.25 · Common limit of the expected logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_limit.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.24] · `\cite[Theorem~5.24]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.24 in the bibliography](../bibliography.html?q=5.24)

- [Erik Bates · Lemma 2.2 and its proof (Bat18)](../bibliography.html#Bat18-r2)
- [Philippe Carmona, Yueyun Hu · Lemma 3.1 and the proof of Proposition 1.4 (CH02)](../bibliography.html#CH02-r1)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Proposition 2.5 (CSY03)](../bibliography.html#CSY03-r5)
- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Quansheng Liu, Frédérique Watbled · §6, (6.1)–(6.3), pp. 3119–3120 (LW09)](../bibliography.html#LW09-sa)

Carmona and Hu give the argument in Gaussian disorder. Comets, Shiga and Yoshida treat more general disorder for a simple symmetric walk. Bates cites Carmona and Hu for the argument he extends to general increments. The library handles the countable endpoint mixture and arbitrary starting sites.

**Superadditivity** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §2.1, (2.1), Lemma 2.2, (2.2), and proof, pp. 9–10 · arXiv 1708.03713v4 · §1.1, p. 2, and §2.1, (2.1), Lemma 2.2, (2.2) and proof, pp. 7–9 · Section 2.1 occupies pp. 9–10 in print and pp. 7–9 in the preprint.

Condition on the first block in the endpoint decomposition (2.3), apply Jensen to the mixture and use independence of future disorder. Normalizing subtracts a term linear in the duration and preserves superadditivity.

**Normalization and context** · Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · Published text · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1)

Published version · §6, (6.1)–(6.3), pp. 3119–3120 · arXiv 0812.1719v1 · §6, (6.1)–(6.3), p. 15 · The normalized partition function is (6.3) in both versions.

Liu and Watbled use the normalized partition function of a simple walk. Their concentration estimate supports a separate random limit. This entry concerns a definition or an expected value and does not require that concentration estimate.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=4) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

**Earlier simple walk comparison** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text

Proposition 2.5, p. 710, and §6, pp. 720–721

For a simple symmetric walk and all real exponential moments, the proof conditions at a splitting time and applies Jensen. The expected normalized logarithm is superadditive. The random limit also uses a martingale concentration estimate.

**Earlier result for Gaussian disorder** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf#page=10)

(3.1)–(3.2), p. 439, Lemma 3.1, (3.3), and proof of Proposition 1.4, p. 440

For simple symmetric walk and standard Gaussian disorder, Carmona and Hu split the unnormalized sum at an intermediate endpoint. They use concavity of the logarithm and independence of the next block to obtain superadditivity. Bates explicitly cites p. 440 in the proof of Lemma 2.2.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

**Q. Liu and F. Watbled**. Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment. Stochastic Processes and their Applications 119 · Theorem 1.4, p. 3105 · Theorem 6.1, (6.4)–(6.5), p. 3120 · Lemma 6.4 and proof, pp. 3121–3122. Pilot comparison. For simple random walk, Liu and Watbled remove one time layer to bound a conditional exponential moment. In print, (6.9) is the martingale decomposition and (6.10) is the conditional estimate. The paper assumes the full two-sided moment. The library allows a smaller exponent in the opposite direction. The maximum bound follows by summing over signs and intervals.

- Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1) · [Passage](https://doi.org/10.1016/j.spa.2009.05.001)

## Proof idea

Split the path at the earlier duration. After factoring out the first partition function, the remainder is a weighted average of continuation partition functions. Apply concavity of the logarithm and use independence of later layers and invariance under spatial shifts.

## Lean implementation

The library uses earlier concentration arguments adapted from Google DeepMind’s formal-papers project and its own work on countable endpoint sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive.json)
