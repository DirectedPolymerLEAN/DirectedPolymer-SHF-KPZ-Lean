# Theorem 5.26 · Deterministic limit of the logarithm of Wₙ per step

[Numbered index](../numbers.html#n5.26) · [DP, Theorem 5.26]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit
```

[Dependency map](../maps/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.html) · [Text](../maps/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.md) · [Data](../maps/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.json)

## Mathematical statement

**Assumptions**

Use integrable disorder and admissible β. The almost sure and mean convergence result adds an exponential moment in the opposite direction. The endpoint criterion uses a sum of fractional moments.

Suppose the disorder is integrable and has finite exponential moments at β and at −δβ for some 0 < δ ≤ 1. Then (log W_(N))/N converges almost surely for all starting sites and in mean for each fixed site to the same deterministic limit.

## Comparison with the literature

**Weaker assumptions · Different hypotheses or conclusions**

Bates proves convergence for every finite moment order at least one. For almost sure convergence at all starts and convergence in mean at each fixed start, a smaller opposite exponential moment suffices here.

[Bates (2018) · Proposition 2.1](https://doi.org/10.1214/18-ejp158)

Bates assumes finite exponential moments of the disorder at β and −β and obtains convergence in every finite moment order p ≥ 1. Here integrability of the disorder and finite exponential moments at β and −δβ for some 0 < δ ≤ 1 suffice for almost sure convergence at all starts simultaneously and convergence in mean at each fixed start.

[Compare by topic](../comparisons.html#n5.26)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- These are separate ways of using the finite-volume estimates. A fractional moment of the total partition function is different from a sum of fractional moments of point-to-point partition functions.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FreeEnergy.AlmostSureL1Limit

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergy
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem exists_unique_normalized_free_energy_ae_L1_limit : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν) →
  let H (x : LatticeSite d) (N : ℕ+) (η : Ω) : ℝ :=
    Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le (N : ℕ)) x).toReal) / (N : ℝ)
  ∃! F : ℝ,
    (∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => ∫ η, H x N η ∂P) atTop (nhds F)) ∧
    (∀ᵐ η ∂P, ∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => H x N η) atTop (nhds F)) ∧
    (∀ (x : LatticeSite d) (N : ℕ+),
      Integrable (fun η => |H x N η - F|) P) ∧
    (∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => ∫ η, |H x N η - F| ∂P)
        atTop (nhds (0 : ℝ))) ∧
    β * (∫ r : ℝ, r ∂ν) - cgf id ν β ≤ F ∧ F ≤ 0
)
```

## Related results

- [Theorem 7.4 · Normalized free energy bound from geometric bounds on moments](../results/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.md) · Changes of measure and coarse graining
- [Definition 5.21 · Sum of moments of normalized point-to-point partition functions over endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum.md) · Free energy and critical points
- [Theorem 5.30 · Almost sure and mean convergence to normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md) · Free energy and critical points
- [Theorem 5.27 · Negative normalized free energy from fractional moments of point-to-point partition functions](../results/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.26] · `\cite[Theorem~5.26]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For integrable disorder with finite exponential moments at β and −δβ for some 0 < δ ≤ 1, we use the deterministic limit in [DP, Theorem 5.26]. Assuming finite exponential moments at β and −β, Bates (2018, Proposition 2.1) gives convergence in every finite moment order p ≥ 1.

~~~tex
For integrable disorder with finite exponential moments at \(\beta\) and \(-\delta\beta\) for some \(0 < \delta \le 1\), we use the deterministic limit in~\cite[Theorem~5.26]{DirectedPolymer010}. Assuming finite exponential moments at \(\beta\) and \(-\beta\), Bates~\cite[Proposition 2.1]{Bates2018} gives convergence in every finite moment order \(p\ge 1\).
~~~

[Paper and library BibTeX](../citations/theorem-5.26.bib)

## Mathematical sources

[Find Theorem 5.26 in the bibliography](../bibliography.html?q=5.26)

- [Erik Bates · Proposition 2.1 (Bat18)](../bibliography.html#Bat18-r1)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Proposition 2.5 (CSY03)](../bibliography.html#CSY03-r5)
- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Quansheng Liu, Frédérique Watbled · Theorems 1.4, 6.1 and 6.5 (LW09)](../bibliography.html#LW09-r1)

The deterministic limit comes from superadditivity. Bates applies the concentration argument of Liu and Watbled to a general walk. Here the opposite exponential moment may be smaller. The almost sure limit holds simultaneously at all starting sites and the mean convergence is at each fixed site.

**Random free energy** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §2.1, (2.1), Proposition 2.1 and Lemmas 2.2–2.3, p. 9, and reference [43], p. 44 · arXiv 1708.03713v4 · §2.1, Proposition 2.1 and Lemmas 2.2–2.3, pp. 7–8 · Section 2.1 occupies pp. 9–10 in print and pp. 7–9 in the preprint.

Bates obtains almost sure convergence and convergence in Lᵖ for every finite p ≥ 1 under exponential moments at both signs. He credits Liu and Watbled, Theorem 1.4, and explains the change of walk. The library uses a possibly smaller opposite exponential moment for almost sure convergence at all starts and convergence in mean at each fixed start.

**Concentration used in the random limit** · Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · Published text · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1)

Published version · Theorem 1.4, (1.20), p. 3105, Theorem 6.1, (6.4)–(6.5), p. 3120, and Theorem 6.5, (6.28), p. 3123 · arXiv 0812.1719v1 · Theorem 1.4, (1.20), p. 4, Theorem 6.1, p. 16, and Theorem 6.5, p. 18 · The two-sided tail bound retains number (1.20). The centered convergence statement is (6.28) in print.

Bates cites Theorem 1.4 for concentration. Its choice of power one requires a fixed full two-sided exponential moment. For the simple walk Theorem 6.5 controls the centered logarithm divided by duration. Convergence of its expectation per step is a different argument.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=4) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

**Earlier simple walk comparison** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text

Proposition 2.5, p. 710, and §6, pp. 720–721

For a simple symmetric walk and all real exponential moments, the proof conditions at a splitting time and applies Jensen. The expected normalized logarithm is superadditive. The random limit also uses a martingale concentration estimate.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

**Q. Liu and F. Watbled**. Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment. Stochastic Processes and their Applications 119 · Theorem 1.4, p. 3105 · Theorem 6.1, (6.4)–(6.5), p. 3120 · Lemma 6.4 and proof, pp. 3121–3122. Pilot comparison. For simple random walk, Liu and Watbled remove one time layer to bound a conditional exponential moment. In print, (6.9) is the martingale decomposition and (6.10) is the conditional estimate. The paper assumes the full two-sided moment. The library allows a smaller exponent in the opposite direction. The maximum bound follows by summing over signs and intervals.

- Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1) · [Passage](https://doi.org/10.1016/j.spa.2009.05.001)

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

## Proof idea

Superadditivity gives the limit of the expected logarithm per step. Concentration controls the centered logarithm. Take the intersection of the probability-one events for the countably many starting sites.

## Lean implementation

The library uses earlier concentration arguments adapted from Google DeepMind’s formal-papers project and its own work on countable endpoint sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.json)
