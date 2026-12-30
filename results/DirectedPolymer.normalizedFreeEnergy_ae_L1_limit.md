# Theorem 5.30 · Almost sure and mean convergence to normalized free energy

[Numbered index](../numbers.html#n5.30) · [DP, Theorem 5.30]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.normalizedFreeEnergy_ae_L1_limit
```

[Dependency map](../maps/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.html) · [Text](../maps/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md) · [Data](../maps/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.json)

## Mathematical statement

**Assumptions**

Take a fixed step law and integrable disorder. Use real β in the domain of finite exponential moments. For monotonicity both inverse temperatures are nonnegative.

Assume integrable disorder and finite exponential moments at β and −δβ for some 0 < δ ≤ 1. As N grows, (log W_(N))/N tends almost surely to the normalized free energy simultaneously for all starting sites. The expected absolute error tends to zero at each fixed site.

## Comparison with the literature

**Weaker assumptions · Different hypotheses or conclusions**

Bates proves convergence for every finite moment order at least one. For almost sure convergence at all starts and convergence in mean at each fixed start, a smaller opposite exponential moment suffices here.

[Bates (2018) · Proposition 2.1](https://doi.org/10.1214/18-ejp158)

Bates obtains convergence in every finite moment order p ≥ 1 under finite exponential moments of the disorder at β and −β. For integrable disorder with finite exponential moments at β and −δβ for some 0 < δ ≤ 1, the normalized free energy limit holds almost surely at all starts simultaneously and in mean at each fixed start.

[Compare by topic](../comparisons.html#n5.30)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- Use the characterization alongside the definition. The random logarithm requires an additional opposite exponential moment for the stated convergence theorem.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FreeEnergyLimits.AlmostSureL1Limit

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergy.Limits
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFreeEnergy_ae_L1_limit : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hIndep : iIndepFun ω P),
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν) →
  let F : ℝ := normalizedFreeEnergy p ν β hExp hAbs
  let H (x : LatticeSite d) (N : ℕ+) (η : Ω) : ℝ :=
    Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le (N : ℕ)) x).toReal) / (N : ℝ)
  (∀ᵐ η ∂P, ∀ x : LatticeSite d,
    Tendsto (fun N : ℕ+ => H x N η) atTop (nhds F)) ∧
  (∀ (x : LatticeSite d) (N : ℕ+),
    Integrable (fun η => |H x N η - F|) P) ∧
  (∀ x : LatticeSite d,
    Tendsto (fun N : ℕ+ => ∫ η, |H x N η - F| ∂P)
      atTop (nhds (0 : ℝ)))
)
```

## Related results

- [Definition 5.20 · Normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy.md) · Free energy and critical points
- [Theorem 5.25 · Common limit of the expected logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_limit.md) · Free energy and critical points
- [Theorem 5.39 · Continuity and uniform convergence of free energies](../results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md) · Free energy and critical points
- [Theorem 5.29 · Finite-volume free energy independent of starting site and probability space](../results/DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws.md) · Free energy and critical points
- [Theorem 5.31 · Free energy at inverse temperature zero](../results/DirectedPolymer.normalizedFreeEnergy_zero.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.30] · `\cite[Theorem~5.30]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For integrable disorder with finite exponential moments at β and −δβ for some 0 < δ ≤ 1, we use almost sure convergence at all starts and convergence in mean at a fixed start [DP, Theorem 5.30]. Compare Bates (2018, Proposition 2.1).

~~~tex
For integrable disorder with finite exponential moments at \(\beta\) and \(-\delta\beta\) for some \(0 < \delta \le 1\), we use almost sure convergence at all starts and convergence in mean at a fixed start~\cite[Theorem~5.30]{DirectedPolymer010}. Compare Bates~\cite[Proposition 2.1]{Bates2018}.
~~~

[Paper and library BibTeX](../citations/theorem-5.30.bib)

## Mathematical sources

[Find Theorem 5.30 in the bibliography](../bibliography.html?q=5.30)

- [Erik Bates · Proposition 2.1 (Bat18)](../bibliography.html#Bat18-r1)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Proposition 2.5 (CSY03)](../bibliography.html#CSY03-r5)
- [Francis Comets, Nobuo Yoshida · Equation (3.8) and Theorem 3.2(b) (CY06)](../bibliography.html#r-energy)
- [Quansheng Liu, Frédérique Watbled · Theorems 1.4, 6.1 and 6.5 (LW09)](../bibliography.html#LW09-r1)

The deterministic limit comes from superadditivity. Bates applies the concentration argument of Liu and Watbled to a general walk. Here the opposite exponential moment may be smaller. The almost sure limit holds simultaneously at all starting sites and the mean convergence is at each fixed site.

**Random free energy** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §2.1, (2.1), Proposition 2.1 and Lemmas 2.2–2.3, p. 9, and reference [43], p. 44 · arXiv 1708.03713v4 · §2.1, Proposition 2.1 and Lemmas 2.2–2.3, pp. 7–8 · Section 2.1 occupies pp. 9–10 in print and pp. 7–9 in the preprint.

Bates obtains almost sure convergence and convergence in Lᵖ for every finite p ≥ 1 under exponential moments at both signs. He credits Liu and Watbled, Theorem 1.4, and explains the change of walk. The library uses a possibly smaller opposite exponential moment for almost sure convergence at all starts and convergence in mean at each fixed start.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Earlier simple walk comparison** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text

Proposition 2.5, p. 710, and §6, pp. 720–721

For a simple symmetric walk and all real exponential moments, the proof conditions at a splitting time and applies Jensen. The expected normalized logarithm is superadditive. The random limit also uses a martingale concentration estimate.

**Concentration used in the random limit** · Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · Published text · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1)

Published version · Theorem 1.4, (1.20), p. 3105, Theorem 6.1, (6.4)–(6.5), p. 3120, and Theorem 6.5, (6.28), p. 3123 · arXiv 0812.1719v1 · Theorem 1.4, (1.20), p. 4, Theorem 6.1, p. 16, and Theorem 6.5, p. 18 · The two-sided tail bound retains number (1.20). The centered convergence statement is (6.28) in print.

Bates cites Theorem 1.4 for concentration. Its choice of power one requires a fixed full two-sided exponential moment. For the simple walk Theorem 6.5 controls the centered logarithm divided by duration. Convergence of its expectation per step is a different argument.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

## Proof idea

The exponential moment bound for the centered logarithm makes its fluctuation per step tend to zero almost surely and in mean. Add back the convergent expectations. There are only countably many starting sites, so the almost sure conclusion holds simultaneously at all of them.

## Lean implementation

The library uses earlier concentration arguments adapted from Google DeepMind’s formal-papers project and its own work on countable endpoint sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.json)
