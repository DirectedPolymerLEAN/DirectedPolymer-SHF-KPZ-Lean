# Theorem 17.36 · Rate of convergence in mean of Wₙ in the L² regime

[Numbered index](../numbers.html#n17.36) · [DP, Theorem 17.36]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.json)

## Mathematical statement

**Assumptions**

Assume each step coordinate has finite second moment and σ(β)² G < 1 at the given admissible β.

Fix the step law, disorder distribution and parameter under the strict second-moment condition. The mean absolute difference between W_n and W∞ is at most a constant times n^(−1/4) for every positive n. The same constant works for every starting site and every independent environment with the specified common distribution.

## Comparison with the literature

**Weaker assumptions · Different hypotheses or conclusions**

For simple symmetric walk, Proposition 2.1 of Comets and Liu imposes a stricter collision inequality. The ordinary strict second-moment condition gives the stated bound on the mean absolute error here.

[Comets and Liu (2017) · Proposition 2.1](https://doi.org/10.1016/j.jmaa.2017.05.043)

For simple symmetric walk in dimension at least three, Comets and Liu multiply the right side of the strict inequality in their (7) by two divided by the dimension. Under the ordinary strict second-moment condition and finite coordinate second moments the library bounds the mean absolute error by a constant times the inverse fourth root of the duration. Comets and Liu estimate the mean square error. The bound here concerns the mean absolute error.

[Compare by topic](../comparisons.html#n17.36)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- The strict product condition also covers zero weight variance. The displayed implication is sufficient for the conclusion.
- For the rate, finite coordinate second moments are assumptions on the walk. The variance condition concerns the site weights.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.AlmostSureInvariance.C1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_mean_abs_error_le_of_second_moment : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν),
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1 →
  ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (x : LatticeSite d),
      let W := fun (n : ℕ) η =>
        (normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
      let Wlim := fun η =>
        (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
      ∀ m : ℕ+, (∫⁻ η, ENNReal.ofReal |W (m : ℕ) η - Wlim η| ∂P) ≤
          ENNReal.ofReal (C * Real.rpow (m : ℝ) (-(1 / 4 : ℝ)))
)
```

## Related results

- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · Invariance principles and Brownian motion
- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.36] · `\cite[Theorem~17.36]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For a bound on the mean absolute error under the ordinary strict second-moment condition and finite coordinate second moments we use [DP, Theorem 17.36]. Compare the stronger hypothesis for the estimates in Comets and Liu (2017, Proposition 2.1).

~~~tex
For a bound on the mean absolute error under the ordinary strict second-moment condition and finite coordinate second moments we use~\cite[Theorem~17.36]{DirectedPolymer010}. Compare the stronger hypothesis for the estimates in Comets and Liu~\cite[Proposition 2.1]{CometsLiu2017}.
~~~

[Paper and library BibTeX](../citations/theorem-17.36.bib)

## Mathematical sources

[Find Theorem 17.36 in the bibliography](../bibliography.html?q=17.36)

- [Francis Comets, Quansheng Liu · §2.1, Proposition 2.1, (17)–(19), p. 317 (CL17)](../bibliography.html#CL17-sh)
- [Frank Spitzer · Chapter II, §7, P5 and P6, pp. 70–73, especially P6 (3)–(4) and footnote 3 on p. 72 (Spi76)](../bibliography.html#Spi76-sa)

The rate here uses the strict second-moment condition. In the simple walk comparison, Proposition 2.1 of Comets and Liu assumes a stronger bound on the second cumulant difference. The proof here uses a collision estimate in the affine dimension of the step support.

**Rate comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §2.1, Proposition 2.1, (17)–(19), p. 317 · arXiv 1605.05108v2 · Proposition 2.1, (18)–(19), p. 6 · The stronger hypothesis of Proposition 2.1 appears in both editions.

For simple symmetric walk in dimension d ≥ 3 the hypothesis of this proposition is the strict inequality in (7) with its right side multiplied by 2/d. The library obtains a mean absolute error bound under the ordinary strict second-moment condition, using its own mean square estimate.

**Comparison** · Frank Spitzer · [Principles of Random Walk, Chapter II, Harmonic Analysis](https://doi.org/10.1007/978-1-4757-4229-9_2) · [Springer, 2nd edition (1976), 54–104](https://doi.org/10.1007/978-1-4757-4229-9_2) · Book

Chapter II, §7, P5 and P6, pp. 70–73, especially P6 (3)–(4) and footnote 3 on p. 72

Use the lattice generated by differences of possible steps.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida · Lacoin · Comets and Liu**. Diffusivity, maximal estimates and rates. Comets and Yoshida, Theorem A, p. 1748, and Theorem 5.1, p. 1759 · Lacoin, Lemma 2.1, p. 4 · Comets and Liu, Proposition 2.1, p. 317. Comparison from the recorded source review. Comets and Yoshida give a collective historical account of the almost sure limit under the strict second-moment condition in Theorem A. Their Theorem 5.1 gives convergence in probability for each fixed bounded continuous function under weak disorder. The almost sure arguments here need additional estimates or summability.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

If the site weights have zero variance, all normalized partition functions equal one almost surely. Otherwise the strict second-moment inequality forces the collision sum to be finite. The step support then has affine dimension at least three. The mean squared error is therefore bounded by a constant times the reciprocal square root of the duration, with one constant for all starting sites and all independent environments with the prescribed law. Cauchy–Schwarz gives the exponent one quarter for the mean absolute error.

## Lean implementation

This proof uses the library’s collision dimension and mean-square estimates.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.json)
