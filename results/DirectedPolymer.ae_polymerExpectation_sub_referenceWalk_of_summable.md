# Theorem 17.33 · Almost sure decay of the error in polymer expectations under summability assumptions

[Numbered index](../numbers.html#n17.33) · [DP, Theorem 17.33]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable
```

[Dependency map](../maps/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.html) · [Text](../maps/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md) · [Data](../maps/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.json)

## Mathematical statement

**Assumptions**

Fix the starting site and an admissible β. The disorder variables are independent and identically distributed. For each n, let Fₙ be a measurable function of the increments. Assume that the functions are uniformly bounded. Choose a nonnegative integer m(n) for each n.

Let Wₙ be the normalized partition function with free endpoint and W∞ its limit. Assume that the sum over n of E[|W_{m(n)} − W∞|] is finite, with expectation over the disorder. For each n, replace the first m(n) increments, indexed by 0 ≤ i < m(n), by the corresponding increments of an independent reference walk. Assume that the mean absolute change in Fₙ, averaged over the two walks, is also summable over n. Then almost surely, as n tends to infinity, the absolute difference between the polymer and reference walk expectations of Fₙ tends to zero uniformly over all finite terminal times.

## Comparison with the literature

**Deduction · Uniformity**

The two summability hypotheses give almost sure convergence uniformly over all finite terminal times. A bound tending to zero in expectation alone would give no such full-sequence implication.

[Compare by topic](../comparisons.html#n17.33)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- Both series are required to converge. The cutoff may vary with n. The terminal time ranges over all nonnegative integers.
- There is no separate weak disorder hypothesis in this statement.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.AlmostSureInvariance.B1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem ae_polymerExpectation_sub_referenceWalk_of_summable : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let R := referenceWalkIncrementLaw p
  let W := fun (n : ℕ) η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
  let Wlim := fun η =>
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
  ∀ (F : ℕ → (ℕ → LatticeSite d) → ℝ) (hF : ∀ n, Measurable (F n))
    (hBound : ∃ C : ℝ, ∀ n b, |F n b| ≤ C) (m : ℕ → ℕ)
    (hW : (∑' n, ∫⁻ η, ENNReal.ofReal |W (m n) η - Wlim η| ∂P) < ∞)
    (hReplace : (∑' n, ∫⁻ z, ENNReal.ofReal
      |F n z.1 - F n (fun i => if i < m n then z.2 i else z.1 i)| ∂(R.prod R)) < ∞),
    ∀ᵐ η ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ,
      |polymerExpectation p (w η) x N (F n) - (∫ b, F n b ∂R)| < ε
)
```

## Related results

- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.33] · `\cite[Theorem~17.33]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.33 in the bibliography](../bibliography.html?q=17.33)

- [Francis Comets, Quansheng Liu · §2.1, Proposition 2.1, (17)–(19), p. 317 (CL17)](../bibliography.html#CL17-sh)
- [Francis Comets, Nobuo Yoshida · Theorem A and § 5 (CY06)](../bibliography.html#r-as)
- [Hubert Lacoin · Theorem 1.1, (1.3), §1.3, (1.5)–(1.6), p. 2, and Lemma 2.1, p. 4 (Lac25)](../bibliography.html#Lac25-sb)

Pass from summable errors to almost sure convergence. A rate of approximation of the partition function supplies such errors along the chosen sequence. The second-moment regime provides a separate way to obtain the rate.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

Theorem 5.1, (5.2) and Remark 5.1, p. 1759

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Mode of convergence** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · Theorem 1.1, (1.3), §1.3, (1.5)–(1.6), p. 2, and Lemma 2.1, p. 4 · arXiv 2410.07068v2 · Theorem 1.1 and §1.3, p. 2, and Lemma 2.1, p. 3 · Both versions give the almost sure conclusion along a subsequence.

Lacoin obtains convergence in probability and then almost sure convergence along a subsequence. The full-sequence assertions here require an additional rate or summability argument. The transfer method alone gives no such rate.

**Rate comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §2.1, Proposition 2.1, (17)–(19), p. 317 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The squared error estimate is for simple symmetric walk under a stronger restriction. This comparison concerns the partition function. The maximal estimates and the path limits use separate arguments.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida · Lacoin · Comets and Liu**. Diffusivity, maximal estimates and rates. Comets and Yoshida, Theorem A, p. 1748, and Theorem 5.1, p. 1759 · Lacoin, Lemma 2.1, p. 4 · Comets and Liu, Proposition 2.1, p. 317. Comparison from the recorded source review. Comets and Yoshida give a collective historical account of the almost sure limit under the strict second-moment condition in Theorem A. Their Theorem 5.1 gives convergence in probability for each fixed bounded continuous function under weak disorder. The almost sure arguments here need additional estimates or summability.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Summability makes the mean partition function error less than one at some cutoff. Under strong disorder the limit would be zero and that error would equal one. Hence weak disorder holds. Rescale the bounded functions to the unit interval. The maximal estimate makes the crossing probabilities summable at each positive threshold. Apply Borel–Cantelli at a sequence of thresholds decreasing to zero to control all terminal times at once. Almost surely the positive partition functions converge to a positive limit, so they have a common positive lower bound. Divide by them and undo the rescaling.

## Lean implementation

The library combines its transfer estimates with its proof of the reference walk limit. See the Donsker implementation credit for the tightness argument.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.json)
