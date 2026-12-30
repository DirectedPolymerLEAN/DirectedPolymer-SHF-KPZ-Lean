# Theorem 17.13 · Uniform comparison with the reference walk for future increments

[Numbered index](../numbers.html#n17.13) · [DP, Theorem 17.13]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerExpectation_future_increments_uniform
```

[Dependency map](../maps/DirectedPolymer.polymerExpectation_future_increments_uniform.html) · [Text](../maps/DirectedPolymer.polymerExpectation_future_increments_uniform.md) · [Data](../maps/DirectedPolymer.polymerExpectation_future_increments_uniform.json)

## Mathematical statement

**Assumptions**

Assume weak disorder at the given starting site and an admissible β in an independent, identically distributed environment.

As m tends to infinity, the mean absolute difference between the polymer and reference walk expectations tends to zero uniformly over all terminal times N and all measurable functions with values in [0,1] that depend only on increments with indices i ≥ m. The mean is taken over the disorder.

## Comparison with the literature

**Related argument · Uniformity**

Lacoin considers events determined by later increments. Integrating over level sets gives the comparison for functions with values between zero and one. The mean absolute error tends to zero uniformly over these functions and the terminal time.

[Compare by topic](../comparisons.html#n17.13)

## Setting and notation

- The polymer law weights the reference walk by the product of the site weights up to the terminal time and divides by the partition function.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The function ignores all increments with indices i < m. The cutoff m tends to infinity. The uniform bound applies to the mean absolute difference for each eligible function and terminal time.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InvariancePrinciple.B2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymerExpectation_future_increments_uniform : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ)
    (F : (ℕ → LatticeSite d) → ℝ) (hF : Measurable F)
    (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1)
    (hAfter : ∀ b b', (∀ i, m ≤ i → b i = b' i) → F b = F b'),
    Integrable (fun η => polymerExpectation p (w η) x N F) P ∧
    (∫ η, |polymerExpectation p (w η) x N F -
      (∫ b, F b ∂referenceWalkIncrementLaw p)| ∂P) < ε
)
```

## Related results

- [Theorem 17.12 · Error bound for replacing the first increments](../results/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md) · Invariance principles and Brownian motion
- [Theorem 17.14 · Comparison of polymer and random walk expectations for functions insensitive to changes in the initial increments](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.13] · `\cite[Theorem~17.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.13 in the bibliography](../bibliography.html?q=17.13)

- [Q. Berger · Theorem 2.24 and Lemma 2.25 (Ber26)](../bibliography.html#Ber26-r2)
- [Hubert Lacoin · Proposition 1.2, equations (1.7)–(1.8) (Lac25)](../bibliography.html#Lac25-r2)

Lacoin’s comparison and Berger’s exposition use the effect of replacing the initial increments. The weighted expectation and its normalized version require different estimates. The functions and the scale must satisfy the stated bounds.

**Transfer argument** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · Proposition A, p. 2, and §1.4, Proposition 1.2, (1.7)–(1.8), p. 3, and §§2.1–2.3, pp. 4–5 · arXiv 2410.07068v2 · §1.4, Proposition 1.2, (2), p. 2, and §§2.1–2.3, pp. 3–4 · The comparison is (1.7) in the journal and (2) in the preprint. The mean is taken before maximizing.

Let W∞ be the limit of the normalized partition function. Lacoin assumes that the event W∞ > 0 has positive probability and conditions on it. By Proposition A this event agrees almost surely with survival. For an event determined by increments after step m, compare its probability under the polymer law and under the reference walk. In (1.7) the conditional mean of the absolute difference tends to zero as m tends to infinity, uniformly over such events and terminal times. Both suprema are outside the expectation. In (1.8) one first averages the polymer probability and then takes the absolute difference from the reference walk probability. Integrating level sets extends this to functions with values between zero and one. In (2.10) use the exceptional event that at least one denominator is at most the cutoff. The library bounds small denominators separately.

**Comparison** · Q. Berger · [Random polymers in random environment: an introduction to disordered systems](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Lecture notes of 16 April 2026](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf)

Theorem 2.24 and Lemma 2.25, printed p. 36 (PDF pp. 40–41, including the proof). See Assumption 2.23

Under Assumption 2.23 the rescaled reference walk converges without centering to a stable Lévy process, including Brownian motion at index two. Berger treats bounded continuous functions on the space of right-continuous paths with left limits in the Skorokhod topology. The polymer expectation converges in probability in weak disorder. The linked result is a step in the argument. The library’s Brownian limit uses centered, linearly interpolated paths and the uniform topology.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Berger · Comets and Yoshida**. Transferring reference walk limits. Lacoin, journal, Theorem 1.1, Proposition 1.2 and Lemma 2.1, pp. 2–4 · Berger, Theorem 2.24 and Lemma 2.25, printed p. 36 (PDF pp. 40–41, including the proof). See Assumption 2.23 · Comets and Yoshida, Theorem 5.1, (5.2)–(5.3), p. 1759. Comparison from the recorded source review. Lacoin bounds the mean absolute discrepancy uniformly over fixed future events and terminal times. The suprema in (1.7) come after expectation. His almost sure conclusion concerns a subsequence. The general transfer uses the stated replacement hypothesis and a reference limit in the given topology.

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

- Q. Berger · [Random polymers in random environment: an introduction to disordered systems](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Lecture notes of 16 April 2026](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Passage](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf#page=40)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Proof idea

For a function of the later increments, replacing the first increments costs nothing. If the terminal time precedes the cutoff, independence gives equality. Otherwise use convergence in mean of the partition functions and positivity of the limit to pass from weighted expectations to ratios, uniformly over the stated functions and times.

## Lean implementation

The product correlation estimate uses the general Harris inequality retained from Critical2DKPZ, with earlier Lattice-Probability credit to Ahmed Bou-Rabee and the formal-math contributors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerExpectation_future_increments_uniform.json)
