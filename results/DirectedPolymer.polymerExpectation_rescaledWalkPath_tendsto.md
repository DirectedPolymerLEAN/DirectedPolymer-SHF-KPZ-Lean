# Theorem 17.17 · Finite-volume path limit at a general spatial scale

[Numbered index](../numbers.html#n17.17) · [DP, Theorem 17.17]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto
```

[Dependency map](../maps/DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto.html) · [Text](../maps/DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto.md) · [Data](../maps/DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto.json)

## Mathematical statement

**Assumptions**

Assume weak disorder at the given starting site and an admissible β in an independent, identically distributed environment.

Fix any centering vector. Subtract it from each increment, interpolate the path linearly on [0,1] and divide by a spatial scale tending to positive infinity. Suppose that under the reference walk law the rescaled paths converge in law to μ in the uniform topology. For each bounded continuous function of the rescaled path, its expectation under the finite-volume polymer law converges to its integral against μ in mean absolute error over the disorder, uniformly over terminal times N ≥ n. For N = n convergence also holds in probability.

## Comparison with the literature

**Different hypotheses or conclusions · Uniformity**

Assuming the stated reference walk limit and the hypotheses of the transfer result, the mean absolute error for each fixed bounded continuous function tends to zero uniformly over later horizons.

[Compare by topic](../comparisons.html#n17.17)

## Setting and notation

- The polymer law weights the reference walk by the product of the site weights up to the terminal time and divides by the partition function.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The reference limit may be any probability law on the space of continuous paths. The centering vector need not be the mean increment.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InvariancePrinciple.C3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymerExpectation_rescaledWalkPath_tendsto : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  ∀ (c : Fin (d : ℕ) → ℝ) (scale : ℕ → ℝ) (hScale : Tendsto scale atTop atTop)
    (μ : Measure (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ))) [IsProbabilityMeasure μ]
    (hLimit : ∀ f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ,
      Tendsto (fun n => ∫ b, f (rescaledWalkPath c scale n b) ∂referenceWalkIncrementLaw p)
        atTop (𝓝 (∫ y, f y ∂μ)))
    (f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ),
    let Y := fun n N η => polymerExpectation p (w η) x N (fun b => f (rescaledWalkPath c scale n b))
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
      Integrable (Y n N) P ∧ (∫ η, |Y n N η - (∫ y, f y ∂μ)| ∂P) < ε) ∧
    TendstoInMeasure P (fun n => Y n n) atTop (fun _ => ∫ y, f y ∂μ)
)
```

## Related results

- [Theorem 17.25 · Donsker’s theorem for the centered reference walk](../results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.15 · Transfer of convergence in law from the walk to finite-volume polymer measures](../results/DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk.md) · Invariance principles and Brownian motion
- [Theorem 17.16 · Transfer of convergence in law from the walk to infinite-volume polymer measures](../results/DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk.md) · Invariance principles and Brownian motion
- [Theorem 17.18 · Infinite-volume path limit at a general spatial scale](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.17] · `\cite[Theorem~17.17]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.17 in the bibliography](../bibliography.html?q=17.17)

- [Francis Comets, Nobuo Yoshida · § 5 · (5.1)–(5.3) (CY06)](../bibliography.html#r-scale)
- [Hubert Lacoin · §1.4, Proposition 1.2, (1.7)–(1.8), p. 3, and §§2.1–2.3, pp. 4–5 (Lac25)](../bibliography.html#Lac25-sg)

These are transfer results. The reference path limit is an input. The finite and infinite-volume polymer laws require distinct approximation arguments. A Brownian conclusion additionally needs an invariance principle for the reference walk.

**Transfer argument** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · §1.4, Proposition 1.2, (1.7)–(1.8), p. 3, and §§2.1–2.3, pp. 4–5 · arXiv 2410.07068v2 · §1.4, Proposition 1.2, (2), p. 2, and §§2.1–2.3, pp. 3–4 · The comparison is (1.7) in the journal and (2) in the preprint. The mean is taken before maximizing.

The proof uses a weighted comparison and divides by the partition function on survival. In (2.10) the exceptional event must cover small denominators. The library controls them separately and estimates replacement of a fixed initial segment. Limits for other statistics, scales and infinite volume need the indicated extra steps.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

Theorem 5.1, (5.2) and Remark 5.1, p. 1759

Check the simple symmetric reference law and the moment assumptions before transferring a result.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Berger · Comets and Yoshida**. Transferring reference walk limits. Lacoin, journal, Theorem 1.1, Proposition 1.2 and Lemma 2.1, pp. 2–4 · Berger, Theorem 2.24 and Lemma 2.25, printed p. 36 (PDF pp. 40–41, including the proof). See Assumption 2.23 · Comets and Yoshida, Theorem 5.1, (5.2)–(5.3), p. 1759. Comparison from the recorded source review. Lacoin bounds the mean absolute discrepancy uniformly over fixed future events and terminal times. The suprema in (1.7) come after expectation. His almost sure conclusion concerns a subsequence. The general transfer uses the stated replacement hypothesis and a reference limit in the given topology.

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

- Q. Berger · [Random polymers in random environment: an introduction to disordered systems](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Lecture notes of 16 April 2026](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Passage](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf#page=40)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Proof idea

Replacing a fixed number of increments changes every interpolated position by at most the sum of the sizes of the changes. Dividing by the diverging spatial scale makes this bound vanish in the uniform norm. Apply the transfer of convergence in law to the finite-volume polymer.

## Lean implementation

The product correlation estimate uses the general Harris inequality retained from Critical2DKPZ, with earlier Lattice-Probability credit to Ahmed Bou-Rabee and the formal-math contributors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto.json)
