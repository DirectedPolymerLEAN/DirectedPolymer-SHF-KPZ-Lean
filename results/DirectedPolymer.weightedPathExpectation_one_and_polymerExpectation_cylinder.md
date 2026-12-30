# Theorem 17.11 · Probabilities of initial segments under the finite-volume polymer law

[Numbered index](../numbers.html#n17.11) · [DP, Theorem 17.11]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder
```

[Dependency map](../maps/DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.html) · [Text](../maps/DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.md) · [Data](../maps/DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.json)

## Mathematical statement

**Assumptions**

Fix the walk law, the starting site and β. Assume the disorder variables are independent and identically distributed with a finite exponential moment at β.

Form the normalized exponential weights. Almost surely, for every terminal time N, the denominator in the polymer expectation is positive and equals the normalized partition function. For every n ≤ N, the polymer expectation of the indicator of a prescribed initial segment of length n equals its probability under the finite-volume polymer law.

## Comparison with the literature

**Related argument**

The comparison with Lacoin and Berger uses replacement of initial increments. The passage from a weighted path expectation to a normalized one needs its own bound.

[Compare by topic](../comparisons.html#n17.11)

## Setting and notation

- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- A cylinder event is determined by finitely many initial increments.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InvariancePrinciple.A4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem weightedPathExpectation_one_and_polymerExpectation_cylinder : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  ∀ᵐ η ∂P,
    let ξ := fun j => ω j η
    let w := fun j => (normalizedGibbsFactor ν β hExp ξ j).val
    ∀ (N : ℕ),
      0 < weightedPathExpectation p w x N (fun _ => 1) ∧
      ENNReal.ofReal (weightedPathExpectation p w x N (fun _ => 1)) =
        normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 N (Nat.zero_le _) x ∧
      ∀ (n : ℕ) (hnN : n ≤ N) (a : PathIncrements d (n - 0)),
        ∃ hf : pointToPlanePartitionFunction p (gibbsFactor β ξ)
          0 N ((Nat.zero_le n).trans hnN) x ≠ ∞,
        ENNReal.ofReal (polymerExpectation p w x N
          ({b | ∀ i : Fin (n - 0), b i.val = a i}.indicator (fun _ => 1))) =
          polymerPrefixProbability p (gibbsFactor β ξ) 0 n N (Nat.zero_le _) hnN x hf a
)
```

## Related results

- [Theorem 17.10 · Monotonicity of the mean absolute change in weighted path expectations](../results/DirectedPolymer.weightedPathExpectation_increment_mono.md) · Invariance principles and Brownian motion
- [Theorem 17.12 · Error bound for replacing the first increments](../results/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.11] · `\cite[Theorem~17.11]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.11 in the bibliography](../bibliography.html?q=17.11)

- [Q. Berger · Theorem 2.24 and Lemma 2.25 (Ber26)](../bibliography.html#Ber26-r2)
- [Hubert Lacoin · §§1.1–1.2, (1.1)–(1.3), pp. 1–2 (Lac25)](../bibliography.html#Lac25-sc)

Lacoin’s comparison and Berger’s exposition use the effect of replacing the initial increments. The weighted expectation and its normalized version require different estimates. The functions and the scale must satisfy the stated bounds.

**Path convention** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · §§1.1–1.2, (1.1)–(1.3), pp. 1–2 · arXiv 2410.07068v2 · §1.1 and §1.2, p. 1 · The journal numbers equations by section. The path topology is unchanged.

Lacoin uses a simple symmetric walk with nonnegative, independent, identically distributed mean-one weights. The horizon determines which layers are weighted. General increments require centering when the walk has drift.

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

Sum the weighted reference path probabilities, first over all paths and then over those with a specified prefix. The first sum gives the positive normalizing denominator. Dividing the restricted sum by it gives the finite-volume prefix probability.

## Lean implementation

The product correlation estimate uses the general Harris inequality retained from Critical2DKPZ, with earlier Lattice-Probability credit to Ahmed Bou-Rabee and the formal-math contributors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.json)
