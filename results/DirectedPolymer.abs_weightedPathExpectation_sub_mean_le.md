# Theorem 17.12 · Error bound for replacing the first increments

[Numbered index](../numbers.html#n17.12) · [DP, Theorem 17.12]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.abs_weightedPathExpectation_sub_mean_le
```

[Dependency map](../maps/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.html) · [Text](../maps/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md) · [Data](../maps/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.json)

## Mathematical statement

**Assumptions**

Use independent nonnegative, integrable site weights of mean one. Check the measurability and bounds on the functions of the path in the statement.

For independent nonnegative mean-one weights, a measurable function taking values in [0,1] and m ≤ N, compare its weighted expectation at N with its reference mean times the partition function at N. The mean absolute error is bounded by the mean absolute change in the partition function from m to N plus the mean absolute change in the function on replacing the first m increments independently.

## Comparison with the literature

**Related argument**

The comparison with Lacoin and Berger uses replacement of initial increments. The passage from a weighted path expectation to a normalized one needs its own bound.

[Compare by topic](../comparisons.html#n17.12)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.

## Scope

- The expectations here are weighted integrals under the reference law. They have not been divided by the partition function.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InvariancePrinciple.B1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem abs_weightedPathExpectation_sub_mean_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (w : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun w P)
  (hInt : ∀ j, Integrable (w j) P) (hPos : ∀ j, ∀ᵐ η ∂P, 0 ≤ w j η)
  (hMean : ∀ j, (∫ η, w j η ∂P) = 1) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N)
    (F : (ℕ → LatticeSite d) → ℝ) (hF : Measurable F)
    (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1),
  let R := referenceWalkIncrementLaw p
  let W := fun η n f => weightedPathExpectation p (fun j => w j η) x n f
  (∫ η, |W η N F - (∫ b, F b ∂R) * W η N (fun _ => 1)| ∂P) ≤
    (∫ η, |W η N (fun _ => 1) - W η m (fun _ => 1)| ∂P) +
    ∫ z, |F z.1 - F (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R)
)
```

## Related results

- [Theorem 17.11 · Probabilities of initial segments under the finite-volume polymer law](../results/DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.md) · Invariance principles and Brownian motion
- [Theorem 17.13 · Uniform comparison with the reference walk for future increments](../results/DirectedPolymer.polymerExpectation_future_increments_uniform.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.12] · `\cite[Theorem~17.12]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.12 in the bibliography](../bibliography.html?q=17.12)

- [Q. Berger · Theorem 2.24 and Lemma 2.25 (Ber26)](../bibliography.html#Ber26-r2)
- [Hubert Lacoin · Lemma 2.1 (Lac25)](../bibliography.html#Lac25-r3)

Lacoin’s comparison and Berger’s exposition use the effect of replacing the initial increments. The weighted expectation and its normalized version require different estimates. The functions and the scale must satisfy the stated bounds.

**Transfer argument** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · Lemma 2.1, (2.1)–(2.5), p. 4, and §2.3, (2.9), p. 5 · arXiv 2410.07068v2 · §1.4, Proposition 1.2, (2), p. 2, and §§2.1–2.3, pp. 3–4 · The correlation proof is on p. 4 of the journal and p. 3 of the preprint. The weighted expectation is unnormalized.

For a measurable function with values between zero and one, Lacoin bounds the mean absolute change of its weighted expectation by the mean absolute change of the partition function. Here replacing the first increments independently also controls the difference from the reference mean times the partition function.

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

At time m, replace the first m increments in F by independent copies, keeping the original increments in the weights. For each fixed environment, the modified function is then independent of the weights up to time m. The mean absolute change in F bounds the error at that time. Let a be the reference mean of F. In the bound for the error at time N, the absolute changes in the weighted integrals of F and 1 − F from m to N have coefficients 1 − a and a, respectively. Apply Theorem 17.10 to compare each function with the constant function one. This bounds each mean absolute change by that of the partition function. The coefficients sum to one, so this bound enters only once.

## Lean implementation

The product correlation estimate uses the general Harris inequality retained from Critical2DKPZ, with earlier Lattice-Probability credit to Ahmed Bou-Rabee and the formal-math contributors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.json)
