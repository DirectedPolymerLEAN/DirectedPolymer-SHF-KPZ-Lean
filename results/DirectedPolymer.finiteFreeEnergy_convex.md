# Theorem 5.35 · Convexity of finite-volume free energy before normalization

[Numbered index](../numbers.html#n5.35) · [DP, Theorem 5.35]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.finiteFreeEnergy_convex
```

[Dependency map](../maps/DirectedPolymer.finiteFreeEnergy_convex.html) · [Text](../maps/DirectedPolymer.finiteFreeEnergy_convex.md) · [Data](../maps/DirectedPolymer.finiteFreeEnergy_convex.json)

## Mathematical statement

**Assumptions**

For integrable disorder put Fₙ = E[log Wₙ]/n and fₙ = Fₙ + λ for n ≥ 1. Write F and f for the corresponding limits.

Assume integrable disorder. For each fixed positive duration N and starting site, the unnormalized finite-volume free energy f_(N) is convex on the domain of finite exponential moments. The two inverse temperatures can have either sign.

## Comparison with the literature

**Deduction**

Convexity applies before subtracting the one-site log moment. This distinction matters when bounding the variation after normalization.

[Compare by topic](../comparisons.html#n5.35)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.
- For two independent copies of the reference walk, rⱼ is the probability of a meeting at time j. G sums rⱼ over j ≥ 1 and excludes time zero. The variance of Y is σ(β)².

## Scope

- Convexity here concerns fₙ and f. The uniform limit holds on the specified admissible closed interval. Vanishing F at a critical point does not determine the disorder phase.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FreeEnergyAndL2.A1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergyAndL2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem finiteFreeEnergy_convex : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
  (x : LatticeSite d) (N : ℕ+)
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
  (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
  let t := a * β₁ + b * β₂
  let e : Integrable (fun r : ℝ => Real.exp (t * r)) ν :=
    convex_integrableExpSet (X := id) (μ := ν) (x := β₁) (y := β₂)
      hExp₁ hExp₂ ha hb hab
  let F := fun (β : ℝ) (eβ : Integrable (fun r : ℝ => Real.exp (β * r)) ν) =>
    normalizedFiniteFreeEnergy p ν β eβ hAbs P ω hLaw hIndep x N
  F t e + cgf id ν t ≤
    a * (F β₁ hExp₁ + cgf id ν β₁) + b * (F β₂ hExp₂ + cgf id ν β₂)
)
```

## Related results

- [Theorem 5.28 · Limit, supremum and bounds for normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_characterization.md) · Free energy and critical points
- [Theorem 5.32 · Monotonicity of normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le.md) · Free energy and critical points
- [Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · Changes of measure and coarse graining
- [Theorem 5.36 · Convexity of limiting free energy before normalization](../results/DirectedPolymer.freeEnergy_convex.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.35] · `\cite[Theorem~5.35]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.35 in the bibliography](../bibliography.html?q=5.35)

- [Erik Bates · §2.1, Proposition 2.1, p. 9, and proof of Proposition 2.4, p. 11 (Bat18)](../bibliography.html#Bat18-sl)
- [Francis Comets, Nobuo Yoshida · Equation (3.8) and Theorem 3.2(b) (CY06)](../bibliography.html#r-energy)

Use convexity for the unnormalized free energy. Subtract the one-site log moment only after making the convex comparison. Passing to an endpoint requires admissibility there.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Convexity** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §2.1, Proposition 2.1, p. 9, and proof of Proposition 2.4, p. 11 · arXiv 1708.03713v4 · §2.1, Proposition 2.1, p. 7, and proof of Proposition 2.4, p. 10 · Proposition 2.4 is on p. 11 in print. The argument begins on p. 10 of the preprint.

The proof uses convexity before the annealed term is subtracted. The library treats admissible real parameters, including endpoints. Convexity of the normalized difference does not follow.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

## Proof idea

Fix the two parameters and their convex combination. For almost every environment the original partition functions at these parameters are finite exponential moments of the path energy. Convexity of the log moment generating function gives the inequality before averaging. Take expectations and divide by the duration.

## Lean implementation

The proofs combine the library’s phase, second-moment and free-energy results. The source notes record the earlier companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.finiteFreeEnergy_convex.json)
