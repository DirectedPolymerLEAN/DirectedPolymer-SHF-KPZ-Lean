# Theorem 5.8 · Moments of the product density for exponential tilting

[Numbered index](../numbers.html#n5.8) · [DP, Theorem 5.8]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq
```

[Dependency map](../maps/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.html) · [Text](../maps/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.md) · [Data](../maps/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.json)

## Mathematical statement

**Assumptions**

Tilt finitely many coordinates. For the joint-law calculations use independent variables with their prescribed marginal laws. The density is taken with respect to the original probability law.

Write D for the product density for independent coordinates and λⱼ(t) for the logarithm of the exponential moment at t of coordinate j. For any real q, assume these moments are finite at tⱼ and qtⱼ for each selected j. Then D^q is integrable and log E[D^q] is the sum of λⱼ(qtⱼ) − qλⱼ(tⱼ) over the selected coordinates.

## Comparison with the literature

**Related argument**

The cited changes of measure motivate a product density on finitely many coordinates. Its law, its moments and the cost in the fractional moment bound are separate steps.

[Compare by topic](../comparisons.html#n5.8)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Tilting changes the probability law by multiplying by a density. For a finite tilt keep track of the set of coordinates that change.

## Scope

- A negative moment needs an exponential moment in the opposite direction. The uniform quadratic estimate has its own two-sided hypothesis.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.EnvironmentTilts.DensityMoments

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.EnvironmentTilts
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq : (
∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)),
  ∀ (q : ℝ)
    (hqExp : ∀ j ∈ A,
      Integrable (fun x : ℝ => Real.exp ((q * t j) * x)) (ν j)),
  Integrable (fun η => Real.rpow (finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η)) q) P ∧
  (∫ η, Real.rpow (finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η)) q ∂P) =
    Real.exp (∑ j ∈ A, (cgf id (ν j) (q * t j) - q * cgf id (ν j) (t j)))
)
```

## Related results

- [Definition 8.1 · Ratio of the log moment generating function to its argument](../results/Critical2DKPZ.logMGFRatio.md) · Gaussian disorder and logarithms
- [Theorem 7.8 · Hölder’s inequality with a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md) · Changes of measure and coarse graining
- [Definition 7.26 · Tilting the field along a fixed path](../results/DirectedPolymer.pathTiltedDisorderMeasure.md) · Changes of measure and coarse graining
- [Theorem 7.41 · Marginal law of a tilted environment](../results/DirectedPolymer.identDistrib_restrict_finite_environment_tilt.md) · Changes of measure and coarse graining
- [Theorem 5.7 · Independence and one-site laws after tilting](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · Free energy and critical points
- [Theorem 5.9 · Exponential bound on the cost of small tilts](../results/DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.8] · `\cite[Theorem~5.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.8 in the bibliography](../bibliography.html?q=5.8)

- [Matthias Birkner, Rongfeng Sun · (4.14), p. 430 (BS10)](../bibliography.html#BS10-sa)
- [Hubert Lacoin · (1.4), p. 472, (3.6)–(3.8), p. 479, and (3.19)–(3.21), p. 481 (Lac10)](../bibliography.html#Lac10-sc)

Lacoin and Birkner and Sun use particular changes of law. The library computes the density for a finite collection of coordinates. Its moment cost and the estimate obtained by Hölder’s inequality are separate steps.

**Finite exponential tilt** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · (1.4), p. 472, (3.6)–(3.8), p. 479, and (3.19)–(3.21), p. 481 · arXiv 0901.0699v3 · (1.4), p. 1, (3.6)–(3.8), pp. 8–9, and (3.19)–(3.21), pp. 10–11 · The negative tilt in (3.19) requires a negative exponential moment. The positive parameters in (1.4) alone do not guarantee it.

The cost in (3.20) uses a particular negative power of the density. The library computes any real power when both the tilt and the tilt multiplied by the power have finite exponential moments.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

(4.14), p. 430

The authors use Hölder’s inequality with a specific change of law for a walk. Here the density is constructed for a finite collection of coordinates. The finite tilt and moment assumptions are stated separately.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

**M. Birkner and R. Sun**. Annealed vs Quenched Critical Points for a Random Walk Pinning Model. Journal, (4.8)–(4.9), p. 429, (4.14), p. 430, (4.16)–(4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441. Passage checked. Birkner and Sun use a change of law in (4.14). Formula (4.17) counts positive renewal times. Proposition A.1 counts the renewal at zero too. For penalty a this multiplies the transform by exp(−a). That factor tends to one for the decreasing penalties in the proposition. The library also gives explicit finite-time bounds. The paper assumes mass asymptotic to a constant times r⁻². The library also handles a quadratic upper bound. The continuous version is outside this comparison.

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

## Proof idea

Raising the product density to a real power multiplies each tilt parameter in the numerator by that power. Factor the expectation over the independent coordinates and retain the original normalizing constants raised to the same power.

## Lean implementation

Earlier single-site tilts and estimates of the cumulant near zero from the companion were adapted here. See the source notes for the precise changes.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.json)
