# Theorem 4.2 · Bounded second moments and convergence in L²

[Numbered index](../numbers.html#n4.2) · [DP, Theorem 4.2]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.json)

## Mathematical statement

**Assumptions**

Fix the starting time m and site x.

The second moments are bounded over all durations if and only if every Wₙ and W∞ belong to L² and ‖Wₙ − W∞‖₂ tends to zero.

## Comparison with the literature

**Deduction**

The uniform second-moment bound gives convergence in mean square. The resulting error formula uses the martingale property.

[Compare by topic](../comparisons.html#n4.2)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- Starting at time m and site x, Wₙ is the walk average of the product of normalized weights Y at the next n arrivals, with free endpoint. The initial site carries no weight. Mₙ = E[Wₙ²] averages over the field.
- W∞ denotes the almost sure limit for the same start. Lean uses the lower limit in the shifted field, and real representatives for L².

## Scope

- The formal conclusion includes square integrability of the finite terms as well as the limit.
- If you have a bound already, start with the first example. If you have the strict inequality σ(β)² G < 1, the second example shows how to obtain the bound.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.L2AndConcentration.BoundedMoments

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.L2AndConcentration
```

## Start from a uniform second-moment bound

If the supremum is already finite, apply the forward implication directly. The three conclusions give square integrability of every finite term, square integrability of the limit and convergence in mean square, in that order. No estimate of meeting probabilities is needed.

```lean
import DirectedPolymer.L2AndConcentration

open MeasureTheory ProbabilityTheory Filter DirectedPolymer
open scoped ENNReal Topology

example {d : ℕ+} {Ω : Type} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m : ℕ) (x : LatticeSite d)
    (hBound :
      let W := fun (n : ℕ) (η : Ω) =>
        normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x
      (⨆ n : ℕ, ∫⁻ η, (W n η) ^ 2 ∂P) < ⊤) :
    let W := fun (n : ℕ) (η : Ω) =>
      normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x
    let Wlim := fun η : Ω =>
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
        (environmentShift m 0 (fun j => ω j η)) x
    (∀ n : ℕ, MemLp (fun η => (W n η).toReal) 2 P) ∧
    MemLp (fun η => (Wlim η).toReal) 2 P ∧
    Tendsto (fun n : ℕ => eLpNorm
      (fun η => (W n η).toReal - (Wlim η).toReal) 2 P) atTop (𝓝 0) := by
  have h :=
    DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2
      p ν β hExp P ω hIndep hLaw m x
  exact h.mp hBound
```

## Combine two public results to prove L² convergence

If you have the strict collision bound instead, first use the sharp criterion to bound the supremum. The last .2 keeps only square integrability of the limit and convergence. Omit .2 to keep square integrability of the finite terms as well.

```lean
import DirectedPolymer.SharpSecondMoments
import DirectedPolymer.L2AndConcentration

open MeasureTheory ProbabilityTheory Filter DirectedPolymer
open scoped ENNReal Topology

variable {d : ℕ+} {Ω : Type} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)

example (m : ℕ) (x : LatticeSite d)
    (hSmall : normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction p < 1) :
    let W := fun (k : ℕ) (η : Ω) =>
      normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
    let Wlim := fun η : Ω =>
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
        (environmentShift m 0 (fun j => ω j η)) x
    MemLp (fun η => (Wlim η).toReal) 2 P ∧
      Tendsto (fun k : ℕ => eLpNorm
        (fun η => (W k η).toReal - (Wlim η).toReal) 2 P) atTop (𝓝 0) := by
  obtain ⟨_, _, _, criterion⟩ :=
    normalizedPointToPlane_second_moment_limit_and_criterion
      p ν β hExp P ω hIndep hLaw m x
  have convergence :=
    normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2
      p ν β hExp P ω hIndep hLaw m x
  exact (convergence.mp (criterion.mpr hSmall)).2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  let M : ℕ → ℝ≥0∞ := fun k => ∫⁻ η, (W k η) ^ 2 ∂P
  (⨆ k : ℕ, M k) < ⊤ ↔
  (∀ k : ℕ, MemLp (fun η => (W k η).toReal) 2 P) ∧
  MemLp (fun η => (Wlim η).toReal) 2 P ∧
  Tendsto (fun k : ℕ => eLpNorm
    (fun η => (W k η).toReal - (Wlim η).toReal) 2 P) atTop (𝓝 0)
)
```

## Related results

- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · Paths and partition functions
- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · Martingales and disorder phases
- [Theorem 4.18 · Mean squared error from the second moment of the limit](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.md) · Second moments and convergence
- [Theorem 4.19 · L² convergence under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.14 · Collision criterion for convergence in L²](../results/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence
- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](../results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 4.2] · `\cite[Theorem~4.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.2 in the bibliography](../bibliography.html?q=4.2)

- [Francis Comets, Quansheng Liu · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sc)
- [Yakov G. Sinai · Assumption (1), Theorems 1 and 3, pp. 175–176 (Sin95)](../bibliography.html#Sin95-sc)
- [Renming Song, Xian Yin Zhou · Return-probability identity (2), p. 281. For the sufficient condition and second-moment estimate see Lemma 1 and its proof, pp. 282–283. (SZ96)](../bibliography.html#SZ96-sa)

Apply the martingale convergence criterion to a uniform second-moment bound. In comparing with Comets and Liu account for the independent initial weight in their convention.

**Martingale comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The paper uses the strict second-moment condition for simple symmetric walk. Bounded second moments imply convergence in mean square. Statements about the limit outside that range require a separate argument.

**Background on the sufficient condition** · Renming Song, Xian Yin Zhou · [A remark on diffusion of directed polymers in random environments](https://doi.org/10.1007/bf02175566) · [Journal of Statistical Physics 85(1-2) (1996), 277–289](https://doi.org/10.1007/bf02175566) · Published text

Return-probability identity (2), p. 281. For the sufficient condition and second-moment estimate see Lemma 1 and its proof, pp. 282–283.

The argument gives a sufficient bound for simple symmetric walk in dimension greater than two. The equivalence here follows from the martingale convergence theorem and the triangle inequality.

**Earlier argument** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf)

Assumption (1), Theorems 1 and 3, pp. 175–176

The proof sums squared norms over selected meeting times for simple walk.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Use the L² martingale convergence theorem. In the reverse direction a convergent sequence has bounded norms.

## Lean implementation

The library uses Mathlib conditional expectation and its own martingale results.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.json)
