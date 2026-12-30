# Theorem 4.3 · Uniform second-moment bounds at small inverse temperature

[Numbered index](../numbers.html#n4.3) · [DP, Theorem 4.3]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.json)

## Mathematical statement

**Assumptions**

Assume G is finite and E[exp(aω)] is finite for at least one a > 0. Fix ε > 0.

There exists 0 < b ≤ a/2 such that for each β in [0,b] the weight is defined, σ(β)² G ≤ 1/2 and weak disorder holds at time zero at every x. For each m, x, supₙ Mₙ ≤ 2 and supₙ E[(Wₙ − 1)²] ≤ ε.

## Comparison with the literature

**Deduction · Uniformity**

Continuity near zero gives a common interval of inverse temperatures for the second-moment bounds when the collision sum is finite.

[Compare by topic](../comparisons.html#n4.3)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For each β in the resulting interval, normalize exp(βω) by its expectation and call the result Y. Write σ(β)² for its variance.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Starting at time m and site x, Wₙ is the walk average of the product of normalized weights Y at the next n arrivals, with free endpoint. The initial site carries no weight. Mₙ = E[Wₙ²] averages over the field.
- Weak disorder at x means that from time zero at x the limit is almost surely finite and strictly positive.

## Scope

- Choose b before the probability space, field, time and site. A single positive exponential moment suffices. No negative exponential moment is required.
- The first example keeps every bound. The simple symmetric walk example below it extracts only weak disorder.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PredictiveOverlapAndSecondMoments.B5

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
```

## Keep the full conclusion for any walk with finite G

Choose b before choosing the field, time or site. For a given β in the interval, hExp supplies the exponential moment and hSmall bounds σ(β)² G by 1/2. After choosing the field and start, hWeak gives weak disorder from time zero at x. The other two conclusions bound the second moments and the mean square deviations from one for the chosen start.

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments

open MeasureTheory ProbabilityTheory DirectedPolymer
open scoped ENNReal

example {d : ℕ+} (p : PMF (LatticeSite d))
    (hG : referenceWalkCollisionGreenFunction p < ⊤)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a / 2 ∧
      ∀ β ∈ Set.Icc 0 b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
      normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p ≤ 1 / 2 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
        (_ : iIndepFun ω P) (_ : ∀ j, IdentDistrib (ω j) id P ν)
        (m : ℕ) (x : LatticeSite d),
        let W := fun (k : ℕ) (η : Ω) =>
          normalizedPointToPlanePartitionFunction p ν β hExp
            (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
        WeakDisorder p ν β hExp P ω x ∧
        (⨆ k : ℕ, ∫⁻ η, (W k η) ^ 2 ∂P) ≤ 2 ∧
        (⨆ k : ℕ, ∫⁻ η, ENNReal.ofReal (((W k η).toReal - 1) ^ 2) ∂P) ≤ ENNReal.ofReal ε := by
  obtain ⟨b, hb, hba, hall⟩ :=
    normalizedPointToPlane_uniform_small_beta_and_weakDisorder.{0} p hG ν a ha hExpA ε hε
  refine ⟨b, hb, hba, ?_⟩
  intro β hβ
  obtain ⟨hExp, hSmall, hfield⟩ := hall β hβ
  refine ⟨hExp, hSmall, ?_⟩
  intro Ω _ P _ ω hIndep hLaw m x
  obtain ⟨hWeak, hSecond, hError⟩ := hfield P ω hIndep hLaw m x
  exact ⟨hWeak, hSecond, hError⟩
```

## Specialize to simple symmetric walk in dimension at least three

For simple symmetric walk in dimension at least three, a separate walk estimate gives finite G. This example chooses tolerance one and extracts only weak disorder at time zero. Use the preceding example for the bounds at all starting times.

```lean
import DirectedPolymer.ReferenceWalk.Estimates
import DirectedPolymer.PredictiveOverlapAndSecondMoments

open MeasureTheory ProbabilityTheory DirectedPolymer
open scoped ENNReal

example (d : ℕ+) (hd : 3 ≤ (d : ℕ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) :
    ∃ b : ℝ, 0 < b ∧ ∀ β ∈ Set.Icc 0 b,
      ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
      ∀ x, WeakDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x := by
  have hG := referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top d hd
  obtain ⟨b, hb, _, hall⟩ := normalizedPointToPlane_uniform_small_beta_and_weakDisorder
    (simpleSymmetricStepDistribution d) hG ν a ha hExpA 1 zero_lt_one
  refine ⟨b, hb, ?_⟩
  intro β hβ
  obtain ⟨hExp, _, hmodel⟩ := hall β hβ
  exact ⟨hExp, fun x => (hmodel P ω hIndep hLaw 0 x).1⟩
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_uniform_small_beta_and_weakDisorder : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (hG : referenceWalkCollisionGreenFunction p < ⊤)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (a : ℝ) (ha : 0 < a) (hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν)
  (ε : ℝ) (hε : 0 < ε),
  ∃ b : ℝ, 0 < b ∧ b ≤ a / 2 ∧
  ∀ β ∈ Set.Icc 0 b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p ≤ 1 / 2 ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  WeakDisorder p ν β hExp P ω x ∧
  (⨆ k : ℕ, ∫⁻ η, (W k η) ^ 2 ∂P) ≤ 2 ∧
  (⨆ k : ℕ, ∫⁻ η, ENNReal.ofReal (((W k η).toReal - 1) ^ 2) ∂P) ≤ ENNReal.ofReal ε
)
```

## Related results

- [Theorem 2.2 · Finite collision sum for simple symmetric walks in dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md) · Random walks and collisions
- [Theorem 5.45 · Positivity criterion for the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md) · Free energy and critical points
- [Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · Changes of measure and coarse graining
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · Martingales and disorder phases
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · Second moments and convergence
- [Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · Second moments and convergence
- [Theorem 4.17 · Supremum of the mean squared deviation of Wₙ from one](../results/DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one.md) · Second moments and convergence
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.3] · `\cite[Theorem~4.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.3 in the bibliography](../bibliography.html?q=4.3)

- [Matthias Birkner · Proposition 1 and following paragraph, p. 23, and (4)–(5) (Bir04)](../bibliography.html#Bir04-sa)
- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)

Junk and Lacoin discuss the small-parameter regime after (4). One positive exponential moment gives continuity near zero here. Finite collision mass then permits a common parameter interval and a uniform second-moment bound.

**Comparison** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=2)

Proposition 1 and following paragraph, p. 23, and (4)–(5)

The conditional criterion and the ordinary second-moment criterion have different hypotheses.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**M. Birkner**. A condition for weak disorder for directed polymers in random environment. Electronic Communications in Probability 9 (2004), 22–25 · p. 23, discussion following Proposition 1 · DOI 10.1214/ECP.v9-1104. Comparison with the journal article. For a transient difference walk, the paragraph after Proposition 1 gives the ordinary second-moment criterion in terms of positive-time meetings. Proposition 1 itself conditions on one of the two walks and gives a sufficient condition for weak disorder. Birkner uses a translation-invariant irreducible walk and assumes all real exponential moments of the disorder are finite. If the normalized weight is constant, the second moment is one even for a recurrent difference walk.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Use continuity of the weight moments from the right at zero, then apply the exact mean square bound.

## Lean implementation

The proof uses two arguments on moment continuity adapted from the Path Overlap project. The small-temperature deduction is separate.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.json)
