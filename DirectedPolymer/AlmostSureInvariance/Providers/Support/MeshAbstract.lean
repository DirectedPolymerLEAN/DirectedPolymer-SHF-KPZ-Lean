module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Tactic
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.MeshTests
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.MeshTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open DirectedPolymer.Internal.InvariancePrinciple.Proofs

lemma meshAbstract {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (w : Ω → (ℕ+ × LatticeSite d) → ℝ)
    (hw : ∀ η j, 0 ≤ w η j)
    (hZ : ∀ᵐ η ∂P, ∀ N : ℕ, 0 < weightedPathExpectation p (w η) x N (fun _ => 1))
    (c : Fin d.val → ℝ) (a : ℕ) (ha : 0 < a)
    (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1,Fin d.val → ℝ))
    (h : ∀ F : C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ) → ℝ,
      (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) → (∃ L, LipschitzWith L F) →
      ∀ᵐ η ∂P, ∀ j N : ℕ → ℕ, Tendsto j atTop atTop →
        Tendsto (fun n => polymerExpectation p (w η) x (N n)
          (fun b => F (rescaledWalkPath c (fun l => Real.sqrt l) ((j n + 1)^a) b))) atTop
          (𝓝 (∫ y, F y ∂(μ : Measure _)))) :
    ∀ᵐ η ∂P, ∀ f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
        |polymerExpectation p (w η) x N
          (fun b => f (rescaledWalkPath c (fun j => Real.sqrt j) n b)) -
          (∫ y, f y ∂(μ : Measure _))| < ε := by
  classical
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  let X := rescaledWalkPath c (fun l => Real.sqrt l)
  have hex (η : Ω) (N : ℕ) : ∃ Q : ProbabilityMeasure (ℕ → LatticeSite d),
      0 < weightedPathExpectation p (w η) x N (fun _ => 1) →
      ∀ F : (ℕ → LatticeSite d) → ℝ,
      (∫ b, F b ∂(Q : Measure _)) = polymerExpectation p (w η) x N F := by
    by_cases hz : 0 < weightedPathExpectation p (w η) x N (fun _ => 1)
    · obtain ⟨Q,hQ⟩ := meshLaw p x (w η) (hw η) N hz
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨⟨referenceWalkIncrementLaw p,inferInstance⟩,fun hpos => (hz hpos).elim⟩
  choose Q eqQ using hex
  have integral_eq (η : Ω) (hz : ∀ N, 0 < weightedPathExpectation p (w η) x N (fun _ => 1))
      (F : C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ) → ℝ) (hc : Continuous F) (n N : ℕ) :
      (∫ y, F y ∂((Q η N).map (X n) : Measure _)) =
        polymerExpectation p (w η) x N (fun b => F (X n b)) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map
      (path_measurable _ _ n).aemeasurable hc.aestronglyMeasurable]
    exact eqQ η N (hz N) _
  let q := fun η j N => (Q η N).map (X ((j+1)^a))
  have ht : ∀ᵐ η ∂P, ∀ j N : ℕ → ℕ, Tendsto j atTop atTop →
      Tendsto (fun n => q η (j n) (N n)) atTop (𝓝 μ) := by
    apply meshTests q μ
    intro F hf hl
    filter_upwards [h F hf hl, hZ] with η hη hz
    intro j N hj
    apply (hη j N hj).congr'
    exact Eventually.of_forall fun n =>
      (integral_eq η hz F hl.choose_spec.continuous _ _).symm
  filter_upwards [ht,hZ] with η hη hz
  intro f
  apply meshUniform
  intro N
  have hlimit := meshTransfer c a ha (Q η) μ hη N
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlimit f).congr'
  exact Eventually.of_forall fun n => integral_eq η hz f f.continuous n (N n)

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
