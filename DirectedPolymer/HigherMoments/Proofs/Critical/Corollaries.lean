module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Assembly
public import DirectedPolymer.HigherMoments.Proofs.Critical.MomentConsequences
import Mathlib.Tactic.Linarith

/-! The critical higher moment implies weak disorder through the already proved
arbitrary-walk moment criterion. Weak and strong disorder have disjoint limits. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.HigherMoments.Critical
public section

theorem critical_weak_disorder : (
∀ {d : ℕ+} (_hd3 : 3 ≤ (d : ℕ))
  {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) ≤ 1 →
    WeakDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x
) := by
  intro d hd3 Ω _ ν _ β hExp P _ ω hI hLaw x hThreshold
  obtain ⟨γ, hγ, _, C, _, hmom⟩ := critical_moment_bound d hd3
  have hq : 1 < 1 + γ := lt_add_of_pos_right 1 hγ
  apply higher_moment_weakDisorder (simpleSymmetricStepDistribution d)
    ν β hExp P ω hI hLaw x (1 + γ) hq (ENNReal.ofReal C) ENNReal.ofReal_ne_top
  intro N
  obtain ⟨hint, hbound⟩ := hmom ν β hExp hThreshold Ω P ω hI hLaw
    0 N (Nat.zero_le _) x
  exact lintegral_rpow_le_of_real_moment P _ (1 + γ) C (zero_lt_one.trans hq).le
    (fun z => simple_partition_finite ν β hExp _ _ _ _ _) hint hbound

theorem critical_strong_disorder_condition : (
∀ {d : ℕ+} (_hd3 : 3 ≤ (d : ℕ))
  {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  StrongDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x →
    1 < normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d)
) := by
  intro d hd3 Ω _ ν _ β hExp P _ ω hI hLaw x hStrong
  by_contra hNot
  have hThreshold : normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) ≤ 1 :=
    le_of_not_gt hNot
  have hWeak := critical_weak_disorder hd3 ν β hExp P ω hI hLaw x hThreshold
  exact weak_strong_disorder_false (simpleSymmetricStepDistribution d)
    ν β hExp P ω x hWeak hStrong

end
end DirectedPolymer.Internal.HigherMoments.Critical
