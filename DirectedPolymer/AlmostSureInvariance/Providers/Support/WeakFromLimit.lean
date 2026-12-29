module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

public import DirectedPolymer.InvariancePrinciple.Providers.Support.BoundedQuotient
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open DirectedPolymer.Internal.InvariancePrinciple.Proofs
open DirectedPolymer.Internal.InfiniteVolume.Proofs
noncomputable section

open DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs

lemma weakOfOneError : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let W := fun (n : ℕ) η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
  let Wlim := fun η =>
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
  ∀ k, (∫⁻ η, ENNReal.ofReal |W k η - Wlim η| ∂P) < 1 →
    WeakDisorder p ν β hExp P ω x
) := by
  intro d p ν _ β e Ω _ P _ ω hi hl x W Wlim k hk
  apply (DirectedPolymer.Internal.CriticalInverseTemperature.weak_iff_not_strong
    p ν β e P ω hi hl x).mpr
  intro hs
  obtain ⟨_,he,hp⟩ := weightFacts p ν β e P ω hi hl 0 k (Nat.zero_le k) x
  apply (ne_of_lt hk)
  refine Eq.trans (lintegral_congr_ae ?_) he
  filter_upwards [hs,hp] with η hz hf
  have hzero : Wlim η = 0 := by unfold Wlim normalizedPointToPlanePartitionFunctionLowerLimit; rw [hz.liminf_eq]; rfl
  rw [hzero, sub_zero, abs_of_nonneg (show 0 ≤ W k η from ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_toReal hf.2.1.ne

lemma weakOfRate : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let W := fun (n : ℕ) η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
  let Wlim := fun η =>
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
  (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ m : ℕ+,
      (∫⁻ η, ENNReal.ofReal |W (m : ℕ) η - Wlim η| ∂P) ≤
        ENNReal.ofReal (C * Real.rpow (m : ℝ) (-a))) →
  WeakDisorder p ν β hExp P ω x
) := by
  intro d p ν _ β e Ω _ P _ ω hi hl x W Wlim hr
  obtain ⟨a,C,ha,_,hb⟩ := hr
  have ht : Tendsto (fun m : ℕ => C * Real.rpow (m : ℝ) (-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  obtain ⟨m,hm,hq⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  exact weakOfOneError p ν β e P ω hi hl x m
    ((hb ⟨m,hm⟩).trans_lt (ENNReal.ofReal_lt_one.mpr hq))

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
