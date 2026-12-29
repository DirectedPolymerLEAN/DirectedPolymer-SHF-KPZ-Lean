module
public import Mathlib.Probability.Martingale.OptionalSampling
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
public import DirectedPolymer.Frozen.MartingaleLimits.AlmostSureConvergence
public import DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedPointToPlaneRealMartingaleVersion
public import DirectedPolymer.StoppedMoments.Providers.Support.CrossingValue
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPlanePartitionFunctionZeroDuration
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.StoppedMoments.B1
public import DirectedPolymer.Frozen.StoppedMoments.B2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.FirstCrossings.Proofs
public section

theorem A1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (A : ℝ) (hA : 1 < A) (N : ℕ),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let τ := firstCrossingTime W (ENNReal.ofReal A)
  let H := valueAtFirstCrossing W (ENNReal.ofReal A)
  (∫⁻ ζ in {η | τ η ≤ (N : WithTop ℕ)}, H ζ ∂P) +
    (∫⁻ ζ in {η | (N : WithTop ℕ) < τ η}, W N ζ ∂P) = 1
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x A _ N W τ H
  obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  obtain ⟨M, _, hn, hmean, hmart, hM⟩ :=
    exists_real_martingale_version_normalizedPointToPlanePartitionFunction p ν β e P f hm hf hνf x
  let V := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β e
    (fun i => f i ζ) 0 n (Nat.zero_le n) x
  let a := ENNReal.ofReal A
  let σ := firstCrossingTime V a
  let F := disorderFiltration f hm
  have hs : IsStoppingTime F σ :=
    isStoppingTime_firstCrossingTime_normalizedPointToPlane p ν β e f hm x a
  have heq : ∀ᵐ ζ ∂P, τ ζ = σ ζ ∧ ∀ n, W n ζ = ENNReal.ofReal (M n ζ) := by
    filter_upwards [he, hM] with ζ hz hMζ
    have hv (n) : W n ζ = V n ζ := by simp only [W,V,hz]
    exact ⟨by simp only [τ,σ,firstCrossingTime,hittingAfter,hv,a],
      fun n => (hv n).trans (hMζ n).symm⟩
  let X := stoppedValue M (fun ζ => min (σ ζ) (N : WithTop ℕ))
  have hx : X =ᵐ[P] P[M N | hs.measurableSpace] := by
    have h := hmart.stoppedValue_min_ae_eq_condExp (isStoppingTime_const F N) hs
      (n := N) (fun _ => le_rfl)
    rw [stoppedValue_const] at h
    exact h
  have hxint : Integrable X P := integrable_condExp.congr hx.symm
  have hx0 : 0 ≤ᵐ[P] X := ae_of_all P fun ζ => hn _ ζ
  let S := {ζ | σ ζ ≤ (N : WithTop ℕ)}
  have hS : MeasurableSet S := F.le N _ (hs.measurableSet_le N)
  have ha : {ζ | τ ζ ≤ (N : WithTop ℕ)} =ᵐ[P] S := by
    filter_upwards [heq] with ζ h
    simp [S,h.1]
  have hb : {ζ | (N : WithTop ℕ) < τ ζ} =ᵐ[P] Sᶜ := by
    filter_upwards [heq] with ζ h
    simp [S,h.1]
  rw [setLIntegral_congr ha, setLIntegral_congr hb]
  have htot : (∫⁻ ζ, ENNReal.ofReal (X ζ) ∂P) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hxint hx0, integral_congr_ae hx,
      integral_condExp hs.measurableSpace_le, hmean, ENNReal.ofReal_one]
  refine Eq.trans ?_ ((lintegral_add_compl _ hS).trans htot)
  congr 1
  · apply setLIntegral_congr_fun_ae hS
    filter_upwards [heq] with ζ h hz
    change σ ζ ≤ (N : WithTop ℕ) at hz
    obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hz)
    exact ((firstCrossingTime_and_valueAtFirstCrossing W a ζ).2.2.2 j
      (h.1.trans hj.symm)).trans (by dsimp only [X, stoppedValue]; rw [min_eq_left hz,← hj, h.2]; rfl)
  · apply setLIntegral_congr_fun_ae hS.compl
    filter_upwards [heq] with ζ h hz
    have hz' : (N : WithTop ℕ) < σ ζ := lt_of_not_ge hz
    dsimp only [X, stoppedValue]
    rw [min_eq_right hz'.le,h.2]
    rfl

end
end DirectedPolymer.Internal.FirstCrossings.Proofs
