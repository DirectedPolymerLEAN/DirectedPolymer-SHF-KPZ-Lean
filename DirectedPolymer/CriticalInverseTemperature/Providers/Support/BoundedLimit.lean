module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature
@[expose] public section



/-- A bounded observation detects whether the martingale limit vanishes. -/
lemma bounded_test : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  StrongDisorder p ν β hExp P ω x ↔
    Tendsto (fun N : ℕ => ∫⁻ ζ, min (normalizedPointToPlanePartitionFunction
      p ν β hExp (fun j => ω j ζ) 0 N (Nat.zero_le _) x) 1 ∂P)
      atTop (𝓝 0)
) := by
  intro d Ω _ p ν _ β e P _ ω hi hl x
  obtain ⟨f, hm, hf, hν, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let W (n : ℕ) (ζ : Ω) := normalizedPointToPlanePartitionFunction p ν β e
    (fun j => f j ζ) 0 n (Nat.zero_le n) x
  let L (ζ : Ω) := normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun j => f j ζ) x
  have hw (n : ℕ) : Measurable (W n) :=
    (normalizedPointToPlanePartitionFunction_first_moment p ν β e P f hm hf hν
      0 n (Nat.zero_le _) x).1
  obtain ⟨hmL, _, _, ht⟩ :=
    normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β e P f hm hf hν x
  have ht' : Tendsto (fun n : ℕ => ∫⁻ ζ, min (W n ζ) 1 ∂P) atTop
      (𝓝 (∫⁻ ζ, min (L ζ) 1 ∂P)) := by
    apply tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
    · exact fun n => ((hw n).min measurable_const).aemeasurable
    · exact fun n => Eventually.of_forall (fun ζ => min_le_right _ _)
    · simp
    · exact ht.mono fun ζ h => h.2.min tendsto_const_nhds
  have hW : (fun n : ℕ => ∫⁻ ζ, min (normalizedPointToPlanePartitionFunction p ν β e
      (fun j => ω j ζ) 0 n (Nat.zero_le n) x) 1 ∂P) =
      (fun n : ℕ => ∫⁻ ζ, min (W n ζ) 1 ∂P) := by
    funext n
    apply lintegral_congr_ae
    filter_upwards [he] with ζ h
    simp only [W, h]
  rw [hW, (phases_congr p ν β e P ω f he x).2,
      (disorderPhases_iff_lowerLimit p ν β e P f hm hf hν x).2]
  have hi0 : (∫⁻ ζ, min (L ζ) 1 ∂P) = 0 ↔ ∀ᵐ ζ ∂P, L ζ = 0 := by
    rw [lintegral_eq_zero_iff' ((hmL.min measurable_const).aemeasurable)]
    simp only [EventuallyEq, Pi.zero_apply, min_eq_zero, one_ne_zero, or_false, L]
  constructor
  · intro h
    rwa [hi0.mpr h] at ht'
  · intro h
    exact hi0.mp (tendsto_nhds_unique ht' h)

end
end DirectedPolymer.Internal.CriticalInverseTemperature
