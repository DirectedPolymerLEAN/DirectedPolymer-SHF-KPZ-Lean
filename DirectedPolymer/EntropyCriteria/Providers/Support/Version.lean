module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

lemma polymerLaw {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) :
    let W := fun (n : ℕ) (η : Ω) => normalizedPointToPlanePartitionFunction
      p ν β e (fun j => ω j η) 0 n (Nat.zero_le n) x
    (∀ n, AEMeasurable (W n) P) ∧ (∀ n, (∫⁻ η, W n η ∂P) = 1) ∧
    (WeakDisorder p ν β e P ω x ↔ UniformIntegrable (fun n η => (W n η).toReal) 1 P) := by
  intro W
  obtain ⟨f, hm, hf, hν, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let V := fun (n : ℕ) (η : Ω) => normalizedPointToPlanePartitionFunction
    p ν β e (fun j => f j η) 0 n (Nat.zero_le n) x
  have hev (n : ℕ) : W n =ᵐ[P] V n := by
    filter_upwards [he] with η hη
    simp only [W,V,hη]
  have hv (n : ℕ) := normalizedPointToPlanePartitionFunction_first_moment
    p ν β e P f hm hf hν 0 n (Nat.zero_le n) x
  refine ⟨fun n => (hv n).1.aemeasurable.congr (hev n).symm,
    fun n => (lintegral_congr_ae (hev n)).trans (hv n).2.1, ?_⟩
  rw [(CriticalInverseTemperature.phases_congr p ν β e P ω f he x).1,
    (disorderPhases_iff_uniformIntegrable p ν β e P f hm hf hν x).1]
  exact uniformIntegrable_congr_ae (fun n => (hev n).symm.fun_comp ENNReal.toReal)

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
