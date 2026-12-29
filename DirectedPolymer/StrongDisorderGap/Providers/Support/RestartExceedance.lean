module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartAnalytic
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartLaw
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Based on the private Path Overlap Lean project's StrongDisorderThreshold/
EndpointTail. On the canonical field, choose a single successful level. Its
probability is unchanged by translating the start and changing realizations. -/

lemma restart_exceedance_of_divergence (hDiverge :
    ∀ {d : ℕ+} {Ω : Type 0} [MeasurableSpace Ω]
      (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m : ℕ) (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x)
      (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
      (∫⁻ η, (⨆ L : ℕ, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x) ∂P) = ∞) : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  ∀ ρ : ℝ, 0 < ρ → ∀ U : ℝ, ∃ u : ℝ, 1 < u ∧ U ≤ u ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m : ℕ) (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x),
      ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
        P {η | ENNReal.ofReal u < ⨆ L : ℕ,
          normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x}
) := by
  intro d p ν _ β h hStrict ρ hρ U
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
  obtain ⟨hlQ, hiQ⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  by_cases hS : StrongDisorder p ν β h Q X 0
  · let A (η : ℕ+ × LatticeSite d → ℝ) :=
      ⨆ L : ℕ, normalizedPointToPointPartitionFunctionSupremum p ν β h η 0 L 0
    have hm : Measurable A := Measurable.iSup (fun L => restart_endpoint_measurable p ν β h 0 L 0)
    have htop : (∫⁻ η, A η ∂Q) = ∞ := hDiverge p ν β h Q X hiQ hlQ 0 0 hS hStrict
    obtain ⟨u, hu, hU, htail⟩ := exists_large_power_tail_of_lintegral_eq_top Q A
      hm.aemeasurable htop ρ hρ U
    refine ⟨u, hu, hU, ?_⟩
    intro Ω _ P _ ω hi hl m x _
    exact htail.trans_eq
      ((restart_all_endpoints_law p ν β h P ω hi hl m x).symm.measure_mem_eq
        (s := Set.Ioi (ENNReal.ofReal u)) measurableSet_Ioi)
  · refine ⟨max 2 U, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _),
      le_max_right _ _, ?_⟩
    intro Ω _ P _ ω hi hl m x hStrong
    exact (hS ((disorderPhases_iff_canonical p ν β h P ω hi hl x).2.mp hStrong)).elim

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
