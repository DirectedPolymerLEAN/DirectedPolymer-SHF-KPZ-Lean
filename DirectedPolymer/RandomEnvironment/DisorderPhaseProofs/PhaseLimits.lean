module

public import DirectedPolymer.RandomEnvironment.WeakDisorder
public import DirectedPolymer.RandomEnvironment.StrongDisorder
public import DirectedPolymer.MartingaleLimits

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

theorem disorderPhases_iff_lowerLimit_proof : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  (WeakDisorder p ν β hExp P ω x ↔
    ∀ᵐ η ∂P, 0 < normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) ∧
  (StrongDisorder p ν β hExp P ω x ↔
    ∀ᵐ η ∂P, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hMeas hIndep hLaw x
  have hc := (DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
    p ν β hExp P ω hMeas hIndep hLaw x).2.2.2
  simp only [WeakDisorder, StrongDisorder]
  constructor
  · constructor
    · intro h
      filter_upwards [h, hc] with η hη hcη
      obtain ⟨L, hL, hconv⟩ := hη
      have heq := tendsto_nhds_unique hcη.2 hconv
      rw [heq]
      exact ENNReal.ofReal_pos.mpr hL
    · intro h
      filter_upwards [h, hc] with η hη hcη
      refine ⟨(normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal,
        ENNReal.toReal_pos hη.ne' hcη.1, ?_⟩
      simpa only [ENNReal.ofReal_toReal hcη.1] using hcη.2
  · constructor
    · intro h
      filter_upwards [h, hc] with η hη hcη
      exact tendsto_nhds_unique hcη.2 hη
    · intro h
      filter_upwards [h, hc] with η hη hcη
      simpa only [hη] using hcη.2

end
end DirectedPolymer.Internal.DisorderPhases
