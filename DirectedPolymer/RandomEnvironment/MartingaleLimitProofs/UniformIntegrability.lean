module

public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.Convergence

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.MartingaleLimits
public section

theorem normalizedPointToPlanePartitionFunction_uniformIntegrable_iff : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  (UniformIntegrable (fun n : ℕ => fun η : Ω => (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) 1 P ↔
    Tendsto (fun n : ℕ => eLpNorm (fun η : Ω =>
      (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal -
      (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal) 1 P) atTop (𝓝 0)) ∧
  (UniformIntegrable (fun n : ℕ => fun η : Ω => (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) 1 P ↔
    (∫⁻ η, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x ∂P) = 1)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hMeas hIndep hLaw x
  let W := fun (n : ℕ) (η : Ω) => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 n (Nat.zero_le n) x
  let L := fun η : Ω => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x
  have hm (n : ℕ) := normalizedPointToPlanePartitionFunction_first_moment
    p ν β hExp P ω hMeas hIndep hLaw 0 n (Nat.zero_le n) x
  have hr := real_first_moments W (fun n => (hm n).1) (fun n => (hm n).2.1)
  have hb := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
    p ν β hExp P ω hMeas hIndep hLaw x
  have hli : Integrable (fun η => (L η).toReal) P := hb.2.1
  have hlim : ∀ᵐ η ∂P, Tendsto (fun n => (W n η).toReal) atTop (𝓝 (L η).toReal) := by
    filter_upwards [hb.2.2.2] with η hη
    exact (ENNReal.tendsto_toReal hη.1).comp hη.2
  have hc := uniform_integrability_criteria (fun n η => (W n η).toReal) (fun η => (L η).toReal)
    hr.1 hli (fun _ _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hr.2.1 hlim
  have he : ENNReal.ofReal (∫ η, (L η).toReal ∂P) = (∫⁻ η, L η ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hli (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [hb.2.2.2] with η hη
    exact ENNReal.ofReal_toReal hη.1
  refine ⟨hc.1, ⟨?_, ?_⟩⟩
  · intro hui
    rw [← he, hc.2.mp hui, ENNReal.ofReal_one]
  · intro hmean
    apply hc.2.mpr
    have ht := congrArg ENNReal.toReal (he.trans hmean)
    simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun _ => ENNReal.toReal_nonneg)),
      ENNReal.toReal_one] using ht

end
end DirectedPolymer.Internal.MartingaleLimits
