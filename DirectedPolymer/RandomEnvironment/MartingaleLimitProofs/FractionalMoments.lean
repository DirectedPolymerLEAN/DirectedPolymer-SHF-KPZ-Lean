module

public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.Convergence
public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.FractionalAnalysis

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.MartingaleLimits
public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem integral_to_extended_fractional_moment (A : Ω → ℝ≥0∞) (θ : ℝ) (hθ : 0 < θ)
    (hfin : ∀ᵐ η ∂P, A η ≠ ∞)
    (hi : Integrable (fun η => (A η).toReal ^ θ) P) :
    ENNReal.ofReal (∫ η, (A η).toReal ^ θ ∂P) = (∫⁻ η, (A η) ^ θ ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg θ)]
  apply lintegral_congr_ae
  filter_upwards [hfin] with η hη
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ.le, ENNReal.ofReal_toReal hη]

theorem normalizedPointToPlanePartitionFunction_fractional_moments_tendsto : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1),
  UniformIntegrable (fun n : ℕ => fun η : Ω => ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) ^ θ) 1 P ∧
  (∀ n : ℕ, (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ^ θ ∂P) < ∞) ∧
  (∫⁻ η, (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) ^ θ ∂P) < ∞ ∧
  Tendsto (fun n : ℕ => ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ^ θ ∂P) atTop
    (𝓝 (∫⁻ η, (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) ^ θ ∂P))
) := by
  intro d Ω _ p ν _ β hExp P _ ω hMeas hIndep hLaw x θ hθ0 hθ1
  let W := fun (n : ℕ) (η : Ω) => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 n (Nat.zero_le n) x
  let L := fun η : Ω => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x
  have hm (n : ℕ) := normalizedPointToPlanePartitionFunction_first_moment
    p ν β hExp P ω hMeas hIndep hLaw 0 n (Nat.zero_le n) x
  have hr := real_first_moments W (fun n => (hm n).1) (fun n => (hm n).2.1)
  have hb := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
    p ν β hExp P ω hMeas hIndep hLaw x
  have hlim : ∀ᵐ η ∂P, Tendsto (fun n => (W n η).toReal) atTop (𝓝 (L η).toReal) := by
    filter_upwards [hb.2.2.2] with η hη
    exact (ENNReal.tendsto_toReal hη.1).comp hη.2
  have hc := fractional_integrals_tendsto (fun n η => (W n η).toReal) (fun η => (L η).toReal)
    hr.1 (fun _ _ => ENNReal.toReal_nonneg) hr.2.1 hlim θ hθ0 hθ1
  have he (n : ℕ) := integral_to_extended_fractional_moment (W n) θ hθ0 (hr.2.2 n) (hc.2.1 n)
  have hle := integral_to_extended_fractional_moment L θ hθ0
    (hb.2.2.2.mono (fun _ h => h.1)) hc.2.2.1
  refine ⟨hc.1, ?_, ?_, ?_⟩
  · intro n
    change (∫⁻ η, (W n η)^θ ∂P) < ∞
    rw [← he n]
    exact ENNReal.ofReal_lt_top
  · change (∫⁻ η, (L η)^θ ∂P) < ∞
    rw [← hle]
    exact ENNReal.ofReal_lt_top
  · have ht := ENNReal.tendsto_ofReal hc.2.2.2
    simp_rw [he, hle] at ht
    exact ht

end
end DirectedPolymer.Internal.MartingaleLimits
