module

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.LimitRecursion

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

variable {d : ℕ+} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)

include hMeas hIndep hLaw

/-- Projection of the terminal limit onto a finite past. -/
theorem lowerLimit_condLExp (n : ℕ) (x : LatticeSite d) :
    condLExp ((disorderFiltration ω hMeas) n) P
      (fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) =ᵐ[P]
      (fun η => (∫⁻ ξ, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
        (fun j => ω j ξ) x ∂P) * normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j η) 0 n (Nat.zero_le n) x) := by
  have hA := (partitionFunctions_measurable_past p ν β hExp ω hMeas 0 n (Nat.zero_le n) x).2
  have hrec := lowerLimit_recursion p ν β hExp P ω hMeas hIndep hLaw n x
  apply (ae_eq_condLExp ((disorderFiltration ω hMeas).le n) P _
    (measurable_const.mul hA) ?_).symm
  intro s hs
  simp only [Pi.mul_apply]
  rw [lintegral_const_mul _ (hA.mono ((disorderFiltration ω hMeas).le n) le_rfl)]
  rw [← lowerLimit_future_sum_setIntegral p ν β hExp P ω hMeas hIndep hLaw n x s hs]
  exact lintegral_congr_ae (ae_restrict_of_ae hrec)

/-- A nonzero mean limit supplies an integrable variable whose projections are W_n. -/
theorem uniformIntegrable_of_mean_lowerLimit_ne_zero (x : LatticeSite d)
    (hc : (∫⁻ η, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (fun j => ω j η) x ∂P) ≠ 0) :
    UniformIntegrable (fun n : ℕ => fun η =>
      (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
        0 n (Nat.zero_le n) x).toReal) 1 P := by
  let L (η : Ω) := normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x
  let c := ∫⁻ η, L η ∂P
  have hL := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β hExp
    P ω hMeas hIndep hLaw x
  have hct : c ≠ ∞ := (hL.2.2.1.trans_lt ENNReal.one_lt_top).ne
  have hcr : c.toReal ≠ 0 := ne_of_gt (ENNReal.toReal_pos hc hct)
  have hint : Integrable (fun η => c.toReal⁻¹ * (L η).toReal) P :=
    hL.2.1.const_mul _
  have hui := hint.uniformIntegrable_condExp
    (fun n : ℕ => (disorderFiltration ω hMeas).le n)
  apply (uniformIntegrable_congr_ae ?_).mp hui
  intro n
  have hp := lowerLimit_condLExp p ν β hExp P ω hMeas hIndep hLaw n x
  have hreal := toReal_condLExp ((disorderFiltration ω hMeas) n) hL.1.aemeasurable hct
  have hscale := condExp_smul (μ := P) c.toReal⁻¹
    (fun η => (L η).toReal) ((disorderFiltration ω hMeas) n)
  filter_upwards [hp, hreal, hscale] with η hpη hrη hsη
  change P[fun ξ => c.toReal⁻¹ * (L ξ).toReal | (disorderFiltration ω hMeas) n] η = _
  change P[fun ξ => c.toReal⁻¹ * (L ξ).toReal | (disorderFiltration ω hMeas) n] η =
    c.toReal⁻¹ * P[fun ξ => (L ξ).toReal | (disorderFiltration ω hMeas) n] η at hsη
  rw [hsη, ← hrη, hpη, ENNReal.toReal_mul]
  exact inv_mul_cancel_left₀ hcr _

 theorem weakDisorder_uniformIntegrable (x : LatticeSite d)
    (hw : WeakDisorder p ν β hExp P ω x) :
    UniformIntegrable (fun n : ℕ => fun η =>
      (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
        0 n (Nat.zero_le n) x).toReal) 1 P := by
  apply uniformIntegrable_of_mean_lowerLimit_ne_zero p ν β hExp P ω hMeas hIndep hLaw x
  intro hc
  have hL := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β hExp
    P ω hMeas hIndep hLaw x
  have hz := (lintegral_eq_zero_iff hL.1).mp hc
  have hpos := (disorderPhases_iff_lowerLimit_proof p ν β hExp P ω hMeas hIndep hLaw x).1.mp hw
  obtain ⟨η, hη, hηp⟩ := (hz.and hpos).exists
  exact hηp.ne' hη

end
end DirectedPolymer.Internal.DisorderPhases
