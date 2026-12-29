module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

lemma weak_of_integrable_sup {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) :
    let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β e
      (fun j => ω j ζ) 0 n (Nat.zero_le n) x
    (∫⁻ ζ, ⨆ n : ℕ, W n ζ ∂P) < ∞ → WeakDisorder p ν β e P ω x := by
  intro W h
  rw [CriticalInverseTemperature.weak_iff_not_strong p ν β e P ω hi hl x]
  intro hs
  obtain ⟨f, hm, hf, hν, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have ha (n : ℕ) : AEMeasurable (W n) P ∧ (∫⁻ ζ, W n ζ ∂P) = 1 := by
    have hw := normalizedPointToPlanePartitionFunction_first_moment
      p ν β e P f hm hf hν 0 n (Nat.zero_le _) x
    have heq : W n =ᵐ[P] fun ζ => normalizedPointToPlanePartitionFunction p ν β e
        (fun j => f j ζ) 0 n (Nat.zero_le _) x := by
      filter_upwards [he] with ζ hz
      simp only [W,hz]
    exact ⟨hw.1.aemeasurable.congr heq.symm, (lintegral_congr_ae heq).trans hw.2.1⟩
  have ht := tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0)
    (fun ζ => ⨆ n, W n ζ) (fun n => (ha n).1)
    (fun n => ae_of_all _ fun ζ => le_iSup (fun j => W j ζ) n) h.ne hs
  have h1 : Tendsto (fun n => ∫⁻ ζ, W n ζ ∂P) atTop (𝓝 (1:ℝ≥0∞)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ha n).2.symm)
  have := tendsto_nhds_unique h1 ht
  simp at this

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
