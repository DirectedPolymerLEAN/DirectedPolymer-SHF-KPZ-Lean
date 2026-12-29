module

public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import DirectedPolymer.FreeEnergy.LimitProofs.RealizationInvariance
public import DirectedPolymer.FreeEnergy.Proofs.Concentration.CanonicalField
public import DirectedPolymer.FreeEnergy.Proofs.SpatialLaw
import Mathlib.Tactic

/-! Named-object consequences of the already certified arbitrary-increment
free-energy development. Reuses the library's iid joint-law and spatial-law proofs. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer.Internal.FreeEnergyLimits
public section

theorem normalizedFreeEnergy_characterization_proof : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  let F : ℝ := normalizedFreeEnergy p ν β hExp hAbs
  (∀ x : LatticeSite d,
    Tendsto (fun N : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs
      P ω hLaw hIndep x N) atTop (nhds F)) ∧
  (∀ (x : LatticeSite d) (N : ℕ+),
    normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N ≤ F) ∧
  β * (∫ r : ℝ, r ∂ν) - cgf id ν β ≤ F ∧ F ≤ 0 ∧
  ∀ G : ℝ,
    (∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs
        P ω hLaw hIndep x N) atTop (nhds G)) → G = F
) :=
by
  intro d Ω instΩ p ν instν β hExp hAbs P instP ω hLaw hIndep
  let P₀ : Measure ((ℕ+ × LatticeSite d) → ℝ) := Measure.infinitePi (fun _ => ν)
  let ω₀ (j : ℕ+ × LatticeSite d) (η : (ℕ+ × LatticeSite d) → ℝ) : ℝ := η j
  have hLaw₀ (j : ℕ+ × LatticeSite d) : IdentDistrib (ω₀ j) id P₀ ν :=
    ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans Measure.map_id.symm⟩
  have hIndep₀ : iIndepFun ω₀ P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
  have hcan := Classical.choose_spec ((exists_unique_normalized_free_energy_limit p ν β hExp hAbs
    P₀ ω₀ hLaw₀ hIndep₀).exists)
  have heq : Classical.choose ((exists_unique_normalized_free_energy_limit p ν β hExp hAbs
      P₀ ω₀ hLaw₀ hIndep₀).exists) = normalizedFreeEnergy p ν β hExp hAbs := rfl
  rw [heq] at hcan
  have hEq (x : LatticeSite d) (N : ℕ+) :=
    normalizedFiniteFreeEnergy_eq_of_iid_laws_proof p ν β hExp hAbs
      P ω hLaw hIndep P₀ ω₀ hLaw₀ hIndep₀ x 0 N
  have hlim (x : LatticeSite d) :
      Tendsto (fun N : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs
        P ω hLaw hIndep x N) atTop (nhds (normalizedFreeEnergy p ν β hExp hAbs)) :=
    (hcan.1 0).congr' (Eventually.of_forall fun N => (hEq x N).symm)
  refine ⟨hlim, ?_, hcan.2.2.1, hcan.2.2.2, ?_⟩
  · intro x N
    exact (hEq x N).trans_le (hcan.2.1 0 N)
  · intro G hG
    exact tendsto_nhds_unique (hG 0) (hlim 0)

end
end DirectedPolymer.Internal.FreeEnergyLimits
