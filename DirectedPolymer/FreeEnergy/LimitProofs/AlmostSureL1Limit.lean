module

public import DirectedPolymer.FreeEnergy.LimitProofs.Characterization
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer.Internal.FreeEnergyLimits
public section

theorem normalizedFreeEnergy_ae_L1_limit_proof : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hIndep : iIndepFun ω P),
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν) →
  let F : ℝ := normalizedFreeEnergy p ν β hExp hAbs
  let H (x : LatticeSite d) (N : ℕ+) (η : Ω) : ℝ :=
    Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le (N : ℕ)) x).toReal) / (N : ℝ)
  (∀ᵐ η ∂P, ∀ x : LatticeSite d,
    Tendsto (fun N : ℕ+ => H x N η) atTop (nhds F)) ∧
  (∀ (x : LatticeSite d) (N : ℕ+),
    Integrable (fun η => |H x N η - F|) P) ∧
  (∀ x : LatticeSite d,
    Tendsto (fun N : ℕ+ => ∫ η, |H x N η - F| ∂P)
      atTop (nhds (0 : ℝ)))
) :=
by
  intro d Ω instΩ p ν instν β hExp hAbs P instP ω hLaw hIndep hop
  obtain ⟨G, hG, _⟩ := exists_unique_normalized_free_energy_ae_L1_limit
    p ν β hExp hAbs P ω hLaw hIndep hop
  have hchar := normalizedFreeEnergy_characterization_proof p ν β hExp hAbs P ω hLaw hIndep
  have hlim : Tendsto (fun N : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs
      P ω hLaw hIndep 0 N) atTop (nhds G) := by
    simpa only [normalizedFiniteFreeEnergy, integral_div] using hG.1 0
  have heq : G = normalizedFreeEnergy p ν β hExp hAbs :=
    tendsto_nhds_unique hlim (hchar.1 0)
  rw [heq] at hG
  exact ⟨hG.2.1, hG.2.2.1, hG.2.2.2.1⟩

end
end DirectedPolymer.Internal.FreeEnergyLimits
