module

public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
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

theorem normalizedFiniteFreeEnergy_eq_of_iid_laws_proof : (
∀ {d : ℕ+} {Ω : Type u} {Ξ : Type v}
  [MeasurableSpace Ω] [MeasurableSpace Ξ]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
  (Q : Measure Ξ) [IsProbabilityMeasure Q]
  (ξ : (ℕ+ × LatticeSite d) → Ξ → ℝ)
  (hLaw' : ∀ j, IdentDistrib (ξ j) id Q ν) (hIndep' : iIndepFun ξ Q)
  (x y : LatticeSite d) (N : ℕ+),
  normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N =
    normalizedFiniteFreeEnergy p ν β hExp hAbs Q ξ hLaw' hIndep' y N
) :=
by
  intro d Ω Ξ instΩ instΞ p ν instν β hExp hAbs P instP ω hLaw hIndep Q instQ ξ hLaw' hIndep' x y N
  rw [DirectedPolymer.Internal.FreeEnergy.normalizedFiniteFreeEnergy_eq_origin p ν β hExp hAbs P ω hLaw hIndep x N,
    DirectedPolymer.Internal.FreeEnergy.normalizedFiniteFreeEnergy_eq_origin p ν β hExp hAbs Q ξ hLaw' hIndep' y N]
  unfold normalizedFiniteFreeEnergy
  apply congrArg (· / (N : ℝ))
  have hdist := (DirectedPolymer.Internal.FreeEnergy.identDistrib_concentration_field ν P ω hLaw hIndep).trans
    (DirectedPolymer.Internal.FreeEnergy.identDistrib_concentration_field ν Q ξ hLaw' hIndep').symm
  have hf : Measurable (fun η : (ℕ+ × LatticeSite d) → ℝ =>
      Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp η 0 (N : ℕ) (Nat.zero_le _) 0).toReal)) :=
    ((normalized_partitionFunctions_measurable p ν β hExp
      (fun j (η : (ℕ+ × LatticeSite d) → ℝ) => η j) 0 (N : ℕ) (Nat.zero_le _)
      (fun j _ _ => measurable_pi_apply j) 0).2).ennreal_toReal.log
  exact (hdist.comp hf).integral_eq

end
end DirectedPolymer.Internal.FreeEnergyLimits
