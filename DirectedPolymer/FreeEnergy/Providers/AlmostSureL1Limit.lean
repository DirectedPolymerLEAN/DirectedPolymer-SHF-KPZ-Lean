module

public import DirectedPolymer.RandomEnvironment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Order.Filter.AtTopBot.Basic

public import DirectedPolymer.FreeEnergy.NormalizedFiniteFreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedPointToPointPartitionFunctionMomentSum

public import DirectedPolymer.FreeEnergy.Proofs.AlmostSureL1Limit

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergy
public section


theorem exists_unique_normalized_free_energy_ae_L1_limit : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν) →
  let H (x : LatticeSite d) (N : ℕ+) (η : Ω) : ℝ :=
    Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le (N : ℕ)) x).toReal) / (N : ℝ)
  ∃! F : ℝ,
    (∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => ∫ η, H x N η ∂P) atTop (nhds F)) ∧
    (∀ᵐ η ∂P, ∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => H x N η) atTop (nhds F)) ∧
    (∀ (x : LatticeSite d) (N : ℕ+),
      Integrable (fun η => |H x N η - F|) P) ∧
    (∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => ∫ η, |H x N η - F| ∂P)
        atTop (nhds (0 : ℝ))) ∧
    β * (∫ r : ℝ, r ∂ν) - cgf id ν β ≤ F ∧ F ≤ 0
) := by
  exact exists_unique_free_energy_ae_L1_limit

end
end DirectedPolymer.Internal.FreeEnergy
