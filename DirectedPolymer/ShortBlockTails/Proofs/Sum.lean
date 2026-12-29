module

public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Order.Filter.AtTopBot.Basic
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import DirectedPolymer.ShortBlockTails.Proofs.Spatial
public import DirectedPolymer.ShortBlockTails.Proofs.WalkMoment
public import DirectedPolymer.ShortBlockTails.Proofs.Endpoint
public import DirectedPolymer.Frozen.FreeEnergy.EndpointFractionalMomentCriterion
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

theorem moment_sum_bound :
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (N : ℕ) (hn : 0 < (N : ℝ))
  (δ α s L q : ℝ) (ha : 0 < α) (ha1 : α ≤ 1) (had : α ≤ δ)
  (hδ : Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure)
  (hs : s = ((d : ℕ) : ℝ) + 2) (has : α * L = s) (hl : L * (1-q) = q)
  (hq : 0 < q) (hq1 : q < 1) (hγ : 0 < q + 1/2 * (1-q)),
  let I := ∫ η, (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 N (Nat.zero_le _) 0).toReal ^ (1/2 : ℝ) ∂P
  let S := ∑' y : LatticeSite d, (1 + ‖y‖) ^ (-s)
  let M := ∫ z, 1 + ‖z‖ ^ δ ∂p.toMeasure
  normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw 0 N
    (q + 1/2 * (1-q)) hγ ≤
    ENNReal.ofReal (1 / (N : ℝ)^2 * (1 + (N : ℝ)*M) +
      (N : ℝ) ^ (2*L) * (S * I)) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw N hn δ α s L q ha ha1 had hδ hs has hl hq hq1 hγ I S M
  have hM : 0 ≤ M := integral_nonneg fun z => by dsimp; positivity
  have hI : 0 ≤ I := integral_nonneg fun η => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hS : 0 ≤ S := tsum_nonneg fun y => by positivity
  have hsum : Summable (fun y : LatticeSite d => (1 + ‖y‖)^(-s)) :=
    hs.symm ▸ summable_spatial_weight d
  unfold normalizedPointToPointPartitionFunctionMomentSum
  refine le_trans (ENNReal.tsum_le_tsum (fun y => endpoint_estimate p ν β hExp P ω
    hIndep hLaw N y hn has hl hq hq1)) ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (N : ℝ)^2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ) ^ (2*L)), ENNReal.ofReal_mul hS]
  unfold S
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
  exact add_le_add (mul_le_mul' le_rfl (walk_moment p N ha ha1 had hδ)) le_rfl

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
