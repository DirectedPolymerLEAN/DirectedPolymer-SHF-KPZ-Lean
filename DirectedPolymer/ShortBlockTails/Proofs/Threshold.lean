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
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Analysis.Real.Sqrt
public import DirectedPolymer.ShortBlockTails.Proofs.Block
public import DirectedPolymer.ShortBlockTails.Proofs.Decay
public import DirectedPolymer.ShortBlockTails.Proofs.Simple
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

theorem tendsto_mul_integral_rpow_of_logarithmic_short_block_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure)
  (htail : HasLogarithmicShortBlockTail p ν β hExp P ω)
  (θ r : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (hr : 0 < r),
  Filter.Tendsto (fun N : ℕ => Real.rpow (N : ℝ) r *
    (∫ η, Real.rpow (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 N (Nat.zero_le N) 0).toReal θ ∂P))
    Filter.atTop (nhds 0)
) := by
  exact decay_of_block_estimate @integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail

theorem exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (htail : HasLogarithmicShortBlockTail (simpleSymmetricStepDistribution d)
    ν β hExp P ω),
  ∃ N : ℕ+, (∫ η, Real.sqrt (normalizedPointToPlanePartitionFunction
    (simpleSymmetricStepDistribution d) ν β hExp (fun j => ω j η)
    0 N.val (Nat.zero_le _) 0).toReal ∂P) ≤
      1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ (d : ℕ))
) := by
  exact small_sqrt_of_decay @tendsto_mul_integral_rpow_of_logarithmic_short_block_tail

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
