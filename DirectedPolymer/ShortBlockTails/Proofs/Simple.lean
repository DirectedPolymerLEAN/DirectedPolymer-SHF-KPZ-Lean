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
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

theorem stepMoment (d : ℕ+) :
    ∃ δ : ℝ, 0 < δ ∧ Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ)
      (simpleSymmetricStepDistribution d).toMeasure := by
  refine ⟨1, zero_lt_one, (integrable_const (1 : ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable ?_⟩
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet]
  apply Set.disjoint_left.mpr
  intro z hz
  rw [PMF.mem_support_iff] at hz
  change (if (∑ i : Fin (d : ℕ), (z i).natAbs) = 1 then
    (((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹) else 0) ≠ 0 at hz
  have he : (∑ i : Fin (d : ℕ), (z i).natAbs) = 1 := by
    by_contra h
    exact hz (ite_eq_right h)
  apply not_not.mpr
  change ‖‖z‖ ^ (1 : ℝ)‖ ≤ 1
  rw [Real.rpow_one, norm_norm]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hi := Finset.single_le_sum (f := fun j => (z j).natAbs)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [he] at hi
  rw [Int.norm_eq_abs, abs_le]
  constructor <;> exact_mod_cast (by omega : _)

theorem small_sqrt_of_decay (decay : ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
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
    Filter.atTop (nhds 0)) : (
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
  intro d Ω _ ν _ β hExp P _ ω hIndep hLaw htail
  have hd : 0 < ((d : ℕ) : ℝ) := by exact_mod_cast d.property
  have ht := decay _ ν β hExp P ω hIndep hLaw (stepMoment d) htail
    (1/2) (d : ℕ) (by norm_num) (by norm_num) hd
  obtain ⟨N, hN, h⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (Real.sqrt 2 * 3 ^ (d : ℕ))
      by positivity)))).exists
  refine ⟨⟨N, hN⟩, ?_⟩
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hn' : 0 < (N : ℝ) := by linarith
  let F : Ω → ℝ := fun η => (normalizedPointToPlanePartitionFunction
    (simpleSymmetricStepDistribution d) ν β hExp (fun j => ω j η)
      0 N (Nat.zero_le _) 0).toReal
  change (N : ℝ)^((d : ℕ) : ℝ) * (∫ η, F η ^ (1/2 : ℝ) ∂P) < _ at h
  rw [Real.rpow_natCast] at h
  change (∫ η, Real.sqrt (F η) ∂P) ≤ 1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ (d : ℕ))
  simp only [Real.sqrt_eq_rpow (F _)]
  have hsmall := (le_div_iff₀' (by positivity : 0 < (N : ℝ) ^ (d : ℕ))).mpr h.le
  refine hsmall.trans ?_
  rw [div_div, mul_assoc, ← mul_pow]
  gcongr
  linarith

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
