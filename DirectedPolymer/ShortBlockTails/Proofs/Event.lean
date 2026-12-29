module

public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import DirectedPolymer.RandomEnvironment.BlockPartitionFunctionExceedanceEvent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Lean.Elab.Tactic.Omega
public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.FirstMoment
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

open DirectedPolymer.Internal.SizeBiasedDisorder.Proofs

theorem density_lower {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → ℝ≥0∞) (A : Set Ω) (hA : NullMeasurableSet A P) (u : ℝ≥0∞)
    (h : ∀ η ∈ A, u ≤ W η) : u * P A ≤ (P.withDensity W) A := by
  rw [withDensity_apply₀ W hA, ← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem₀ hA).mono h)

theorem mul_measure_le_withDensity_of_le_on : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
  (W : Ω → ℝ≥0∞) (A : Set Ω) (hA : MeasurableSet A) (u : ℝ≥0∞),
  (∀ η ∈ A, u ≤ W η) → u * P A ≤ (P.withDensity W) A
) := by
  intro Ω _ P W A hA u
  exact density_lower P W A hA.nullMeasurableSet u

theorem mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) (u : ℝ) (hu : 0 ≤ u),
  let A := {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction
    p ν β hExp (fun j => ω j η) m n hmn x}
  u * P.real A ≤ (sizeBiasedDisorderMeasure p ν β hExp P ω m n hmn x).real A
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m n hmn x u hu A
  let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m n hmn x
  obtain ⟨hW, hmean, _⟩ := partitionFunction_properties p ν β hExp P ω hIndep hLaw m n hmn x
  have := probability_withDensity P W hmean
  have hA : NullMeasurableSet A P := nullMeasurableSet_lt aemeasurable_const hW
  have h := ENNReal.toReal_mono (measure_ne_top (P.withDensity W) A)
    (density_lower P W A hA (ENNReal.ofReal u) (fun η hη => le_of_lt hη))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu] at h
  exact h

theorem probability_blockPartitionFunctionExceedanceEvent_le : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m s k : ℕ) (Λ : Finset (LatticeSite d)) (u : ℝ) (hu : 0 < u),
  let A := blockPartitionFunctionExceedanceEvent p ν β hExp ω m s k Λ (ENNReal.ofReal u)
  NullMeasurableSet A P ∧ P.real A ≤ (k : ℝ) * (Λ.card : ℝ) / u
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m s k Λ u hu A
  let B (i : Fin k) (y : LatticeSite d) := {η | ENNReal.ofReal u <
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      (m + i.val*s) (m + i.val*s+s) (Nat.le_add_right _ _) y}
  have ha : A = ⋃ i, ⋃ y ∈ Λ, B i y := by
    ext η
    simp [A, blockPartitionFunctionExceedanceEvent, B]
  have hB (i : Fin k) (y : LatticeSite d) : NullMeasurableSet (B i y) P ∧
      P.real (B i y) ≤ 1 / u := by
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      (m + i.val*s) (m + i.val*s+s) (Nat.le_add_right _ _) y
    obtain ⟨hW, hmean, _⟩ := partitionFunction_properties p ν β hExp P ω hIndep hLaw
      (m + i.val*s) (m + i.val*s+s) (Nat.le_add_right _ _) y
    have := probability_withDensity P W hmean
    refine ⟨nullMeasurableSet_lt aemeasurable_const hW, (le_div_iff₀' hu).mpr ?_⟩
    exact (mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure
      p ν β hExp P ω hIndep hLaw _ _ (Nat.le_add_right (m + i.val*s) s) y u hu.le).trans
      (show (P.withDensity W).real (B i y) ≤ 1 from measureReal_le_one)
  rw [ha]
  refine ⟨NullMeasurableSet.iUnion (fun i => NullMeasurableSet.iUnion
    (fun y => NullMeasurableSet.iUnion (fun _ => (hB i y).1))), ?_⟩
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k, ∑ _y ∈ Λ, (1 : ℝ) / u := Finset.sum_le_sum fun i _ =>
      (measureReal_biUnion_finset_le Λ (B i)).trans
        (Finset.sum_le_sum (fun y _ => (hB i y).2))
    _ = _ := by simp [Finset.sum_const]; ring

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
