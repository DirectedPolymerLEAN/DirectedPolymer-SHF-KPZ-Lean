module

public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderMeasure
public import DirectedPolymer.RandomEnvironment.BlockPartitionFunctionExceedanceEvent
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Lean.Elab.Tactic.Omega
public import DirectedPolymer.ShortBlockTails.Proofs.Event
public import DirectedPolymer.Frozen.SpineBlocks.ProbabilityAllPartitionFunctionsAlongSpineLe
public import DirectedPolymer.Frozen.SizeBiasedPathDisorder.ProbabilityAndPathMarginal
public import DirectedPolymer.Frozen.SizeBiasedPathDisorder.DisorderMarginal
public import DirectedPolymer.Frozen.SizeBiasedDisorder.Law
public import DirectedPolymer.Frozen.SizeBiasedDisorder.FractionalMomentPolymer
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

theorem sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (s k : ℕ) (hfit : m + k * s ≤ N) (Λ : Finset (LatticeSite d))
  (u : ℝ) (hu : 0 < u),
  let A := blockPartitionFunctionExceedanceEvent p ν β hExp ω m s k Λ (ENNReal.ofReal u)
  let walk := Measure.pi (fun _ : Fin (N - m) => p.toMeasure)
  let E := {a : PathIncrements d (N - m) | ∃ i : Fin k,
    pathPosition m N x a ⟨m + i.val * s, Nat.le_add_right _ _,
      by have := Nat.mul_le_mul_right s i.isLt.le; omega⟩ ∉ Λ}
  let q := (sizeBiasedDisorderMeasure p ν β hExp P ω 0 s (Nat.zero_le _) 0).real
    {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 s (Nat.zero_le _) 0}
  (sizeBiasedDisorderMeasure p ν β hExp P ω m N hmN x).real Aᶜ ≤
    walk.real E + (1 - q) ^ k
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m N hmN x s k hfit Λ u hu A walk E q
  let joint := sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  let Ptilde := sizeBiasedDisorderMeasure p ν β hExp P ω m N hmN x
  have hA : NullMeasurableSet A P :=
    (probability_blockPartitionFunctionExceedanceEvent_le p ν β hExp P ω hIndep hLaw
      m s k Λ u hu).1
  have hfst := sizeBiasedPathDisorderMeasure_spec p ν β hExp P ω hIndep hLaw m N hmN x
  have hp : IsProbabilityMeasure joint := hfst.1
  have hsnd : joint.map Prod.snd = Ptilde :=
    sizeBiasedPathDisorderMeasure_map_snd p ν β hExp P ω m N hmN x
      (fun j _ _ => (hLaw j).aemeasurable_fst)
  have he : Ptilde.real Aᶜ = joint.real (Prod.snd ⁻¹' Aᶜ) := by
    rw [Measure.real, ← hsnd, Measure.map_apply₀ measurable_snd.aemeasurable]
    · rfl
    · rw [hsnd]
      exact hA.compl.mono_ac (withDensity_absolutelyContinuous _ _)
  have hw : walk.real E = joint.real (Prod.fst ⁻¹' E) := by
    change (Measure.pi (fun _ : Fin (N - m) => p.toMeasure) E).toReal = _
    rw [← hfst.2, Measure.map_apply measurable_fst (Set.to_countable E).measurableSet]
    rfl
  let pos (a : PathIncrements d (N-m)) (i : Fin k) :=
    pathPosition m N x a ⟨m + i.val * s, Nat.le_add_right _ _,
      by have := Nat.mul_le_mul_right s i.isLt.le; omega⟩
  let F := {z : PathIncrements d (N-m) × Ω | ∀ i : Fin k,
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j z.2)
      (m+i.val*s) (m+i.val*s+s) (Nat.le_add_right _ _) (pos z.1 i) ≤ ENNReal.ofReal u}
  have hf : joint.real F = (1 - q) ^ k :=
    (probability_all_partitionFunctions_along_spine_le p ν β hExp P ω hIndep hLaw
      m N hmN x s k hfit (ENNReal.ofReal u)).1
  change Ptilde.real Aᶜ ≤ _
  rw [he, hw, ← hf]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro z hz
  by_cases hex : z.1 ∈ E
  · exact Or.inl hex
  refine Or.inr (fun i => le_of_not_gt (fun hi => ?_))
  exact hz ⟨i, pos z.1 i, by by_contra hh; exact hex ⟨i, hh⟩, hi⟩

theorem integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (s k : ℕ) (hfit : m + k * s ≤ N) (Λ : Finset (LatticeSite d))
  (u : ℝ) (hu : 0 < u)
  (ρ : ℝ) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
  (htail : Real.rpow u (-1 - ρ) ≤ P.real {η |
    ENNReal.ofReal u < normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 s (Nat.zero_le _) 0}),
  let walk := Measure.pi (fun _ : Fin (N - m) => p.toMeasure)
  let E := {a : PathIncrements d (N - m) | ∃ i : Fin k,
    pathPosition m N x a ⟨m + i.val * s, Nat.le_add_right _ _,
      by have := Nat.mul_le_mul_right s i.isLt.le; omega⟩ ∉ Λ}
  (∫ η, Real.rpow (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m N hmN x).toReal θ ∂P) ≤
    Real.rpow ((k : ℝ) * (Λ.card : ℝ) / u) (1 - θ) +
    Real.rpow (walk.real E + Real.exp (-(k : ℝ) * Real.rpow u (-ρ))) θ
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m N hmN x s k hfit Λ u hu ρ θ hθ hθ1 htail walk E
  let A := blockPartitionFunctionExceedanceEvent p ν β hExp ω m s k Λ (ENNReal.ofReal u)
  let Ptilde := sizeBiasedDisorderMeasure p ν β hExp P ω m N hmN x
  have hp : IsProbabilityMeasure Ptilde :=
    (sizeBiasedDisorderMeasure_spec p ν β hExp P ω hIndep hLaw m N hmN x).1
  let q := (sizeBiasedDisorderMeasure p ν β hExp P ω 0 s (Nat.zero_le _) 0).real
    {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 s (Nat.zero_le _) 0}
  have hq : u ^ (-ρ) ≤ q := by
    refine le_trans ?_ (mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure
      p ν β hExp P ω hIndep hLaw 0 s (Nat.zero_le _) 0 u hu.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htail hu.le)
    change u ^ (-ρ) ≤ u * u ^ (-1 - ρ)
    exact le_of_eq (by
      calc
        _ = u ^ ((1:ℝ) + (-1 - ρ)) := by ring_nf
        _ = _ := by rw [Real.rpow_add hu, Real.rpow_one])
  have h := (integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event
    p ν β hExp P ω hIndep hLaw m N hmN x θ hθ hθ1 (toMeasurable P A)
      (measurableSet_toMeasurable _ _)).2
  rw [measure_toMeasurable] at h
  refine h.trans (add_le_add (Real.rpow_le_rpow ENNReal.toReal_nonneg
    (probability_blockPartitionFunctionExceedanceEvent_le p ν β hExp P ω hIndep hLaw
      m s k Λ u hu).2 (by linarith)) (Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ hθ.le))
  have hc : Ptilde.real Aᶜ ≤ walk.real E + (1-q)^k :=
    sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le
      p ν β hExp P ω hIndep hLaw m N hmN x s k hfit Λ u hu
  refine (measureReal_mono (μ := Ptilde) (Set.compl_subset_compl.mpr
    (subset_toMeasurable P A))).trans (hc.trans (add_le_add le_rfl ?_))
  have hpow := (probability_all_partitionFunctions_along_spine_le
    p ν β hExp P ω hIndep hLaw m N hmN x s k hfit (ENNReal.ofReal u)).2
  exact hpow.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hq (by simp)))

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
