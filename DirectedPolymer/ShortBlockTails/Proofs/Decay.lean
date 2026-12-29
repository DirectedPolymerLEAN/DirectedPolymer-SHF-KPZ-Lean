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
public import Mathlib.Order.Filter.AtTopBot.Basic
public import DirectedPolymer.ShortBlockTails.Proofs.Exit
public import DirectedPolymer.ShortBlockTails.Proofs.Scales
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

theorem decay_of_block_estimate (bound : ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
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
    Real.rpow (walk.real E + Real.exp (-(k : ℝ) * Real.rpow u (-ρ))) θ) : (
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
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw hStep htail θ r hθ hθ1 hr
  obtain ⟨δ, hd, hδ⟩ := hStep
  let M := ∫ z : LatticeSite d, ‖z‖ ^ δ ∂p.toMeasure
  have hM : 0 ≤ M := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  let x := (r + 1) / (1 - θ)
  let y := (r + 1) / θ
  let a := (y + 1) / δ
  let b := 1 + (2 + a) * (d : ℕ) + x
  let ρ := (1 / 2) / b
  have h1 : 0 < 1 - θ := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨C, hC, U, hU, hlev⟩ := htail ρ hρ
  have hlevel : Tendsto (fun N : ℕ => (N : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun N : ℕ => (1 + (M+1)^θ) / (N : ℝ))
    atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  · exact Eventually.of_forall (fun N => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (integral_nonneg (fun η => Real.rpow_nonneg ENNReal.toReal_nonneg _)))
  filter_upwards [eventually_ge_atTop (5 : ℕ), hlevel.eventually (eventually_ge_atTop U),
    eventual_log_le_quarter_power (2*C*b) (by positivity),
    eventual_log_le_quarter_power y hy] with N hN hu hlog hlog'
  have hN5 : 5 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by linarith
  have hpos : 0 < (N : ℝ) := by linarith
  have hu' : 0 < (N : ℝ)^b := by positivity
  obtain ⟨s, hs, ht⟩ := hlev _ hu
  have hlen : 2 * (s.val : ℝ) ≤ (N : ℝ) ^ (1/4 : ℝ) := by
    change (s.val : ℝ) ≤ C * Real.log ((N : ℝ)^b) at hs
    rw [Real.log_rpow hpos] at hs
    exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans
      (by rw [← mul_assoc, ← mul_assoc]; exact hlog)
  have hD := tested_block_scale hN1 s.property hlen hlog'
    (show b * ρ = 1 / 2 by unfold ρ; field_simp)
  have hT := Real.one_le_rpow hN1 ha.le
  obtain ⟨Λ, hcard, hmem⟩ := exists_cube_for_paths (d := d) N _ hN5 hT
  let k := N / s.val
  have hfit : 0 + k * s.val ≤ N := by simpa [k] using Nat.div_mul_le_self N s.val
  have hw := bound p ν β hExp P ω hIndep hLaw 0 N (Nat.zero_le _) 0 s.val k hfit Λ
    ((N : ℝ)^b) hu' ρ θ hθ hθ1 (by
      have h := ENNReal.toReal_mono (measure_ne_top P _) ht
      rw [ENNReal.toReal_ofReal (show 0 ≤ Real.rpow ((N : ℝ)^b) (-1 - ρ) from
        Real.rpow_nonneg hu'.le _)] at h
      exact h)
  refine block_moment_scaling hN1 (Nat.div_le_self N s.val) hθ hθ1
    (show x * (1-θ) = r + 1 from div_mul_cancel₀ _ h1.ne')
    (show y * θ = r + 1 from div_mul_cancel₀ _ hθ.ne')
    (show a * δ = y + 1 from div_mul_cancel₀ _ hd.ne')
    rfl hM hcard ?_ measureReal_nonneg hD (Real.exp_pos _).le hw
  apply walk_exit_bound p δ hd hδ N _ (by positivity)
  rintro w ⟨i, hi⟩ hw'
  exact hi (hmem w hw' _)

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
