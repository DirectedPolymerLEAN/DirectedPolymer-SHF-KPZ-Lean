module

public import DirectedPolymer.FreeEnergy.Proofs.FractionalMoments.LogMomentBound
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CoarseGraining.Proofs
public section

open DirectedPolymer.Internal.FreeEnergy

theorem normalizedFreeEnergy_le_of_geometric_moment_bound : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (n : ℕ+) (θ C q : ℝ) (hθ : 0 < θ) (hC : 0 < C) (hq : 0 < q)
  (hMoment : ∀ k : ℕ+,
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 (k.val * n.val) (Nat.zero_le _) x) ^ θ ∂P) ≤ ENNReal.ofReal C * (ENNReal.ofReal q) ^ k.val),
  normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log q / (θ * (n.val : ℝ)) ∧
    (q < 1 → normalizedFreeEnergy p ν β hExp hAbs < 0)
) := by
  intro d Ω _ p ν _ β hExp hAbs P _ ω hIndep hLaw x n θ C q hθ hC hq hMoment
  have hn : 0 < (n.val : ℝ) := Nat.cast_pos.mpr n.pos
  have ht := ae_pos_finite_and_integrable_log p ν β hExp hAbs P ω hLaw hIndep
  have hmul : Tendsto (fun k : ℕ+ => k * n) atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ+ => k) _ tendsto_id
    intro k
    exact Nat.le_mul_of_pos_right k.val n.pos
  have hval : Tendsto (fun k : ℕ+ => k.val) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (⟨b+1, Nat.succ_pos b⟩ : ℕ+)] with k hk
    exact (Nat.le_succ b).trans hk
  have hlim := ((normalizedFreeEnergy_characterization p ν β hExp hAbs P ω
    hLaw hIndep).1 x).comp hmul
  have hu : Tendsto (fun k : ℕ+ => (Real.log C / (θ * (n.val : ℝ))) / (k.val : ℝ) +
      Real.log q / (θ * (n.val : ℝ))) atTop (𝓝 (Real.log q / (θ * (n.val : ℝ)))) := by
    simpa only [zero_add, Function.comp_def] using
      ((tendsto_const_div_atTop_nhds_zero_nat (Real.log C / (θ * (n.val : ℝ)))).comp hval).add
        (tendsto_const_nhds (x := Real.log q / (θ * (n.val : ℝ))))
  suffices h : normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log q / (θ * (n.val : ℝ)) from
    ⟨h, fun hlt => h.trans_lt (div_neg_of_neg_of_pos (Real.log_neg hq hlt) (mul_pos hθ hn))⟩
  refine le_of_tendsto_of_tendsto hlim hu (Eventually.of_forall fun k => ?_)
  have hk : 0 < (k.val : ℝ) := Nat.cast_pos.mpr k.pos
  let W (η : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 (k.val * n.val) (Nat.zero_le _) x
  have hm := (normalized_partition_integrable_mean_one p ν β hExp P ω hLaw hIndep
    0 (k.val * n.val) (Nat.zero_le _) x).1
  have hb := expected_log_le_log_moment_bound P W hm
    (ht.1.mono (fun η hη => (hη x _).1))
    (ht.1.mono (fun η hη => (hη x _).2.ne)) (ht.2 x _) θ hθ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (hMoment k)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_ofReal hq.le, Real.log_mul hC.ne' (pow_ne_zero _ hq.ne'), Real.log_pow] at hb
  simp only [Function.comp_apply, normalizedFiniteFreeEnergy, PNat.mul_coe, Nat.cast_mul]
  change (∫ η, Real.log (W η).toReal ∂P) / ((k.val : ℝ) * (n.val : ℝ)) ≤ _
  apply (div_le_iff₀ (mul_pos hk hn)).mpr
  rw [show (Real.log C / (θ * (n.val : ℝ)) / (k.val : ℝ) +
      Real.log q / (θ * (n.val : ℝ))) * ((k.val : ℝ) * (n.val : ℝ)) =
      (Real.log C + (k.val : ℝ) * Real.log q) / θ by field_simp]
  exact (le_div_iff₀ hθ).mpr (by rwa [mul_comm])

end
end DirectedPolymer.Internal.CoarseGraining.Proofs
