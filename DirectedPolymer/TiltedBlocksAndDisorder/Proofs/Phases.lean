module

public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
import DirectedPolymer.TiltedBlocksAndDisorder.Proofs.RepeatedStep
import DirectedPolymer.TiltedBlocksAndDisorder.Proofs.Truncation
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
public section

/-- Under weak disorder the scaled logarithm tends to zero almost surely.
A single path controls the negative tail uniformly in the duration. -/
theorem normalizedFreeEnergy_eq_zero_of_weakDisorder : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P) (x : LatticeSite d),
  WeakDisorder p ν β hExp P ω x →
    normalizedFreeEnergy p ν β hExp hAbs = 0
) := by
  intro d Ω _ p ν _ β hExp hAbs P _ ω hLaw hIndep x weak
  obtain ⟨z, hz⟩ := p.support_nonempty
  let D (r : ℝ) := cgf id ν β - Real.log (p z).toReal - β * r
  have hD : Integrable D ν := by
    have ir : Integrable (fun r : ℝ => r) ν :=
      hAbs.mono' measurable_id.aestronglyMeasurable
        (Eventually.of_forall fun r => (Real.norm_eq_abs r).le)
    exact (integrable_const _).sub (ir.const_mul β)
  let X (N : ℕ+) (j : Fin N.val) := ω (pathArrival 0 N.val (Nat.zero_le _) x (fun _ => z) j)
  let W (n : ℕ) (η : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 n (Nat.zero_le n) x
  let H (N : ℕ+) (η : Ω) := Real.log (W N.val η).toReal / (N : ℝ)
  have hlim : ∀ᵐ η ∂P, Tendsto (fun N => H N η) atTop (𝓝 0) := by
    filter_upwards [weak] with η hη
    obtain ⟨L, hL, h⟩ := hη
    have ht : Tendsto (fun n => (W n η).toReal) atTop (𝓝 L) := by
      rw [← ENNReal.toReal_ofReal hL.le]
      exact (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
    exact ((ht.log hL.ne').comp tendsto_PNat_val_atTop_atTop).div_atTop
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  have hw := normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
    p ν β hExp hAbs P ω hLaw hIndep
  have hf := normalizedFreeEnergy_characterization p ν β hExp hAbs P ω hLaw hIndep
  refine le_antisymm hf.2.2.2.1 (nonneg_of_average_lower_bound P ν D
    (by unfold D; fun_prop) hD X (fun _ _ => hLaw _) H
    (fun N => (hw.2 x N.val).div_const _) hlim ?_ _ ?_)
  · intro N
    filter_upwards [hw.1] with η hη
    exact div_le_div_of_nonneg_right (log_lower_of_repeated_step p ν β hExp
      (fun j => ω j η) x z hz N.val (hη x N.val).2) (Nat.cast_nonneg _)
  · intro N
    unfold H
    rw [integral_div]
    exact hf.2.1 x N

/-- Use the dichotomy on a common measurable version of the field and transfer
almost-sure convergence back on the event of simultaneous equality. -/
theorem strongDisorder_of_normalizedFreeEnergy_neg : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P) (x : LatticeSite d),
  normalizedFreeEnergy p ν β hExp hAbs < 0 →
    StrongDisorder p ν β hExp P ω x
) := by
  intro d Ω _ p ν _ β hExp hAbs P _ ω hLaw hIndep x hneg
  obtain ⟨f, hm, hi, hl, heq⟩ :=
    FreeEnergy.exists_measurable_iid_version P ν ω hLaw hIndep
  rcases (disorder_zero_one_law p ν β hExp P f hm hi hl x).2.1 with hw | hs
  · exact (hneg.ne (normalizedFreeEnergy_eq_zero_of_weakDisorder
      p ν β hExp hAbs P f hl hi x hw)).elim
  · unfold StrongDisorder at hs ⊢
    filter_upwards [hs, heq] with η hη e
    have hh : (fun j => ω j η) = (fun j => f j η) := funext e
    simpa only [hh] using hη

end
end DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
