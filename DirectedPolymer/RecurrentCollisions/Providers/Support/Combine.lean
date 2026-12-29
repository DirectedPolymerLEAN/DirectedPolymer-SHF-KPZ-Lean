module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.Frozen.FractionalMoments.WeightedHolder
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

lemma holder_bound {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (W A : Ω → ℝ) (hw : ∀ η, 0 ≤ W η) (θ : ℝ) (ht : 0 < θ) (ht1 : θ < 1)
    (a G H : ℝ) (hfree : ∀ t, Integrable (fun η => Real.exp (t * A η)) P ∧
      (∫ η, Real.exp (t * A η) ∂P) ≤ Real.exp (t^2 * G / 8))
    (htilt : Integrable (fun η => Real.exp (-a * A η) * W η) P)
    (he : (∫ η, Real.exp (-a * A η) * W η ∂P) ≤ Real.exp (a^2 * G / 8) * H) :
    Integrable (fun η => Real.rpow (W η) θ) P ∧
    (∫ η, Real.rpow (W η) θ ∂P) ≤
      Real.exp (θ*a^2*G / (8*(1-θ))) * Real.rpow H θ := by
  let t := a*θ/(1-θ)
  let g := fun η => Real.exp (-a * A η)
  have hd : 0 < 1 - θ := sub_pos.mpr ht1
  have hr : (fun η => Real.rpow (g η) (-θ / (1-θ))) = fun η => Real.exp (t * A η) := by
    funext η
    rw [Real.rpow_eq_pow,show g η = Real.exp _ from rfl,← Real.exp_mul]
    congr 1
    unfold t
    ring
  have h := integrable_rpow_and_integral_rpow_le_change_of_measure P W g θ ht ht1
    (ae_of_all _ hw) (ae_of_all _ fun _ => Real.exp_pos _) (by rw [hr]; exact (hfree t).1) htilt
  rw [hr] at h
  have h0 : 0 ≤ ∫ η, g η * W η ∂P := integral_nonneg fun η => mul_nonneg (Real.exp_pos _).le (hw _)
  have hp : 0 ≤ H := nonneg_of_mul_nonneg_right (h0.trans he) (Real.exp_pos _)
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [Real.rpow_eq_pow]
  apply le_trans (mul_le_mul (Real.rpow_le_rpow (integral_nonneg (fun _ => (Real.exp_pos _).le))
    (hfree t).2 hd.le) (Real.rpow_le_rpow h0 he ht.le) (Real.rpow_nonneg h0 θ)
    (Real.rpow_nonneg (Real.exp_pos _).le _))
  rw [Real.mul_rpow (Real.exp_pos _).le hp, ← mul_assoc, ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add]
  apply le_of_eq
  congr 2
  unfold t
  field_simp
  ring

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
