module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.CapScalar
public import DirectedPolymer.FreeEnergy.LimitProofs.Monotonicity.FiniteCoordinates
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature
@[expose] public section


open FreeEnergyLimits

/- Replace the inverse temperature at one coordinate at a time. This uses
the affine decomposition and the resampling identity from FiniteCoordinates.
For a truncation we can use nonnegative integrals throughout, without
normalizing the finite family of weights or assuming a logarithmic moment. -/

lemma cap_coordinates_le {α J : Type*} [Fintype α] [Fintype J]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (w : α → ℝ) (A : α → Finset J) (hw : ∀ i, 0 ≤ w i)
    (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
    (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
    (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
    (a : ℝ≥0∞) :
    (∫⁻ r, min (ENNReal.ofReal (∑ i, w i * coordinateProduct ν (fun _ => β₂) r (A i))) a
      ∂(Measure.pi (fun _ : J => ν))) ≤
    ∫⁻ r, min (ENNReal.ofReal (∑ i, w i * coordinateProduct ν (fun _ => β₁) r (A i))) a
      ∂(Measure.pi (fun _ : J => ν)) := by
  classical
  let Q : Measure (J → ℝ) := Measure.pi (fun _ => ν)
  let F (b r : J → ℝ) :=
    min (ENNReal.ofReal (∑ i, w i * coordinateProduct ν b r (A i))) a
  have hm (b : J → ℝ) : Measurable (F b) := by
    unfold F coordinateProduct
    fun_prop
  have heq (j : J) (b : J → ℝ) :
      (∫⁻ r, F b r ∂Q) = ∫⁻ r, (∫⁻ s, F b (Function.update r j s) ∂ν) ∂Q := by
    have hp := measurePreserving_coordinate_update ν j
    have h := lintegral_map (hm b) hp.measurable (μ := ν.prod Q)
    rw [hp.map_eq] at h
    exact h.trans (lintegral_prod_symm' _ ((hm b).comp hp.measurable))
  have step (b : J → ℝ) (j : J) :
      (∫⁻ r, F (Function.update b j β₂) r ∂Q) ≤ ∫⁻ r, F (Function.update b j β₁) r ∂Q := by
    rw [heq j (Function.update b j β₂), heq j (Function.update b j β₁)]
    apply lintegral_mono
    intro r
    let C := ∑ i, if j ∈ A i then 0 else w i * coordinateProduct ν b r (A i)
    let D := ∑ i, if j ∈ A i then w i * coordinateProduct ν b r ((A i).erase j) else 0
    have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hw i) (coordinateProduct_pos ν b r _).le]
    have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => by
      split_ifs <;> [exact mul_nonneg (hw i) (coordinateProduct_pos ν b r _).le; exact le_rfl]
    have hF (t s : ℝ) : F (Function.update b j t) (Function.update r j s) =
        min (ENNReal.ofReal (C + D * Real.exp (t * s - cgf id ν t))) a :=
      congrArg (fun z => min (ENNReal.ofReal z) a) (finiteCoordinate_affine ν w A b r j t s)
    simp_rw [hF]
    exact cap_affine_exp_le ν β₁ β₂ h₁ h₁₂ hExp₁ hExp₂ C D hC hD a
  let b (S : Finset J) (j : J) := if j ∈ S then β₂ else β₁
  have hS (S : Finset J) :
      (∫⁻ r, F (b S) r ∂Q) ≤ ∫⁻ r, F (fun _ => β₁) r ∂Q := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | @insert j S hj ih =>
      have heq₁ : Function.update (b S) j β₁ = b S := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, b, ite_eq_right hj]
        · rw [Function.update_of_ne hij]
      have heq₂ : Function.update (b S) j β₂ = b (insert j S) := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, b, Finset.mem_insert_self, ite_eq_left]
        · simp only [Function.update_of_ne hij, b, Finset.mem_insert, hij, false_or]
      have h := step (b S) j
      rw [heq₁, heq₂] at h
      exact h.trans ih
  simpa only [b, Finset.mem_univ, ite_eq_left] using hS Finset.univ

end
end DirectedPolymer.Internal.CriticalInverseTemperature
