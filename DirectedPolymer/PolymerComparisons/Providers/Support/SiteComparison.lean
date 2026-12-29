module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.ChangeSite
public import DirectedPolymer.PolymerComparisons.Providers.Support.OneCoordinate
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

/- Adapted from the finite-coordinate induction in CriticalInverseTemperature.cap_coordinates_le.
Changing the law at one site allows the two weight distributions to differ. -/
lemma site_comparison {α J : Type*} [Fintype α] [Fintype J]
    {μ ν : Measure ℝ} (h : ConvexOrder μ ν) (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (w : α → ℝ) (A : α → Finset J)
    (hw : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 ≤ a) :
    let F := fun r : J → ℝ =>
      min (ENNReal.ofReal (∑ i, w i * ∏ j ∈ A i, max (r j) 0)) (ENNReal.ofReal a)
    (∫⁻ r, F r ∂Measure.pi (fun _ : J => ν)) ≤
    ∫⁻ r, F r ∂Measure.pi (fun _ : J => μ) := by
  classical
  intro F
  have := h.1
  have := h.2.1
  have hm : Measurable F := by unfold F; fun_prop
  have step (ρ : J → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)] (j : J) :
      (∫⁻ r, F r ∂Measure.pi (Function.update ρ j ν)) ≤
        ∫⁻ r, F r ∂Measure.pi (Function.update ρ j μ) := by
    have heq (τ : Measure ℝ) [IsProbabilityMeasure τ] :
        (∫⁻ r, F r ∂Measure.pi (Function.update ρ j τ)) =
          ∫⁻ r, (∫⁻ s, F (Function.update r j s) ∂τ) ∂Measure.pi ρ := by
      have hp := change_site_law ρ τ j
      have he := lintegral_map hm hp.measurable (μ := τ.prod (Measure.pi ρ))
      rw [hp.map_eq] at he
      exact he.trans (lintegral_prod_symm' _ (hm.comp hp.measurable))
    rw [heq ν, heq μ]
    apply lintegral_mono
    intro r
    let G := fun B : Finset J => ∏ i ∈ B, max (r i) 0
    have hG (B : Finset J) : 0 ≤ G B := Finset.prod_nonneg fun i _ => le_max_right _ _
    let C := ∑ i, if j ∈ A i then 0 else w i * G (A i)
    let D := ∑ i, if j ∈ A i then w i * G ((A i).erase j) else 0
    have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hw i) (hG _)]
    have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => by
      split_ifs <;> [exact mul_nonneg (hw i) (hG _); exact le_rfl]
    have hf (s : ℝ) : F (Function.update r j s) =
        min (ENNReal.ofReal (C + D * max s 0)) (ENNReal.ofReal a) := by
      unfold F C D
      apply congrArg (fun z => min (ENNReal.ofReal z) (ENNReal.ofReal a))
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hj : j ∈ A i
      · rw [ite_eq_left hj, ite_eq_left hj, zero_add, ← Finset.mul_prod_erase (A i) _ hj,
          Function.update_self]
        have he : (∏ k ∈ (A i).erase j, max (Function.update r j s k) 0) = G ((A i).erase j) :=
          Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [he]
        ring
      · rw [ite_eq_right hj, ite_eq_right hj, zero_mul, add_zero]
        congr 1
        exact Finset.prod_congr rfl fun k hk => by
          rw [Function.update_of_ne (show k ≠ j from fun he => hj (he ▸ hk))]
    simp_rw [hf]
    exact affine_truncation_le h hμ hν C D a hC hD ha
  let b (S : Finset J) (j : J) := if j ∈ S then ν else μ
  have hS (S : Finset J) :
      (∫⁻ r, F r ∂Measure.pi (b S)) ≤ ∫⁻ r, F r ∂Measure.pi (fun _ : J => μ) := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | @insert j S hj ih =>
      have (i : J) : IsProbabilityMeasure (b S i) := by
        unfold b; split <;> assumption
      have heq₁ : Function.update (b S) j μ = b S := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, b, ite_eq_right hj]
        · rw [Function.update_of_ne hij]
      have heq₂ : Function.update (b S) j ν = b (insert j S) := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, b, Finset.mem_insert_self, ite_eq_left]
        · simp only [Function.update_of_ne hij, b, Finset.mem_insert, hij, false_or]
      have hh := step (b S) j
      rw [heq₁, heq₂] at hh
      exact hh.trans ih
  simpa only [b, Finset.mem_univ, ite_eq_left] using hS Finset.univ

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
