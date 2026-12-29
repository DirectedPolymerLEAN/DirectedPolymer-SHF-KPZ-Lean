module

public import DirectedPolymer.FreeEnergy.LimitProofs.Monotonicity.FiniteCoordinates
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! Apply the finite-coordinate replacement argument to any finite family of
paths that use each disorder coordinate at most once. No walk geometry enters. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergyLimits
public section

lemma finite_path_log_partition_order {α ι : Type*} [Fintype α]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (n : ℕ) (g : α → Fin n → ι) (hg : ∀ a, Function.Injective (g a))
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
    (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν) :
    (∫ η : ι → ℝ, Real.log (∑ a, w a * Real.exp
      (β₂ * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν β₂))
      ∂(Measure.infinitePi (fun _ : ι => ν))) ≤
    ∫ η : ι → ℝ, Real.log (∑ a, w a * Real.exp
      (β₁ * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν β₁))
      ∂(Measure.infinitePi (fun _ : ι => ν)) := by
  classical
  let T : Finset ι := Finset.univ.biUnion (fun a : α => Finset.univ.image (g a))
  have hT (a : α) (i : Fin n) : g a i ∈ T :=
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let gT (a : α) (i : Fin n) : T := ⟨g a i, hT a i⟩
  let A (a : α) : Finset T := Finset.univ.image (gT a)
  have hgT (a : α) : Function.Injective (gT a) := by
    intro i j hij
    exact hg a (congrArg Subtype.val hij)
  have hprod (t : ℝ) (η : ι → ℝ) (a : α) :
      coordinateProduct ν (fun _ : T => t) (T.restrict η) (A a) =
        Real.exp (t * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν t) := by
    rw [coordinateProduct_eq_exp]
    dsimp only [A]
    rw [Finset.sum_image (fun i _ j _ hij => hgT a hij)]
    congr 1
    simp only [Finset.restrict, gT, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbody (t : ℝ) (η : ι → ℝ) :
      finiteCoordinateLogSum ν w A (fun _ : T => t) (T.restrict η) =
        Real.log (∑ a, w a * Real.exp
          (t * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν t)) := by
    simp only [finiteCoordinateLogSum, hprod]
  have heq (t : ℝ) :
      (∫ η : ι → ℝ, Real.log (∑ a, w a * Real.exp
        (t * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν t))
        ∂(Measure.infinitePi (fun _ : ι => ν))) =
      ∫ r, finiteCoordinateLogSum ν w A (fun _ : T => t) r ∂(Measure.pi (fun _ : T => ν)) := by
    simp_rw [← hbody t]
    exact integral_restrict_infinitePi (fun _ : ι => ν)
      (measurable_finiteCoordinateLogSum ν w A (fun _ => t)).aestronglyMeasurable
  rw [heq β₁, heq β₂]
  exact integral_finiteCoordinate_constant_le ν hAbs w A hw hs β₁ β₂ hβ₁ hβ hExp₁ hExp₂

lemma integrable_finite_path_log_partition {α ι : Type*} [Fintype α]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (n : ℕ) (g : α → Fin n → ι) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (β : ℝ) :
    Integrable (fun η : ι → ℝ => Real.log (∑ a, w a * Real.exp
      (β * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν β)))
      (Measure.infinitePi (fun _ : ι => ν)) := by
  have hId : Integrable id ν := hAbs.mono' measurable_id.aestronglyMeasurable
    (Eventually.of_forall fun r => (Real.norm_eq_abs r).le)
  have hcoord (j : ι) : Integrable (fun η : ι → ℝ => η j)
      (Measure.infinitePi (fun _ : ι => ν)) :=
    (measurePreserving_eval_infinitePi (fun _ : ι => ν) j).integrable_comp_of_integrable hId
  have hE (a : α) : Integrable (fun η : ι → ℝ =>
      β * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν β)
      (Measure.infinitePi (fun _ : ι => ν)) :=
    ((integrable_finsetSum _ (fun i _ => hcoord (g a i))).const_mul β).sub (integrable_const _)
  have hdom := integrable_finsetSum Finset.univ (fun a _ => (hE a).abs)
  have hm : Measurable (fun η : ι → ℝ => ∑ a, w a * Real.exp
      (β * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν β)) := by fun_prop
  apply hdom.mono' hm.log.aestronglyMeasurable
  exact Eventually.of_forall fun η => (Real.norm_eq_abs _).trans_le
    (DirectedPolymer.Internal.FreeEnergy.Concentration.abs_log_sum_exp_le Finset.univ
      (fun a _ => hw a) hs _)

lemma finite_path_log_partition_order_of_sum_pos {α ι : Type*} [Fintype α]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (n : ℕ) (g : α → Fin n → ι) (hg : ∀ a, Function.Injective (g a))
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : 0 < ∑ a, w a)
    (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
    (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν) :
    (∫ η : ι → ℝ, Real.log (∑ a, w a * Real.exp
      (β₂ * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν β₂))
      ∂(Measure.infinitePi (fun _ : ι => ν))) ≤
    ∫ η : ι → ℝ, Real.log (∑ a, w a * Real.exp
      (β₁ * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν β₁))
      ∂(Measure.infinitePi (fun _ : ι => ν)) := by
  let z := ∑ a, w a
  let v (a : α) := w a / z
  have hv (a : α) : 0 ≤ v a := div_nonneg (hw a) hs.le
  have hvsum : ∑ a, v a = 1 := by rw [← Finset.sum_div, div_self hs.ne']
  have hi (t : ℝ) := integrable_finite_path_log_partition ν hAbs n g v hv hvsum t
  have hshift (t : ℝ) (η : ι → ℝ) :
      Real.log (∑ a, w a * Real.exp (t * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν t)) =
      Real.log z + Real.log (∑ a, v a * Real.exp
        (t * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν t)) := by
    have heq : (∑ a, w a * Real.exp (t * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν t)) =
        z * (∑ a, v a * Real.exp (t * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν t)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [v]
      field_simp [show z ≠ 0 from hs.ne']
    rw [heq, Real.log_mul hs.ne' (DirectedPolymer.Internal.FreeEnergy.Concentration.sum_mul_exp_pos
      Finset.univ (fun a _ => hv a) hvsum _).ne']
  have heq (t : ℝ) :
      (∫ η : ι → ℝ, Real.log (∑ a, w a * Real.exp
        (t * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν t))
        ∂(Measure.infinitePi (fun _ : ι => ν))) =
      Real.log z + ∫ η : ι → ℝ, Real.log (∑ a, v a * Real.exp
        (t * ∑ i : Fin n, η (g a i) - (n : ℝ) * cgf id ν t))
        ∂(Measure.infinitePi (fun _ : ι => ν)) := by
    simp_rw [hshift]
    rw [integral_add (integrable_const _) (hi t), integral_const, probReal_univ, one_smul]
  rw [heq β₂, heq β₁]
  exact add_le_add le_rfl (finite_path_log_partition_order ν hAbs n g hg v hv hvsum
    β₁ β₂ hβ₁ hβ hExp₁ hExp₂)

end
end DirectedPolymer.Internal.FreeEnergyLimits
