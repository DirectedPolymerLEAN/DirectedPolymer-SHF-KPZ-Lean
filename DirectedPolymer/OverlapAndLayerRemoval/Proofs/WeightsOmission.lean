module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.B4
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

open PredictiveOverlapAndSecondMoments

variable {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} {π : ι → ℝ}

/-- Countable averaging preserves a common bound on expectations. -/
theorem weights_expectation_le {F : ι → Ω → ℝ} {B : ℝ}
    (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hn : ∀ i η, 0 ≤ F i η) (hi : ∀ i, Integrable (F i) P)
    (hb : ∀ i, (∫ η, F i η ∂P) ≤ B) :
    let L := fun η => ∑' i, π i * F i η
    (∀ᵐ η ∂P, Summable (fun i => π i * F i η)) ∧
      Integrable L P ∧ (∫ η, L η ∂P) ≤ B := by
  intro L
  have hN (i) : ∀ᵐ η ∂P, 0 ≤ π i * F i η :=
    Eventually.of_forall fun η => mul_nonneg (hp i) (hn i η)
  have hB (i) : (∫ η, π i * F i η ∂P) ≤ π i * B := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (hp i)
  have hS := Summable.of_nonneg_of_le (fun i => integral_nonneg_of_ae (hN i)) hB
    (hs.mul_right B).summable
  obtain ⟨h1,h2,h3⟩ := mixture_sum (F := fun i η => π i * F i η) hN
    (fun i => (hi i).const_mul _) hS
  exact ⟨h1,h2,(hasSum_le hB h3 (hs.mul_right B)).trans_eq (one_mul _)⟩

/-- For an independent field, a function at i is independent of a weighted
sum omitting i. Represent the latter on the complementary set of coordinates. -/
theorem weights_indep_omit {ξ : ι → Ω → ℝ} {X U : ℝ → ℝ}
    (hi : iIndepFun ξ P) (hm : ∀ i, AEMeasurable (ξ i) P)
    (hx : Measurable X) (hu : Measurable U)
    (hs : ∀ᵐ η ∂P, Summable (fun j => π j * X (ξ j η))) (i : ι) :
    let T := fun η => ∑' j, π j * X (ξ j η)
    IndepFun (fun η => U (ξ i η)) (fun η => (T η - π i * X (ξ i η) - 1)^2) P := by
  intro T
  let A := (({i} : Finset ι) : Set ι)
  let f := fun w : A → ℝ => U (w ⟨i, Finset.mem_singleton_self i⟩)
  let g := fun w : (Aᶜ : Set ι) → ℝ => ((∑' j, π j.val * X (w j)) - 1)^2
  have hf : Measurable f := hu.comp (measurable_pi_apply _)
  have hg : Measurable g :=
    ((Measurable.tsum fun j => measurable_const.mul (hx.comp (measurable_pi_apply j))).sub
      measurable_const).pow_const _
  have hi' := (hi.indepFun_set₀ (I := A) disjoint_compl_right hm).comp hf hg
  refine hi'.congr (EventuallyEq.refl _ _) ?_
  filter_upwards [hs] with η hη
  have h := hη.sum_add_tsum_compl (s := {i})
  rw [Finset.sum_singleton] at h
  have he : (∑' j : (Aᶜ : Set ι), π j.val * X (ξ j.val η)) = T η - π i * X (ξ i η) :=
    eq_sub_iff_add_eq'.mpr h
  change ((∑' j : (Aᶜ : Set ι), π j.val * X (ξ j.val η)) - 1)^2 = _
  rw [he]

/-- The omitted sum is compared with one, rather than with its own mean.
Both its deviation and the omitted term are controlled by the same sum of squares. -/
theorem weights_omission_moment {T X : Ω → ℝ} {p B S : ℝ}
    (ht : Integrable (fun η => (T η - 1)^2) P)
    (htb : (∫ η, (T η - 1)^2 ∂P) ≤ B * S)
    (hx : Integrable (fun η => X η ^ 2) P) (hxb : (∫ η, X η ^ 2 ∂P) ≤ B)
    (hm : AEMeasurable T P) (hm' : AEMeasurable X P) (hb : 0 ≤ B) (hp : p ^ 2 ≤ S) :
    let D := fun η => (T η - p * X η - 1)^2
    Integrable D P ∧ (∫ η, D η ∂P) ≤ 4 * B * S := by
  intro D
  let V := fun η => 2 * (T η - 1)^2 + (2 * p^2) * X η ^ 2
  have hv : Integrable V P := (ht.const_mul 2).add (hx.const_mul _)
  have hd (η) : D η ≤ V η := by
    dsimp only [D,V]
    nlinarith only [sq_nonneg (T η - 1 + p * X η)]
  have hi : Integrable D P := by
    refine hv.mono' (((hm.sub (aemeasurable_const.mul hm')).sub
      aemeasurable_const).aestronglyMeasurable.pow _) ?_
    filter_upwards with η
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hd η
  refine ⟨hi,(integral_mono hi hv hd).trans ?_⟩
  dsimp only [V]
  rw [integral_add (ht.const_mul _) (hx.const_mul _),integral_const_mul,integral_const_mul]
  linarith only [htb,mul_le_mul_of_nonneg_left hxb (sq_nonneg p),
    mul_le_mul_of_nonneg_left hp hb]

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
