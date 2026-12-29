module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartLayer
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open PredictiveOverlapAndSecondMoments

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem root_summability (F : Filtration ℕ mΩ) (W I : ℕ → Ω → ℝ)
    (hw : ∀ n, Measurable[F n] (W n)) (hint : ∀ n, Integrable (W n) P)
    (hp : ∀ᵐ η ∂P, ∀ n, 0 < W n η)
    (hi : ∀ n, Measurable[F n] (I n)) (hb : ∀ n η, I n η ∈ Set.Icc (0:ℝ) 1)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ n, let D := fun η => -Real.sqrt (W (n+1) η / W n η)
      Integrable D P ∧ ∀ᵐ η ∂P, c * I n η - 1 ≤ P[D | F n] η) :
    ∀ᵐ η ∂P, Summable (fun n => I n η * Real.sqrt (W n η)) := by
  let S := fun n η => Real.sqrt (W n η)
  let Z := fun n η => I n η * S n η
  have hS (n) : Integrable (S n) P := integrable_root (hint n)
  have hZ (n) : Integrable (Z n) P :=
    (hS n).bdd_mul ((hi n).mono (F.le n) le_rfl).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun η => by rw [Real.norm_of_nonneg (hb n η).1]; exact (hb n η).2)
  have hn (n η) : 0 ≤ Z n η := mul_nonneg (hb n η).1 (Real.sqrt_nonneg _)
  let A := fun n => ∫ η, S n η ∂P
  have hstep (n) : c * (∫ η, Z n η ∂P) ≤ A n - A (n+1) := by
    let D := fun η => -Real.sqrt (W (n+1) η / W n η)
    have he : S n * D =ᵐ[P] fun η => - S (n+1) η := by
      filter_upwards [hp] with η hη
      change S n η * -Real.sqrt _ = _
      rw [mul_neg,Real.sqrt_div (hη _).le]
      exact congrArg Neg.neg (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hη n)).ne')
    have hSD : Integrable (S n * D) P := (hS (n+1)).neg.congr he.symm
    have hsd : P[S n * D | F n] =ᵐ[P] S n * P[D | F n] :=
      condExp_mul_of_stronglyMeasurable_left (hw n).sqrt.stronglyMeasurable hSD (h n).1
    have hz' : Integrable (fun η => c * Z n η - S n η) P :=
      ((hZ n).const_mul _).sub (hS n)
    have he' : (∫ η, c * Z n η - S n η ∂P) ≤ ∫ η, P[S n * D | F n] η ∂P := by
      apply integral_mono_ae hz' integrable_condExp
      filter_upwards [hsd, (h n).2] with η heη hη
      rw [heη]
      change _ ≤ S n η * P[D | F n] η
      change c * I n η - 1 ≤ P[D | F n] η at hη
      dsimp only [Z]
      linarith only [mul_le_mul_of_nonneg_left hη (show 0 ≤ S n η from Real.sqrt_nonneg _)]
    rw [integral_sub ((hZ n).const_mul _) (hS n), integral_const_mul,
      integral_condExp (F.le n),integral_congr_ae he, integral_neg] at he'
    dsimp only [A]
    linarith only [he']
  apply (mixture_sum (F := Z) (fun n => Eventually.of_forall (hn n)) hZ ?_).1
  apply summable_of_sum_range_le (c := A 0 / c) (fun n => integral_nonneg (hn n))
  intro n
  rw [le_div_iff₀ hc,mul_comm,Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => hstep i)).trans ?_
  rw [Finset.sum_range_sub']
  exact sub_le_self _ (integral_nonneg fun _ => Real.sqrt_nonneg _)

omit [IsProbabilityMeasure P] in
theorem summable_of_pos_limit (I W : ℕ → ℝ) (hn : ∀ n, 0 ≤ I n) {L : ℝ}
    (h : Tendsto W atTop (𝓝 L)) (hl : 0 < L)
    (hs : Summable (fun n => I n * Real.sqrt (W n))) : Summable I := by
  have ha : 0 < Real.sqrt L / 2 := half_pos (Real.sqrt_pos.mpr hl)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.sqrt.eventually
    (lt_mem_nhds (half_lt_self (Real.sqrt_pos.mpr hl))))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun n => hn _) ?_
    (((summable_nat_add_iff N).mpr hs).mul_left (Real.sqrt L/2)⁻¹)
  intro n
  rw [le_inv_mul_iff₀ ha,mul_comm]
  exact mul_le_mul_of_nonneg_left (hN _ (Nat.le_add_left _ _)).le (hn _)

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
