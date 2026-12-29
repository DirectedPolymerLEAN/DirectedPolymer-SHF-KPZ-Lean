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
public import DirectedPolymer.L2AndConcentration.Proofs.Squares
public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.RealAnalysis
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open L2AndConcentration PredictiveOverlapAndSecondMoments

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem square_sub_integral (F : Filtration ℕ mΩ) (n : ℕ) {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hfm : StronglyMeasurable[F n] f) (he : P[g | F n] =ᵐ[P] f) :
    (∫ η, (g η - f η)^2 ∂P) + (∫ η, f η ^ 2 ∂P) = ∫ η, g η ^ 2 ∂P := by
  have h := square_distance_add F n hf hg hfm he
  rw [square_eLpNorm_integral (hg.sub hf),square_eLpNorm_integral hf,
    square_eLpNorm_integral hg,← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)).mp h

theorem convergent_differences (F : Filtration ℕ mΩ) (D : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable[F (n+1)] (D n)) (hL : ∀ n, MemLp (D n) 2 P)
    (he : ∀ n, P[D n | F n] =ᵐ[P] 0)
    {B : ℝ} (hb : ∀ N, ∑ i ∈ Finset.range N, (∫ η, D i η ^ 2 ∂P) ≤ B) :
    ∀ᵐ η ∂P, Summable (fun i => D i η ^ 2) ∧
      ∃ L : ℝ, Tendsto (fun N => ∑ i ∈ Finset.range N, D i η) atTop (𝓝 L) := by
  let M := fun (N : ℕ) η => ∑ i ∈ Finset.range N, D i η
  have hA : StronglyAdapted F M := by
    intro n
    exact (Finset.measurable_fun_sum _ fun i hi =>
      (hm i).mono (F.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) le_rfl).stronglyMeasurable
  have hM (n) : MemLp (M n) 2 P := memLp_finsetSum _ (fun i _ => hL i)
  have hsucc (n) : M (n+1) - M n = D n := by
    ext η
    simp only [Pi.sub_apply,M,Finset.sum_range_succ,add_sub_cancel_left]
  have hmart : Martingale M F P :=
    martingale_of_condExp_sub_eq_zero_nat hA (fun n => (hM n).integrable (by norm_num))
      (fun n => by rw [hsucc]; exact he n)
  have hs (N) : (∫ η, M N η ^ 2 ∂P) = ∑ i ∈ Finset.range N, (∫ η, D i η ^ 2 ∂P) := by
    induction N with
    | zero => simp [M]
    | succ n ih =>
      have h := square_sub_integral F n (hM n) (hM (n+1)) (hA n)
        (hmart.condExp_ae_eq (Nat.le_succ n))
      change (∫ η, (M (n+1) - M n) η ^ 2 ∂P) + _ = _ at h
      rw [← h,hsucc,ih,Finset.sum_range_succ,add_comm]
  have hbd (n) : eLpNorm (M n) 1 P ≤ ENNReal.ofReal (B + 1) := by
    rw [MartingaleLimits.norm_one_eq_integral_abs (hmart.integrable n)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∫ η, M n η ^ 2 + 1 ∂P := by
        apply integral_mono (hmart.integrable n).abs
          ((hM n).integrable_sq.add (integrable_const _))
        intro η
        change |M n η| ≤ M n η ^ 2 + 1
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (M n η + 1/2)],
          by nlinarith [sq_nonneg (M n η - 1/2)]⟩
      _ ≤ B + 1 := by
        rw [integral_add (hM n).integrable_sq (integrable_const _),hs,integral_const,
          probReal_univ,one_smul]
        exact add_le_add_left (hb n) _
  have hs' := summable_of_sum_range_le (fun i => integral_nonneg
    (fun η => sq_nonneg (D i η))) hb
  have hsq := (mixture_sum (F := fun i η => D i η ^ 2)
    (fun i => Eventually.of_forall fun η => sq_nonneg _) (fun i => (hL i).integrable_sq) hs').1
  exact hsq.and (hmart.submartingale.exists_ae_tendsto_of_bdd hbd)

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
