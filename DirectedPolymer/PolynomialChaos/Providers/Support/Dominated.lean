module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolynomialChaos.Providers.Support.Tonelli
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Proofs
public section

variable {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ ξ' : ι → Ω → ℝ}
  {ψ φ : Finset ι → ℝ} {X Y : Ω → ℝ}

theorem sum_exp_count {α : Type*} [Countable α]
    (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
    (h : ∀ A, MemLp (chaosMonomial ξ A) 2 P)
    {f : α → Finset ι → ℝ} {W : α → Ω → ℝ}
    (hx : ∀ a, HasPolynomialChaos P ξ (f a) (W a))
    (hf : ∀ A, Summable (fun a => f a A))
    (hw : Summable (fun a => ∫ η, |W a η| ∂P))
    (hw₂ : Summable (fun z : α × α => ∫ η, |W z.1 η| * |W z.2 η| ∂P)) :
    (∀ᵐ η ∂P, Summable (fun a => W a η)) ∧
    HasPolynomialChaos P ξ (fun A => ∑' a, f a A) (fun η => ∑' a, W a η) := by
  let U := fun η => ∑' a, |W a η|
  let Z := fun η => ∑' a, W a η
  have hab (a) : MemLp (fun η => |W a η|) 2 P := (ltwo (hx a)).abs
  have hu := nonneg_count (W := fun a η => |W a η|)
    (fun a => (hab a).integrable (by norm_num)) (fun _ => ae_of_all _ fun _ => abs_nonneg _) hw
  have h2 := nonneg_count (W := fun z : α × α => fun η => |W z.1 η| * |W z.2 η|)
    (fun z => (hab z.1).integrable_mul (hab z.2))
    (fun _ => ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hw₂
  have hu2 : Integrable (fun η => U η ^ 2) P := by
    apply h2.2.1.congr
    filter_upwards [hu.1, h2.1] with η ha hb
    rw [sq]
    exact (ha.hasSum.mul ha.hasSum hb).tsum_eq
  have hz : ∀ᵐ η ∂P, Summable (fun a => W a η) := hu.1.mono fun η ha => ha.of_abs
  have hle : ∀ᵐ η ∂P, |Z η| ≤ U η := by
    filter_upwards [hu.1] with η ha
    simpa [Z,U] using (norm_tsum_le_tsum_norm (f := fun a => W a η) (by simpa using ha))
  have hm : AEStronglyMeasurable Z P :=
    AEStronglyMeasurable.tsum (fun a => (ltwo (hx a)).aestronglyMeasurable)
  have hZ : MemLp Z 2 P := by
    refine (memLp_two_iff_integrable_sq hm).mpr (hu2.mono' (hm.pow 2) ?_)
    filter_upwards [hle] with η ha
    simp only [Real.norm_eq_abs,abs_pow,sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hs := fin_exp h hx
  refine ⟨hz,closed_exp hi h₀ h hs hZ ?_ (fun A => (hf A).hasSum)⟩
  let T := fun (s : Finset α) η => ∑ a ∈ s, W a η
  let D := fun s η => (T s η - Z η)^2
  have ht : Tendsto (fun s => ∫ η, D s η ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun η => 4 * U η ^ 2)
      (Eventually.of_forall fun s => ((ltwo (hs s)).sub hZ).integrable_sq.aestronglyMeasurable)
      (Eventually.of_forall fun s => ?_) (hu2.const_mul 4) ?_
    · filter_upwards [hu.1,hle] with η ha hb
      have hc : |T s η| ≤ U η := (Finset.abs_sum_le_sum_abs _ _).trans
        (sum_le_hasSum s (fun _ _ => abs_nonneg _) ha.hasSum)
      have hd := (abs_sub _ _).trans (add_le_add hc hb)
      have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs] at he
      simp only [D, Real.norm_eq_abs,abs_pow,sq_abs]
      nlinarith
    · filter_upwards [hz] with η ha
      have ht' : Tendsto (fun s => T s η) atTop (𝓝 (Z η)) := ha.hasSum
      simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using
        (ht'.sub (tendsto_const_nhds (x := Z η))).pow 2
  rw [integral_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := ht.sqrt
  rw [Real.sqrt_zero] at hh
  refine hh.congr fun s => ?_
  rw [dist_eq_norm, ← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, inner_L2]
  simp [D,T,Z,sq]

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
