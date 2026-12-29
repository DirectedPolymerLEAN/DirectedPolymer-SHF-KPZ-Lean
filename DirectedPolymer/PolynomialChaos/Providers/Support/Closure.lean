module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Group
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

theorem partial_le (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
    (h : ∀ A, MemLp (chaosMonomial ξ A) 2 P) (hx : HasPolynomialChaos P ξ ψ X)
    (s : Finset (Finset ι)) :
    ‖∑ A ∈ s, ψ A • (h A).toLp _‖ ≤ ‖(ltwo hx).toLp _‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [energy hi h₀, ← real_inner_self_eq_norm_sq, inner_L2]
  simp only [← sq]
  exact sum_le_hasSum s (fun _ _ => mul_nonneg (sq_nonneg _)
    (Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
    (PC1_3 P ξ hi h₀ ψ X hx).2.1

theorem closed_exp {α : Type*} {l : Filter α} [l.NeBot]
    (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
    (h : ∀ A, MemLp (chaosMonomial ξ A) 2 P)
    {f : α → Finset ι → ℝ} {W : α → Ω → ℝ}
    (hx : ∀ a, HasPolynomialChaos P ξ (f a) (W a))
    (hy : MemLp Y 2 P)
    (ht : Tendsto (fun a => (ltwo (hx a)).toLp _) l (𝓝 (hy.toLp _)))
    (hf : ∀ A, Tendsto (fun a => f a A) l (𝓝 (ψ A))) :
    HasPolynomialChaos P ξ ψ Y := by
  let v := fun (g : Finset ι → ℝ) (s : Finset (Finset ι)) => ∑ A ∈ s, g A • (h A).toLp _
  let w := fun a => (ltwo (hx a)).toLp _
  have hb (s) (a) : dist (v ψ s) (v (f a) s) ≤ dist (hy.toLp _) (w a) := by
    have hv : Tendsto (fun b => v (f b) s) l (𝓝 (v ψ s)) :=
      tendsto_finsetSum s fun A _ => (hf A).smul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto' (hv.dist tendsto_const_nhds)
      (ht.dist tendsto_const_nhds) fun b => ?_
    have h' := partial_le hi h₀ h (sub_exp (hx b) (hx a)) s
    simp only [v,w,dist_eq_norm, ← Finset.sum_sub_distrib, ← sub_smul]
    rw [← MemLp.toLp_sub]
    exact h'
  refine ⟨hy,h,?_⟩
  change Tendsto (v ψ) atTop (𝓝 (hy.toLp _))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨a,ha⟩ := (Metric.tendsto_nhds.mp ht (ε / 3) h3).exists
  change dist (w a) (hy.toLp _) < _ at ha
  have hh : Tendsto (v (f a)) atTop (𝓝 (w a)) := expansion (hx a) h
  filter_upwards [Metric.tendsto_nhds.mp hh (ε / 3) h3] with s hs
  have hd := hb s a
  rw [dist_comm (hy.toLp _) (w a)] at hd
  exact lt_of_le_of_lt (dist_triangle _ (v (f a) s) _)
    (by linarith [dist_triangle (v (f a) s) (w a) (hy.toLp _)])

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
