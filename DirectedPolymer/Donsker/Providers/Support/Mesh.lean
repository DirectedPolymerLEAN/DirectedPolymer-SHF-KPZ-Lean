module

public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance

public import DirectedPolymer.Donsker.ReferenceWalkCovariance
public import DirectedPolymer.Donsker.IsBrownianMotionLaw
public import DirectedPolymer.Donsker.Providers.Support.Blocks
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u v w
namespace DirectedPolymer.Internal.Donsker.Proofs
public section

open DirectedPolymer.Internal.Donsker.WalkLimits
open DirectedPolymer.Internal.Donsker.Scalar
open scoped Real
noncomputable section
variable {d : ℕ+}
abbrev Paths (d : ℕ+) := C(Time, Direction d)
def mesh (n : ℕ) (s : Time) : Time :=
  ⟨(⌊(n : ℝ) * s.val⌋₊ : ℝ) / n, by
    refine ⟨by positivity, ?_⟩
    rcases eq_or_ne n 0 with h|h
    · simp [h]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n),one_mul]
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) s.property.1)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) s.property.2)⟩

theorem mesh_limit (s : Time) : Tendsto (fun n => (mesh n s).val) atTop (𝓝 s.val) := by
  simpa only [mesh, Function.comp_def, mul_comm s.val] using
    (tendsto_nat_floor_mul_div_atTop s.property.1).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem mesh_sum (p : PMF (LatticeSite d)) (u : Direction d) (n : ℕ) (b : Path d) (s : Time) :
    proj u (path p n b (mesh n s)) =
      (√n)⁻¹ * ∑ k ∈ Finset.range ⌊(n : ℝ)*s.val⌋₊, X p u k b := by
  rw [projected_path]
  by_cases hn : n = 0
  · simp [hn,donskerProcess]
  rw [donskerProcess_apply_eq _ _ _ _ hn]
  have he : (n : ℝ) * (mesh n s).val = (⌊(n : ℝ)*s.val⌋₊ : ℝ) :=
    mul_div_cancel₀ _ (by positivity)
  rw [he, Nat.floor_natCast]
  simp [div_eq_inv_mul]

theorem mesh_proj_diff (p : PMF (LatticeSite d)) (u : Direction d)
    (s t : Time) (hst : s ≤ t) (n : ℕ) (b : Path d) :
    proj u (path p n b (mesh n t) - path p n b (mesh n s)) =
      bsum s.val t.val n (X p u) b := by
  have hp (a b : Direction d) : proj u (a-b) = proj u a - proj u b := by
    simp [proj, mul_sub, Finset.sum_sub_distrib]
  rw [hp, mesh_sum, mesh_sum, bsum_eq_sub _ _ hst, mul_sub]

variable {p : PMF (LatticeSite d)} {m : ℕ → ℕ} {μ : ProbabilityMeasure (Paths d)}
theorem mesh_eval {ι : Type} [Fintype ι]
    (ht : TendstoInDistribution (fun n => path p (m n)) atTop id
      (fun _ => Walk p) (μ : Measure _)) (hm : Tendsto m atTop atTop) (t : ι → Time) :
    TendstoInDistribution (fun n b i => path p (m n) b (mesh (m n) (t i))) atTop
      (fun y : Paths d => fun i => y (t i)) (fun _ => Walk p) (μ : Measure _) := by
  let a (n : ℕ) (i : ι) := (mesh (m n) (t i)).val
  let a₀ (i : ι) := (t i).val
  have ha : Tendsto a atTop (𝓝 a₀) :=
    tendsto_pi_nhds.mpr fun i => (mesh_limit (t i)).comp hm
  have hmeas : TendstoInMeasure (Walk p) (fun n _ => a n) atTop (fun _ => a₀) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => measurable_const.aestronglyMeasurable)
      (.of_forall fun _ => ha)
  let g (z : Paths d × (ι → ℝ)) (i : ι) := z.1 (Set.projIcc 0 1 zero_le_one (z.2 i))
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    exact continuous_fst.eval (continuous_projIcc.comp ((continuous_apply i).comp continuous_snd))
  have aux := ht.continuous_comp_prodMk_of_tendstoInMeasure_const hg hmeas
    (fun _ => measurable_const.aemeasurable)
  apply aux.congr
  · intro n
    exact .of_forall fun b => funext fun i => by simp only [g,a,Set.projIcc_val]
  · exact .of_forall fun y => funext fun i => by simp only [g,a₀,Set.projIcc_val,id_eq]
end

end
end DirectedPolymer.Internal.Donsker.Proofs
