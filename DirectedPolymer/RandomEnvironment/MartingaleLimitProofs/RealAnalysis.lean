module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace DirectedPolymer.Internal.MartingaleLimits
public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem norm_one_eq_integral_abs {f : Ω → ℝ} (hf : Integrable f P) :
    eLpNorm f 1 P = ENNReal.ofReal (∫ η, |f η| ∂P) := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  simp_rw [Real.enorm_eq_ofReal_abs]
  exact (ofReal_integral_eq_lintegral_ofReal hf.abs
    (Eventually.of_forall fun η => abs_nonneg (f η))).symm

theorem norm_one_eq_integral_of_nonneg {f : Ω → ℝ} (hf : Integrable f P)
    (hpos : ∀ η, 0 ≤ f η) :
    eLpNorm f 1 P = ENNReal.ofReal (∫ η, f η ∂P) := by
  rw [norm_one_eq_integral_abs hf]
  simp_rw [abs_of_nonneg (hpos _)]

theorem abs_sub_eq_add_sub_min (a b : ℝ) : |a-b| = a+b-2*min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem uniform_integrability_criteria [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Integrable (f n) P) (hg : Integrable g P)
    (hn : ∀ n η, 0 ≤ f n η) (hgn : ∀ η, 0 ≤ g η)
    (hmean : ∀ n, (∫ η, f n η ∂P) = 1)
    (hlim : ∀ᵐ η ∂P, Tendsto (fun n => f n η) atTop (𝓝 (g η))) :
    (UniformIntegrable f 1 P ↔
      Tendsto (fun n => eLpNorm (f n - g) 1 P) atTop (𝓝 0)) ∧
    (UniformIntegrable f 1 P ↔ (∫ η, g η ∂P) = 1) := by
  have hnorm (n : ℕ) : eLpNorm (f n) 1 P = 1 := by
    rw [norm_one_eq_integral_of_nonneg (hf n) (hn n), hmean n, ENNReal.ofReal_one]
  have hui_iff : UniformIntegrable f 1 P ↔
      Tendsto (fun n => eLpNorm (f n - g) 1 P) atTop (𝓝 0) := by
    constructor
    · intro h
      exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
        (fun n => (hf n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hg) h.1 hlim
    · intro h
      exact ⟨unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top
        (fun n => (memLp_one_iff_integrable.mpr (hf n))) (memLp_one_iff_integrable.mpr hg) h,
        ⟨1, fun n => (hnorm n).le⟩⟩
  refine ⟨hui_iff, ⟨?_, ?_⟩⟩
  · intro h
    have hc := tendsto_integral_of_L1' g (Eventually.of_forall hf) (hui_iff.mp h)
    simp_rw [hmean] at hc
    exact (tendsto_nhds_unique tendsto_const_nhds hc).symm
  · intro hgmean
    apply hui_iff.mpr
    have hmin_int (n : ℕ) : Integrable (fun η => min (f n η) (g η)) P :=
      (hf n).inf hg
    have hmin_lim : ∀ᵐ η ∂P,
        Tendsto (fun n => min (f n η) (g η)) atTop (𝓝 (g η)) := by
      filter_upwards [hlim] with η hη
      simpa only [min_self] using hη.min (tendsto_const_nhds (x := g η))
    have hc := tendsto_integral_of_dominated_convergence g
      (fun n => (hmin_int n).aestronglyMeasurable) hg
      (fun n => Eventually.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn n η) (hgn η))]
        exact min_le_right _ _) hmin_lim
    rw [hgmean] at hc
    have hform (n : ℕ) : eLpNorm (f n - g) 1 P =
        ENNReal.ofReal (1 + 1 - 2 * (∫ η, min (f n η) (g η) ∂P)) := by
      rw [norm_one_eq_integral_abs ((hf n).sub hg)]
      congr 1
      simp_rw [Pi.sub_apply, abs_sub_eq_add_sub_min]
      rw [integral_sub (show Integrable (fun η => f n η + g η) P from (hf n).add hg)
          ((hmin_int n).const_mul 2),
        integral_add (hf n) hg, integral_const_mul, hmean, hgmean]
    simp_rw [hform]
    have ht := ENNReal.tendsto_ofReal
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hc) :
        Tendsto (fun n => 1 + 1 - 2 * (∫ η, min (f n η) (g η) ∂P))
          atTop (𝓝 (1 + 1 - 2 * 1)))
    norm_num at ht ⊢
    exact ht

end
end DirectedPolymer.Internal.MartingaleLimits
