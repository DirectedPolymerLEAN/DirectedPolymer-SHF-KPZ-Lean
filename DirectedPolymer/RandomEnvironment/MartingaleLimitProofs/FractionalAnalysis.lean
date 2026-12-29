module

public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.RealAnalysis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace DirectedPolymer.Internal.MartingaleLimits
public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem rpow_tail_bound (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ t : ℝ, 0 ≤ t → (C : ℝ) ≤ t ^ θ → t ^ θ ≤ δ * t := by
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr hθ1)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  let K : ℝ := max 1 T
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨⟨K ^ θ, Real.rpow_nonneg hK.le θ⟩, ?_⟩
  intro t ht0 hpow
  have hKt : K ≤ t := (Real.rpow_le_rpow_iff hK.le ht0 hθ0).mp hpow
  have htpos : 0 < t := hK.trans_le hKt
  have hb : t ^ (-(1-θ)) ≤ δ := (hT t ((le_max_right 1 T).trans hKt)).le
  calc
    t ^ θ = t ^ (-(1-θ) + 1) := by congr 1; ring
    _ = t ^ (-(1-θ)) * t := by rw [Real.rpow_add htpos, Real.rpow_one]
    _ ≤ δ * t := mul_le_mul_of_nonneg_right hb ht0

theorem fractional_uniform_integrable [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) P)
    (hn : ∀ n η, 0 ≤ f n η) (hmean : ∀ n, (∫ η, f n η ∂P) = 1)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    UniformIntegrable (fun n η => (f n η) ^ θ) 1 P := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun η => (f n η) ^ θ) P :=
    (Real.continuous_rpow_const hθ0.le).comp_aestronglyMeasurable (hf n).aestronglyMeasurable
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top hm
  intro ε hε
  by_cases he : ε = ∞
  · exact ⟨0, fun _ => he ▸ le_top⟩
  have hδ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he
  obtain ⟨C, hC⟩ := rpow_tail_bound θ hθ0 hθ1 ε.toReal hδ
  refine ⟨C, fun n => ?_⟩
  have hset : NullMeasurableSet {η | C ≤ ‖(f n η) ^ θ‖₊} P :=
    nullMeasurableSet_le aemeasurable_const (hm n).nnnorm.aemeasurable
  calc
    _ ≤ eLpNorm (fun η => ε.toReal * f n η) 1 P := by
      apply eLpNorm_mono_real ((hm n).indicator₀ hset)
      intro η
      by_cases hx : C ≤ ‖(f n η) ^ θ‖₊
      · rw [Set.indicator_of_mem (show η ∈ {η | C ≤ ‖(f n η) ^ θ‖₊} from hx), Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (hn n η) θ)]
        apply hC (f n η) (hn n η)
        have hx' : (C : ℝ) ≤ ‖(f n η) ^ θ‖ := NNReal.coe_le_coe.mpr hx
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hn n η) θ)] using hx'
      · rw [Set.indicator_of_notMem (show η ∉ {η | C ≤ ‖(f n η) ^ θ‖₊} from hx), norm_zero]
        exact mul_nonneg hδ.le (hn n η)
    _ = ENNReal.ofReal ε.toReal := by
      rw [norm_one_eq_integral_of_nonneg ((hf n).const_mul ε.toReal)
        (fun η => mul_nonneg hδ.le (hn n η)), integral_const_mul, hmean, mul_one]
    _ = ε := ENNReal.ofReal_toReal he

theorem fractional_integrals_tendsto [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Integrable (f n) P) (hn : ∀ n η, 0 ≤ f n η)
    (hmean : ∀ n, (∫ η, f n η ∂P) = 1)
    (hlim : ∀ᵐ η ∂P, Tendsto (fun n => f n η) atTop (𝓝 (g η)))
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    UniformIntegrable (fun n η => (f n η) ^ θ) 1 P ∧
    (∀ n, Integrable (fun η => (f n η) ^ θ) P) ∧
    Integrable (fun η => (g η) ^ θ) P ∧
    Tendsto (fun n => ∫ η, (f n η) ^ θ ∂P) atTop (𝓝 (∫ η, (g η) ^ θ ∂P)) := by
  have hui := fractional_uniform_integrable f hf hn hmean θ hθ0 hθ1
  have hp : ∀ᵐ η ∂P, Tendsto (fun n => (f n η) ^ θ) atTop (𝓝 ((g η) ^ θ)) := by
    filter_upwards [hlim] with η hη
    exact hη.rpow_const (Or.inr hθ0.le)
  have hi (n : ℕ) : Integrable (fun η => (f n η) ^ θ) P :=
    memLp_one_iff_integrable.mp (hui.memLp n)
  have hgi := hui.integrable_of_ae_tendsto hp
  have hl1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    hui.aestronglyMeasurable (hui.memLp_of_ae_tendsto hp) hui.1 hp
  exact ⟨hui, hi, hgi, tendsto_integral_of_L1' _ (Eventually.of_forall hi) hl1⟩

end
end DirectedPolymer.Internal.MartingaleLimits
