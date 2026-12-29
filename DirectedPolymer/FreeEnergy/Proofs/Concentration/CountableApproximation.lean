module

public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- Pointwise domination of finite logarithmic sums once a fixed positive-mass atom is included. -/
theorem partial_log_domination {ι : Type*} (q : PMF ι) (X : ι → ℝ)
    (hpos : ∀ i, 0 < X i) (i0 : ι) (hi0 : i0 ∈ q.support)
    (hfin : (∑' i, q i * ENNReal.ofReal (X i)) ≠ ⊤)
    (S : Finset ι) (hS : i0 ∈ S) :
    |Real.log (∑ i ∈ S, (q i).toReal * X i)| ≤
      (∑' i, q i * ENNReal.ofReal (X i)).toReal +
        |Real.log (q i0).toReal + Real.log (X i0)| := by
  classical
  let A : ℝ := ∑ i ∈ S, (q i).toReal * X i
  let W : ℝ≥0∞ := ∑' i, q i * ENNReal.ofReal (X i)
  have hq0 : 0 < (q i0).toReal :=
    ENNReal.toReal_pos ((q.mem_support_iff i0).mp hi0) (q.apply_ne_top i0)
  have hterm (i : ι) : 0 ≤ (q i).toReal * X i :=
    mul_nonneg ENNReal.toReal_nonneg (hpos i).le
  have hlower : (q i0).toReal * X i0 ≤ A :=
    Finset.single_le_sum (fun i _ => hterm i) hS
  have hApos : 0 < A := (mul_pos hq0 (hpos i0)).trans_le hlower
  have hupper : A ≤ W.toReal := by
    have he := ENNReal.toReal_mono hfin (ENNReal.sum_le_tsum S
      (f := fun i => q i * ENNReal.ofReal (X i)))
    rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (q.apply_ne_top i) ENNReal.ofReal_ne_top)] at he
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos _).le] using he
  have hlo : Real.log (q i0).toReal + Real.log (X i0) ≤ Real.log A := by
    rw [← Real.log_mul hq0.ne' (hpos i0).ne']
    exact Real.log_le_log (mul_pos hq0 (hpos i0)) hlower
  have hup : Real.log A ≤ W.toReal := (Real.log_le_self hApos.le).trans hupper
  apply abs_le.mpr
  have hB := neg_abs_le (Real.log (q i0).toReal + Real.log (X i0))
  have hW0 : 0 ≤ W.toReal := ENNReal.toReal_nonneg
  constructor
  · linarith only [hlo, hB, hW0]
  · exact hup.trans (le_add_of_nonneg_right (abs_nonneg _))

/-- Finite real logarithmic sums tend to the infinite positive finite mixture logarithm. -/
theorem partial_log_tendsto {ι : Type*} (q : PMF ι) (X : ι → ℝ)
    (hpos : ∀ i, 0 < X i) (i0 : ι) (hi0 : i0 ∈ q.support)
    (hfin : (∑' i, q i * ENNReal.ofReal (X i)) ≠ ⊤) :
    Tendsto (fun S : Finset ι => Real.log (∑ i ∈ S, (q i).toReal * X i)) atTop
      (nhds (Real.log (∑' i, q i * ENNReal.ofReal (X i)).toReal)) := by
  have hq0 : q i0 ≠ 0 := (q.mem_support_iff i0).mp hi0
  have hWpos : 0 < ∑' i, q i * ENNReal.ofReal (X i) := by
    exact (ENNReal.mul_pos hq0 (ENNReal.ofReal_pos.mpr (hpos i0)).ne').trans_le (ENNReal.le_tsum (f := fun i => q i * ENNReal.ofReal (X i)) i0)
  have hreal : (∑' i, q i * ENNReal.ofReal (X i)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hWpos.ne' hfin).ne'
  have ht := (ENNReal.hasSum_toReal hfin)
  rw [← ENNReal.tsum_toReal_eq (fun i => ENNReal.mul_ne_top (q.apply_ne_top i) ENNReal.ofReal_ne_top)] at ht
  have heq (i : ι) : (q i * ENNReal.ofReal (X i)).toReal = (q i).toReal * X i := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos i).le]
  simp_rw [heq] at ht
  exact (Real.continuousAt_log hreal).tendsto.comp ht

/-- Countable positive mixtures admit finite-sum logarithmic approximation without an entropy assumption. -/
theorem countable_partial_log_convergence {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (q : PMF ι) (X : ι → Ω → ℝ)
    (hMeas : ∀ i, Measurable (X i)) (hpos : ∀ i η, 0 < X i η)
    (i0 : ι) (hi0 : i0 ∈ q.support) :
    let W (η : Ω) : ℝ≥0∞ := ∑' i, q i * ENNReal.ofReal (X i η)
    let F (S : Finset ι) (η : Ω) : ℝ := Real.log (∑ i ∈ S, (q i).toReal * X i η)
    (∀ᵐ η ∂P, W η ≠ ⊤) →
    Integrable (fun η => (W η).toReal) P →
    Integrable (fun η => Real.log (X i0 η)) P →
    (∀ S, Measurable (F S)) ∧
    Integrable (fun η => Real.log (W η).toReal) P ∧
    (∀ S, i0 ∈ S → Integrable (F S) P) ∧
    (∀ᵐ η ∂P, Tendsto (fun S : Finset ι => F S η) atTop (nhds (Real.log (W η).toReal))) ∧
    Tendsto (fun S : Finset ι => ∫ η, F S η ∂P) atTop
      (nhds (∫ η, Real.log (W η).toReal ∂P)) := by
  classical
  intro W F hfin hWint hlog
  let B (η : Ω) := Real.log (q i0).toReal + Real.log (X i0 η)
  let D (η : Ω) := (W η).toReal + |B η|
  have hD : Integrable D P := hWint.add (((integrable_const _).add hlog).abs)
  have hF (S : Finset ι) : Measurable (F S) :=
    (Finset.measurable_sum S (fun i _ => (hMeas i).const_mul (q i).toReal)).log
  have hbound (S : Finset ι) (hS : i0 ∈ S) : ∀ᵐ η ∂P, ‖F S η‖ ≤ D η := by
    filter_upwards [hfin] with η hη
    exact (Real.norm_eq_abs _).trans_le
      (partial_log_domination q (fun i => X i η) (fun i => hpos i η) i0 hi0 hη S hS)
  have hconv : ∀ᵐ η ∂P, Tendsto (fun S : Finset ι => F S η) atTop
      (nhds (Real.log (W η).toReal)) :=
    hfin.mono (fun η hη => partial_log_tendsto q (fun i => X i η)
      (fun i => hpos i η) i0 hi0 hη)
  have hevent : ∀ᶠ S : Finset ι in atTop, i0 ∈ S :=
    eventually_atTop.mpr ⟨{i0}, fun S hS => hS (Finset.mem_singleton_self i0)⟩
  have hFi (S : Finset ι) (hS : i0 ∈ S) : Integrable (F S) P :=
    hD.mono' (hF S).aestronglyMeasurable (hbound S hS)
  have hWmeas : Measurable W := Measurable.tsum
    (fun i => measurable_const.mul (hMeas i).ennreal_ofReal)
  have hGbound : ∀ᵐ η ∂P, ‖Real.log (W η).toReal‖ ≤ D η := by
    filter_upwards [hconv, hfin] with η hη hηfin
    apply le_of_tendsto hη.norm
    filter_upwards [hevent] with S hS
    exact (Real.norm_eq_abs _).trans_le
      (partial_log_domination q (fun i => X i η) (fun i => hpos i η) i0 hi0 hηfin S hS)
  refine ⟨hF, hD.mono' hWmeas.ennreal_toReal.log.aestronglyMeasurable hGbound,
    hFi, hconv, ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence D
    (Eventually.of_forall (fun S => (hF S).aestronglyMeasurable))
    (hevent.mono (fun S hS => hbound S hS)) hD hconv

end
end DirectedPolymer.Internal.FreeEnergy
