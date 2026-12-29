module
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Adapted from the private Path Overlap Lean project, StrongDisorderThreshold/
EndpointTailAnalytic.lean. Li, Sun, Wei and Zhang, Appendix A, lines 2544–2603.
The extended-valued layer-cake argument carries over without an a.s. finiteness premise. -/
open Set

theorem lintegral_lt_top_of_power_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℝ≥0∞) (hF : AEMeasurable F P)
    (a p : ℝ) (ha : 0 < a) (hp : p < -1)
    (hTail : ∀ t : ℝ, a < t →
      P {z | ENNReal.ofReal t < F z} ≤ ENNReal.ofReal (Real.rpow t p)) :
    (∫⁻ z, F z ∂P) < ⊤ := by
  let H : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.rpow t p)
  let C : ℝ≥0∞ := ENNReal.ofReal a + ∫⁻ t in Ioi a, H t
  have hC : C < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      (integrableOn_Ioi_rpow_of_lt hp ha).lintegral_lt_top⟩
  have hbound (n : ℕ) : (∫⁻ z, min (F z) (n : ℝ≥0∞) ∂P) ≤ C := by
    let f : Ω → ℝ := fun z => (min (F z) (n : ℝ≥0∞)).toReal
    have hfin (z : Ω) : min (F z) (n : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
    have hfm : AEMeasurable f P := (hF.min aemeasurable_const).ennreal_toReal
    have hfn : ∀ᵐ z ∂P, 0 ≤ f z := .of_forall fun _ => ENNReal.toReal_nonneg
    have heq : (fun z => ENNReal.ofReal (f z)) =
        fun z => min (F z) (n : ℝ≥0∞) := by
      funext z
      exact ENNReal.ofReal_toReal (hfin z)
    rw [← heq, lintegral_eq_lintegral_meas_lt P hfn hfm,
      ← Ioc_union_Ioi_eq_Ioi ha.le,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hlow : (∫⁻ t in Ioc (0 : ℝ) a, P {z | t < f z}) ≤ ENNReal.ofReal a := by
      calc
        _ ≤ ∫⁻ _t in Ioc (0 : ℝ) a, (1 : ℝ≥0∞) :=
          lintegral_mono fun _ => prob_le_one
        _ = _ := by
          simp only [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    have hhigh : (∫⁻ t in Ioi a, P {z | t < f z}) ≤ ∫⁻ t in Ioi a, H t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      apply le_trans (measure_mono (fun z hz => ?_)) (hTail t ht)
      have hlt : ENNReal.ofReal t < min (F z) (n : ℝ≥0∞) :=
        (ENNReal.ofReal_lt_iff_lt_toReal (ha.trans ht).le (hfin z)).mpr hz
      exact hlt.trans_le (min_le_left _ _)
    exact add_le_add hlow hhigh
  have hsup (z : Ω) : (⨆ n : ℕ, min (F z) (n : ℝ≥0∞)) = F z := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc
    (∫⁻ z, F z ∂P) = ∫⁻ z, ⨆ n : ℕ, min (F z) (n : ℝ≥0∞) ∂P := by
      simp only [hsup]
    _ = ⨆ n : ℕ, ∫⁻ z, min (F z) (n : ℝ≥0∞) ∂P := by
      apply lintegral_iSup' (fun _ => hF.min aemeasurable_const)
      exact .of_forall fun _ n m hnm => min_le_min_left _ (by exact_mod_cast hnm)
    _ ≤ C := iSup_le hbound
    _ < ⊤ := hC

theorem exists_large_power_tail_of_lintegral_eq_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℝ≥0∞) (hF : AEMeasurable F P)
    (hTop : (∫⁻ z, F z ∂P) = ⊤) (ρ : ℝ) (hρ : 0 < ρ) (U : ℝ) :
    ∃ u : ℝ, 1 < u ∧ U ≤ u ∧
      ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤ P {z | ENNReal.ofReal u < F z} := by
  by_contra hNot
  let a := max 1 U
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  have hTail (t : ℝ) (ht : a < t) :
      P {z | ENNReal.ofReal t < F z} ≤ ENNReal.ofReal (Real.rpow t (-1 - ρ)) := by
    have hOne : 1 < t := (le_max_left 1 U).trans_lt ht
    have hU : U ≤ t := (le_max_right 1 U).trans ht.le
    have hNotTail : ¬ ENNReal.ofReal (Real.rpow t (-1 - ρ)) ≤
        P {z | ENNReal.ofReal t < F z} := fun h => hNot ⟨t, hOne, hU, h⟩
    exact (lt_of_not_ge hNotTail).le
  have hfinite := lintegral_lt_top_of_power_tail_bound P F hF a (-1 - ρ)
    ha (sub_lt_self _ hρ) hTail
  rw [hTop] at hfinite
  exact lt_irrefl _ hfinite

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
