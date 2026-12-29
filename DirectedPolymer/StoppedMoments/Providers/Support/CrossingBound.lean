module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

lemma crossing_bound {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, Measurable (W n)) (a : ℝ≥0∞) (h₀ : ∀ ζ, W 0 ζ ≤ a)
    (r : ℝ) (hr : 0 < r)
    (he : ∀ k : ℕ, MeasurableSet {ζ | firstCrossingTime W a ζ = (k : WithTop ℕ)})
    (restart : ∀ k N : ℕ, k ≤ N →
      let E := {ζ | firstCrossingTime W a ζ = (k : WithTop ℕ)}
      (∫⁻ ζ in E, W N ζ ^ r ∂P) ≤ (∫⁻ ζ in E, W k ζ ^ r ∂P) * (∫⁻ ζ, W (N-k) ζ ^ r ∂P)) :
    let H := valueAtFirstCrossing W a
    let θ := ∫⁻ ζ, H ζ ^ r ∂P
    θ < 1 → ∀ N, (∫⁻ ζ, W N ζ ^ r ∂P) ≤ a ^ r / (1-θ) := by
  intro H θ ht N
  let E := fun k : ℕ => {ζ | firstCrossingTime W a ζ = (k : WithTop ℕ)}
  let Z := fun k ζ => W k ζ ^ r
  let b := a^r / (1-θ)
  have hmz (k) : Measurable (Z k) := (hm k).pow_const _
  induction N using Nat.strong_induction_on with
  | h N ih =>
    let I := Finset.Icc 1 N
    have hu (ζ) : Z N ζ ≤ a^r + ∑ k ∈ I, (E k).indicator (Z N) ζ := by
      by_cases h : W N ζ ≤ a
      · exact le_add_right (ENNReal.rpow_le_rpow h hr.le)
      have hn : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact h (h₀ ζ))
      have hh : firstCrossingTime W a ζ ≤ (N : WithTop ℕ) :=
        hittingAfter_le_iff.mpr ⟨N, ⟨hn,le_rfl⟩, show W N ζ ∈ Set.Ici a from (not_le.mp h).le⟩
      obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hh)
      have hmem : k ∈ I := Finset.mem_Icc.mpr
        ⟨(((B1 W a ζ).1 k).mp hk.symm).1, WithTop.coe_le_coe.mp (hk.trans_le hh)⟩
      refine le_add_left (le_trans ?_ (Finset.single_le_sum (f := fun i => (E i).indicator (Z N) ζ)
        (fun _ _ => zero_le) hmem))
      exact (Set.indicator_of_mem (show ζ ∈ E k from hk.symm) (Z N)).ge
    have hθ : (∑ k ∈ I, ∫⁻ ζ in E k, Z k ζ ∂P) ≤ θ := by
      have heq (k) : (∫⁻ ζ in E k, Z k ζ ∂P) = ∫⁻ ζ, (E k).indicator (Z k) ζ ∂P := (lintegral_indicator (he k) (Z k)).symm
      simp_rw [heq]
      rw [← lintegral_finsetSum I (f := fun k => (E k).indicator (Z k))
        (fun k _ => (hmz k).indicator (he k))]
      refine lintegral_mono fun ζ => ?_
      by_cases hx : ∃ k ∈ I, ζ ∈ E k
      · obtain ⟨k,hk,hk'⟩ := hx
        rw [Finset.sum_eq_single_of_mem k hk, Set.indicator_of_mem hk']
        · exact le_of_eq (congrArg (fun x : ℝ≥0∞ => x ^ r) ((B1 W a ζ).2.2.2 k hk').symm)
        · intro j _ hj
          exact Set.indicator_of_notMem (s := E j) (a := ζ) (fun h => hj (WithTop.coe_injective
            ((show firstCrossingTime W a ζ = (j : WithTop ℕ) from h).symm.trans hk'))) (Z j)
      rw [Finset.sum_eq_zero (fun k hk => Set.indicator_of_notMem
        (show ζ ∉ E k from fun h => hx ⟨k,hk,h⟩) (Z k))]
      exact zero_le
    calc
      _ ≤ ∫⁻ ζ, a^r + ∑ k ∈ I, (E k).indicator (Z N) ζ ∂P := lintegral_mono hu
      _ = a^r + ∑ k ∈ I, ∫⁻ ζ in E k, Z N ζ ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum I (f := fun k => (E k).indicator (Z N))
            (fun k _ => (hmz N).indicator (he k))]
        exact congrArg (a^r + ·) (Finset.sum_congr rfl fun k _ => lintegral_indicator (he k) (Z N))
      _ ≤ a^r + ∑ k ∈ I, (∫⁻ ζ in E k, Z k ζ ∂P) * b := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
        obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
        exact (restart k N h2).trans (mul_le_mul_right (ih (N-k) (by omega)) _)
      _ ≤ a^r + θ * b := by rw [← Finset.sum_mul]; exact add_le_add le_rfl (mul_le_mul_left hθ _)
      _ = b := by
        have hdiv : (1-θ) * b = a^r := ENNReal.mul_div_cancel (tsub_pos_iff_lt.mpr ht).ne'
          (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
        rw [← hdiv, ← add_mul, tsub_add_cancel_of_le ht.le, one_mul]

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
