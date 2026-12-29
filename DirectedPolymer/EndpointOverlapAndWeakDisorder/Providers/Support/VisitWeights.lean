module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitLaw
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



open PredictiveOverlapAndSecondMoments OverlapAndLayerRemoval.Proofs

set_option maxHeartbeats 720000 in
/-- On a fixed background, apply the test to each site. Truncating the
restored mass before taking the supremum leaves just the one-site tail. -/
theorem visit_on_layer {ι : Type v} [Countable ι] [Nonempty ι]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {ω : ι → Ω → ℝ} {π : ι → ℝ} {Y : ℝ → ℝ}
    (hi : iIndepFun ω P) (hl : ∀ i, IdentDistrib (ω i) id P ν)
    (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hy : ∀ x, 0 < Y x) (hm : Measurable Y) (hY : Integrable Y ν)
    (hone : (∫ x, Y x ∂ν) = 1) (ha : 0 < ∫ x, max 0 (Y x - 1) ∂ν)
    {W J : Ω → ℝ} (hint : Integrable J P)
    {U L : ℝ} (hu : 0 ≤ U) (hL : 0 < L) (c : ℝ)
    (hr : ∀ᵐ η ∂P, W η = U * (∑' j, π j * Y (ω j η)) ∧
      J η = ⨆ i, U * (π i * Y (ω i η))) :
    (∫ η, J η ∂P) ≤ (L / (∫ x, max 0 (Y x - 1) ∂ν)) *
      (∫ η, |W η - c| ∂P) + U * ∫ x in {x | L < Y x}, Y x ∂ν := by
  let a := ∫ x, max 0 (Y x - 1) ∂ν
  let K := ∫ η, |W η - c| ∂P
  let A := {x | L < Y x}
  let T := A.indicator Y
  let B := ∫ x in A, Y x ∂ν
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm
  have hT : Measurable T := hm.indicator hA
  have ht (i) : IdentDistrib (fun η => T (ω i η)) T P ν := (hl i).comp hT
  have hT0 (i η) : 0 ≤ T (ω i η) := Set.indicator_nonneg (fun x _ => (hy x).le) _
  have hb (i) : (∫ η, T (ω i η) ∂P) ≤ B :=
    ((ht i).integral_eq.trans (integral_indicator hA)).le
  have hti (i) := (ht i).integrable_iff.mpr (hY.indicator hA)
  obtain ⟨hss,hint',hb'⟩ := weights_expectation_le hp hs hT0 hti hb
  have hY' (i) : IdentDistrib (fun η => Y (ω i η)) Y P ν := (hl i).comp hm
  have hmain (i) : L * (U * π i) ≤ L / a * K := by
    have h := visit_test_coordinate hp hs (hi.comp (fun _ => Y) (fun _ => hm))
      (fun _ _ => hy _) (fun j => (hY' j).integrable_iff.mpr hY)
      (fun j => (hY' j).integral_eq.trans hone) i U c
    have he : (∫ η, max 0 (Y (ω i η) - 1) ∂P) = a :=
      ((hY' i).comp (measurable_const.max (measurable_id.sub_const 1))).integral_eq
    have he' : U * π i * a ≤ K := by
      rw [← he]
      exact h.trans_eq (integral_congr_ae (hr.mono fun η hη => congrArg (fun t => |t - c|) hη.1.symm))
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he' hL.le)
  let R := fun η => ∑' i, π i * T (ω i η)
  have hle : ∀ᵐ η ∂P, J η ≤ L / a * K + U * R η := by
    filter_upwards [hr,hss] with η hη hsη
    rw [hη.2]
    apply ciSup_le
    intro i
    have ht' : π i * T (ω i η) ≤ R η :=
      hsη.le_tsum i (fun j _ => mul_nonneg (hp j) (hT0 j η))
    refine le_trans ?_ (add_le_add (hmain i) (mul_le_mul_of_nonneg_left ht' hu))
    by_cases h : L < Y (ω i η)
    · rw [show T (ω i η) = Y (ω i η) from Set.indicator_of_mem (show ω i η ∈ A from h) Y]
      exact le_add_of_nonneg_left (mul_nonneg hL.le (mul_nonneg hu (hp i)))
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hu (mul_nonneg (hp i) (hT0 i η)))
      rw [← mul_assoc, mul_comm L]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (mul_nonneg hu (hp i))
  have h := integral_mono_ae hint ((integrable_const _).add (hint'.const_mul U)) hle
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (hint'.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb' hu))

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
