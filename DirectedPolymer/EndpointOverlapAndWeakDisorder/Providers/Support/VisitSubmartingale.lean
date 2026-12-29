module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitRestricted
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitRestore
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



variable {d : ℕ+} {Ω : Type u} [mΩ : MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (ω j))
  (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)

include hm hi hl in
set_option maxHeartbeats 950000 in
/-- After shifting the time origin to k, the unnormalized maximum is a
nonnegative submartingale. The supremum is over sites at that fixed time. -/
theorem visit_submartingale (k : ℕ+) :
    let W := fun n η => normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 n (Nat.zero_le _) x
    let J := fun (n : ℕ) η => (W (k.val+n) η).toReal *
      visitSup p β x k (k.val+n) (Nat.le_add_right _ _) (fun j => ω j η)
    ∃ ℱ : Filtration ℕ mΩ, Submartingale J ℱ P ∧ 0 ≤ J := by
  intro W J
  let F := disorderFiltration ω hm
  let ℱ : Filtration ℕ mΩ := ⟨fun n => F (k.val+n),fun _ _ h => F.mono (Nat.add_le_add_left h _),
    fun _ => F.le _⟩
  let R := fun (n : ℕ) => visitMass p ν β hExp ω x k (k.val+n) (Nat.le_add_right _ _)
  have hr (n y) : Measurable[ℱ n] (R n y) :=
    visitMass_measurable p ν β hExp ω hm x k _ _ y
  have hw (n) : Measurable[ℱ n] (W (k.val+n)) :=
    (partitionFunctions_measurable_past p ν β hExp ω hm 0 _ (Nat.zero_le _) x).2
  have h1 (n : ℕ) := pointToPlane_first_moment p ν β hExp P ω hm hi hl
    0 (k.val+n) (Nat.zero_le _) x
  have hf (n : ℕ) : ∀ᵐ η ∂P, W (k.val+n) η ≠ ∞ := (h1 n).2.2
  have he (n η) (h : W (k.val+n) η ≠ ∞) :
      (⨆ y, (R n y η).toReal) = J n η :=
    visitMass_sup p ν β hExp ω x k _ (Nat.le_add_right _ _) η h
  have hJ : StronglyAdapted ℱ J := by
    intro n
    have hh : J n = (fun η => if W (k.val+n) η ≠ ∞ then
        ⨆ y, (R n y η).toReal else 0) := by
      funext η
      split_ifs with hh
      · exact (he n η hh).symm
      · dsimp only [J]
        rw [not_not.mp hh, ENNReal.toReal_top,zero_mul]
    rw [hh]
    exact (Measurable.ite (measurableSet_eq_fun (hw n) measurable_const).compl
      (Measurable.iSup fun y => (hr n y).ennreal_toReal) measurable_const).stronglyMeasurable
  have hJi (n) : Integrable (J n) P := (visit_integrable p ν β hExp P ω hm hi hl
    x k _ (Nat.le_add_right _ _)).2
  refine ⟨ℱ,⟨hJ,?_,hJi⟩,fun n η =>
    mul_nonneg ENNReal.toReal_nonneg (visitSup_bounds p β x k _ _ _).1⟩
  intro i n hin
  have hbound (y) : (fun η => (R n y η).toReal) ≤ᵐ[P] J n := by
    filter_upwards [hf n] with η hη
    rw [← he n η hη]
    apply le_ciSup (f := fun z => (R n z η).toReal) _ y
    exact ⟨(W (k.val+n) η).toReal,Set.forall_mem_range.mpr fun z =>
      ENNReal.toReal_mono hη (visitMass_le p ν β hExp ω x k _ _ z η)⟩
  have hle (y) : (fun η => (R i y η).toReal) ≤ᵐ[P] P[J n | ℱ i] := by
    have hmr : AEMeasurable (R n y) P := ((hr n y).mono (ℱ.le _) le_rfl).aemeasurable
    have hfin : (∫⁻ η, R n y η ∂P) ≠ ∞ := by
      refine ne_top_of_le_ne_top (show (∫⁻ η, W (k.val+n) η ∂P) ≠ ∞ from
        ne_of_eq_of_ne (h1 n).2.1 ENNReal.one_ne_top) ?_
      exact lintegral_mono (fun η => visitMass_le p ν β hExp ω x k _ _ y η)
    have hc : condLExp (ℱ i) P (R n y) =ᵐ[P] R i y :=
      visitMass_cond p ν β hExp P ω hm hi hl x k _ _ (Nat.le_add_right _ i)
        (Nat.add_le_add_left hin _) y
    have hi' := integrable_toReal_of_lintegral_ne_top hmr hfin
    exact ((hc.fun_comp ENNReal.toReal).symm.trans (toReal_condLExp (ℱ i) hmr hfin)).le.trans
      (condExp_mono hi' (hJi n) (hbound y))
  filter_upwards [hf i,ae_all_iff.mpr hle] with η hη hall
  rw [← he i η hη]
  exact ciSup_le hall

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
