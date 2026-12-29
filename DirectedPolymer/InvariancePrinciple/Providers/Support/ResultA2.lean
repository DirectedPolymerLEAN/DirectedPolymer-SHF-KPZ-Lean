module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation
public import DirectedPolymer.InvariancePrinciple.PolymerExpectation
public import DirectedPolymer.InvariancePrinciple.RescaledWalkPath
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

theorem A2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (w : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun w P)
  (hInt : ∀ j, Integrable (w j) P) (hPos : ∀ j, ∀ᵐ η ∂P, 0 ≤ w j η)
  (hMean : ∀ j, (∫ η, w j η ∂P) = 1) (x : LatticeSite d)
  (N : ℕ) (F : (ℕ → LatticeSite d) → ℝ)
  (hF : Integrable F (referenceWalkIncrementLaw p)) (hFm : Measurable F),
  (∀ᵐ η ∂P, Integrable (fun b => F b * ∏ j : Fin N, w (⟨j.val + 1, Nat.succ_pos _⟩,
      x + ∑ i ∈ Finset.range (j.val + 1), b i) η) (referenceWalkIncrementLaw p)) ∧
  Integrable (fun η => weightedPathExpectation p (fun j => w j η) x N F) P ∧
  (∫ η, weightedPathExpectation p (fun j => w j η) x N F ∂P) =
    ∫ b, F b ∂referenceWalkIncrementLaw p
) := by
  intro d p Ω _ P _ w hind hi hp hw x N F hF hm
  let R := referenceWalkIncrementLaw p
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  let site := fun (b : ℕ → LatticeSite d) (j : Fin N) =>
    ((⟨j.val + 1, Nat.succ_pos _⟩, x + ∑ i ∈ Finset.range (j.val + 1), b i) : ℕ+ × LatticeSite d)
  have hs (j : Fin N) : Measurable (fun b => (site b j).2) := by
    unfold site
    fun_prop
  let L := fun b η => ∏ j : Fin N, w (site b j) η
  have hL (b : ℕ → LatticeSite d) : (∫ η, L b η ∂P) = 1 := by
    have inj : Function.Injective (site b) := by
      intro j k h
      exact Fin.ext (Nat.succ.inj (congrArg (fun a : ℕ+ × LatticeSite d => a.1.val) h))
    exact ((hind.precomp inj).integral_fun_prod_eq_prod_integral
      (fun i => (hi _).aestronglyMeasurable)).trans (by simp [hw])
  have hLi (b : ℕ → LatticeSite d) : Integrable (L b) P := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (hL b))
  have hall : ∀ᵐ η ∂P, ∀ i, 0 ≤ w i η := ae_all_iff.mpr hp
  let H := fun η b => F b * L b η
  have hM : AEStronglyMeasurable (Function.uncurry H) (P.prod R) := by
    let v := fun i => (hi i).aemeasurable.mk (w i)
    have hv (n : ℕ+) : Measurable (fun a : Ω × LatticeSite d => v (n,a.2) a.1) := by
      apply measurable_from_prod_countable_left
      exact fun i => (hi (n,i)).aemeasurable.measurable_mk
    have hj (j : Fin N) : Measurable (fun a : Ω × (ℕ → LatticeSite d) =>
        v (site a.2 j) a.1) :=
      (hv ⟨j.val + 1, Nat.succ_pos _⟩).comp (measurable_fst.prodMk ((hs j).comp measurable_snd))
    have hvm := (hm.comp (measurable_snd (α := Ω))).mul
      (Finset.measurable_prod Finset.univ (fun j _ => hj j))
    have he : ∀ᵐ η ∂P, ∀ i, w i η = v i η :=
      ae_all_iff.mpr (fun i => (hi i).aemeasurable.ae_eq_mk)
    refine hvm.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z hz
    exact congrArg (F z.2 * ·) (Finset.prod_congr rfl (fun j _ => (hz (site z.2 j)).symm))
  have hint : Integrable (Function.uncurry H) (P.prod R) := by
    refine (integrable_prod_iff' hM).mpr ⟨ae_of_all _ (fun b => (hLi b).const_mul (F b)), ?_⟩
    apply hF.norm.congr
    refine ae_of_all _ fun b => ?_
    change ‖F b‖ = ∫ η, ‖F b * L b η‖ ∂P
    simp_rw [norm_mul]
    rw [integral_const_mul]
    have he : (fun η => ‖L b η‖) =ᵐ[P] L b := by
      filter_upwards [hall] with η h
      exact Real.norm_of_nonneg (Finset.prod_nonneg (fun j _ => h _))
    rw [integral_congr_ae he, hL, mul_one]
  refine ⟨hint.prod_right_ae, hint.integral_prod_left, ?_⟩
  change (∫ η, ∫ b, H η b ∂R ∂P) = ∫ b, F b ∂R
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  simp only [H, integral_const_mul, hL, mul_one]

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
