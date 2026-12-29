module
public import DirectedPolymer.FullPathOverlapSecondMomentRegime.Proofs.Stopping
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.OneStep
import Mathlib.Tactic

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.FiniteVolume.Overlaps

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
public section

open FreeEnergy

/-- Resample the future from an independent copy. The event is unchanged
by that resampling. The comparison outside the event is also required. -/
theorem integrateFuture {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → E) (R : Ω × Ω → E) (hm : Measurable V) (hd : IdentDistrib V R P (P.prod P))
    (s : Set E) (hs : MeasurableSet s)
    (hp : ∀ z y, R (z,y) ∈ s ↔ V z ∈ s)
    (f g : E → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun z => f (V z)) P) (hj : Integrable (fun z => g (V z)) P)
    (h : ∀ᵐ z ∂P,
      (V z ∈ s → (∫ y, f (R (z,y)) ∂P) ≤ ∫ y, g (R (z,y)) ∂P) ∧
      (V z ∉ s → 0 ≤ ∫ y, g (R (z,y)) ∂P)) :
    (∫ z in V ⁻¹' s, f (V z) ∂P) ≤ ∫ z, g (V z) ∂P := by
  let F := s.indicator f
  have hF : IdentDistrib (fun z => F (V z)) (fun z => F (R z)) P (P.prod P) :=
    hd.comp (hf.indicator hs)
  have hG : IdentDistrib (fun z => g (V z)) (fun z => g (R z)) P (P.prod P) := hd.comp hg
  have hI : Integrable (fun z => F (R z)) (P.prod P) := by
    apply hF.integrable_iff.mp
    exact (hi.indicator (hs.preimage hm)).congr (Eventually.of_forall fun z =>
      Set.indicator_comp_right V (s := s) (g := f) (x := z))
  have hJ := hG.integrable_iff.mp hj
  have he : (∫ z in V ⁻¹' s, f (V z) ∂P) = ∫ z, F (V z) ∂P := by
    rw [← integral_indicator (hs.preimage hm)]
    exact integral_congr_ae (Eventually.of_forall fun z =>
      Set.indicator_comp_right V (s := s) (g := f) (x := z))
  rw [he, hF.integral_eq, hG.integral_eq, integral_prod _ hI, integral_prod _ hJ]
  apply integral_mono_ae hI.integral_prod_left hJ.integral_prod_left
  filter_upwards [h] with z hz
  by_cases hz' : V z ∈ s
  · simpa only [F, Set.indicator_of_mem ((hp z _).mpr hz')] using hz.1 hz'
  · have ha (y) : F (R (z,y)) = 0 := Set.indicator_of_notMem (mt (hp z y).mp hz') _
    simp only [ha,integral_zero]
    exact hz.2 hz'

theorem pastValues {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (he : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → Ω → ℝ) (k : ℕ) :
    let W := fun (i : ℕ) (ξ : ℕ+ × LatticeSite d → ℝ) =>
      (normalizedPointToPlanePartitionFunction p ν β he ξ 0 i (Nat.zero_le _) 0).toReal
    let V := fun z j => ω j z
    let R := fun z j => resample {j : ℕ+ × LatticeSite d | k < j.1.val} ω j z
    ∀ i, i ≤ k → ∀ z y, W i (R (z,y)) = W i (V z) := by
  intro W V R i hi z y
  exact congrArg ENNReal.toReal (normalized_partitionFunctions_congr_on p ν β he
    (R (z,y)) (V z) 0 i (Nat.zero_le _) (fun j _ hj => by
      simp only [R,V,resample,Set.mem_ofPred_eq,ite_eq_right (not_lt.mpr (hj.trans hi))]) 0).2

theorem transportAlive {E Ω : Type*} (W : ℕ → E → ℝ) (V : Ω → E) (R : Ω × Ω → E)
    (k : ℕ) (h : ∀ i, i ≤ k → ∀ z y, W i (R (z,y)) = W i (V z)) :
    let A := fun j : ℕ => {η | ∀ i, i ≤ j → 1/2 ≤ W i η}
    ∀ j, j ≤ k → ∀ z y, R (z,y) ∈ A j ↔ V z ∈ A j := by
  intro A j hj z y
  constructor
  · intro hz i hi
    rw [← h i (hi.trans hj) z y]
    exact hz i hi
  · intro hz i hi
    rw [h i (hi.trans hj) z y]
    exact hz i hi

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
