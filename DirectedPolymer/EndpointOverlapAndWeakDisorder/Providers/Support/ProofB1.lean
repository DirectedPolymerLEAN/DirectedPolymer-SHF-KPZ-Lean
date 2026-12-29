module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitRow
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



open PredictiveOverlapAndSecondMoments FreeEnergy

set_option maxHeartbeats 970000 in
theorem integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  let a := ∫ r, max 0 (Y r - 1) ∂ν
  0 < a ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (k : ℕ+) (N : ℕ) (hkN : (k : ℕ) ≤ N)
  (L : ℝ) (hL : 0 < L),
  let W : ℕ → Ω → ℝ := fun n η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 n (Nat.zero_le n) x).toReal
  let M : Ω → ℝ := fun η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      ⨆ y : LatticeSite d, polymerVisitProbability p w 0 N (Nat.zero_le _) x h
        ⟨(k : ℕ), Nat.zero_le _, hkN⟩ y
    else 0
  Integrable (fun η => W N η * M η) P ∧
    (∫ η, W N η * M η ∂P) ≤
      (L / a) * (∫ η, |W N η - W ((k : ℕ) - 1) η| ∂P) +
        ∫ r in {r | L < Y r}, Y r ∂ν
) := by
  intro ν _ β hExp Y hY a
  have ha : 0 < a := excess_positive ν β hExp Y (fun _ => rfl) hY
  refine ⟨ha,?_⟩
  intro d Ω _ p P _ ω hi hl x k N h L hL W M
  obtain ⟨v,hv,hvi,hvl,hvω⟩ := exists_measurable_iid_version P ν ω hl hi
  let F := fun η j => v j η
  let S := {j : ℕ+ × LatticeSite d | j.1 = k}
  let T := fun z j => resample S v j z
  let Z := fun n f => normalizedPointToPlanePartitionFunction p ν β hExp f 0 n (Nat.zero_le _) x
  let U := fun η => pointToPlanePartitionFunction p
    (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp (F η)) k) 0 N (Nat.zero_le _) x
  let J := fun f => (Z N f).toReal * visitSup p β x k N h f
  let D := fun f => |(Z N f).toReal - (Z ((k:ℕ)-1) f).toReal|
  let B := ∫ r in {r | L < Y r}, Y r ∂ν
  have hm (n) : Measurable (Z n) :=
    (normalized_partitionFunctions_measurable p ν β hExp (fun j (f : ℕ+ × LatticeSite d → ℝ) => f j)
      0 n (Nat.zero_le _) (fun j _ _ => measurable_pi_apply j) x).2
  have hd : IdentDistrib F T P (P.prod P) := identDistrib_resample S hv hvi
  have hJ : IdentDistrib (fun η => J (F η)) (fun z => J (T z)) P (P.prod P) :=
    hd.comp ((hm N).ennreal_toReal.mul (visitSup_measurable p β x k N h))
  have hD : IdentDistrib (fun η => D (F η)) (fun z => D (T z)) P (P.prod P) :=
    hd.comp (show Measurable D from by
      unfold D
      simp_rw [← Real.norm_eq_abs]
      exact ((hm N).ennreal_toReal.sub (hm ((k:ℕ)-1)).ennreal_toReal).norm)
  have hG : ∀ᵐ η ∂P, ∀ᵐ ξ ∂P, Z N (T (η,ξ)) ≠ ∞ := by
    apply Measure.ae_ae_of_ae_prod (p := fun z => Z N (T z) ≠ ∞)
    exact (hd.comp (hm N)).ae_snd (p := fun r => r ≠ ∞) (measurableSet_singleton _).compl
      (pointToPlane_first_moment p ν β hExp P v hv hvi hvl 0 N (Nat.zero_le _) x).2.2
  obtain ⟨hU,hUi,hU1⟩ := visit_deleted_mean p ν β hExp P v hv hvi hvl x k N h
  obtain ⟨hWi,hJi⟩ := visit_integrable p ν β hExp P v hv hvi hvl x k N h
  have hJT := hJ.integrable_iff.mp hJi
  have hDT := hD.integrable_iff.mp ((hWi N).sub (hWi _)).abs
  have heJ : (fun η => W N η * M η) =ᵐ[P] fun η => J (F η) := by
    filter_upwards [hvω] with η hη
    exact congrArg J (funext hη)
  have heD : (fun η => |W N η - W ((k:ℕ)-1) η|) =ᵐ[P] fun η => D (F η) := by
    filter_upwards [hvω] with η hη
    exact congrArg D (funext hη)
  refine ⟨hJi.congr heJ.symm,?_⟩
  let ZJ := fun η => ∫ ξ, J (T (η,ξ)) ∂P
  let ZD := fun η => ∫ ξ, D (T (η,ξ)) ∂P
  have hle : ∀ᵐ η ∂P, ZJ η ≤ L / a * ZD η + (U η).toReal * B := by
    filter_upwards [hU,hG,hJT.prod_right_ae] with η hu hg hj
    exact visit_resampled_row p ν β hExp P v hvi hvl x k N h L hL η ha hu hg hj
  have h : (∫ η, ZJ η ∂P) ≤ ∫ η, L / a * ZD η + (U η).toReal * B ∂P :=
    integral_mono_ae hJT.integral_prod_left
      ((hDT.integral_prod_left.const_mul _).add (hUi.mul_const _)) hle
  rw [integral_congr_ae heJ,integral_congr_ae heD,hJ.integral_eq,hD.integral_eq,
    integral_prod _ hJT,integral_prod _ hDT]
  rw [integral_add ((show Integrable ZD P from hDT.integral_prod_left).const_mul (L / a))
    (hUi.mul_const B),integral_const_mul,integral_mul_const,hU1,one_mul] at h
  exact h

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
