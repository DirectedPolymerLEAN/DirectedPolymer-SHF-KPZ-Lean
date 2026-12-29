module
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.PairProcess
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.InverseTail
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.MaxTail
import Mathlib.Tactic
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
public section

open MixedSecondMomentsAndOverlap.Proofs
theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1),
  ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (u : ℝ) (hu : 0 ≤ u),
    let w := fun η => gibbsFactor β (fun j => ω j η)
    let R := fun (N : ℕ+) η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
          (Nat.zero_le _) N.property le_rfl
      else 0
    P {η | ENNReal.ofReal u ≤ (⨆ N : ℕ+, ENNReal.ofReal ((N : ℝ) * R N η))} ≤
      ENNReal.ofReal (K * Real.exp (-b * u))
) := by
  intro d p ν hν β e q hq hneg hG hsmall
  obtain ⟨r,D,hr,hD,hlo⟩ := inverse_tail.{u} p ν β e q hq hneg hsmall
  obtain ⟨a,ha,hs⟩ := (exists_positive_collision_tilt_iff
    (normalizedDisorderWeightVariance ν β e) (referenceWalkCollisionGreenFunction p)).mpr
    ⟨hG,hsmall⟩
  let B := (1 - ((1+normalizedDisorderWeightVariance ν β e) * ENNReal.ofReal (Real.exp a)-1)
      * referenceWalkCollisionGreenFunction p)⁻¹
  have hb : B < ∞ := ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hs)
  refine ⟨a*r/(r+2)/2,max 1 (D+B.toReal),by positivity,one_pos.trans_le (le_max_left _ _),?_⟩
  intro Ω m P hP ω hi hl x u hu w R
  obtain ⟨v,hm,hvi,hvl,he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let f := fun k : ℕ => ENNReal.ofReal (Real.exp (a * k))
  have hf : Monotone f := fun _ _ h => ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) ha.le))
  obtain ⟨hsub,hn,heB,_⟩ := pair_submartingale p ν β e P v hm hvi hvl x f hf hb
    (pair_exp_bound p ν β e P v hvi hvl x a ha)
  have hfin := (normalizedPointToPlane_weighted_collision_exponential_moment_iSup
    p ν β e P v hvi hvl x a ha.le).1
  let W := fun n : ℕ => fun z => normalizedPointToPlanePartitionFunction p ν β e
    (fun j => v j z) 0 n (Nat.zero_le _) x
  refine uniform_count_tail (W := W) (X := fun N z => (N : ℝ) * R N z)
    ha hr hD ENNReal.toReal_nonneg hsub hn heB (hlo P v hvi hvl x) ?_ u hu
  filter_upwards [he,hfin] with z he' hz
  intro N
  have hfN := (hz N).2.2.1
  refine ⟨(hz N).2.1.ne,?_⟩
  rw [pair_normalize p ν β e (fun j => v j z) x f N hfN, ENNReal.toReal_mul, ENNReal.toReal_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [R,w,he',dite_eq_left hfN,← mul_assoc]
  exact (overlapFromPaths p _ x N hfN a ha.le).1

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
