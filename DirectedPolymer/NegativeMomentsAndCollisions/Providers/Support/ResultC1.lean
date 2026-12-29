module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.LawBound
import Mathlib.Tactic
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B2
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B3
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

theorem C1 : (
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
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (N : ℕ+),
    let w := fun η => gibbsFactor β (fun j => ω j η)
    let R := fun η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
          (Nat.zero_le _) N.property le_rfl
      else 0
    let U := fun η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        polymerPairExpectation p (w η) 0 N N (Nat.zero_le _) (Nat.zero_le _) x x hf hf
          (fun π π' => ENNReal.ofReal (Real.exp (b * (pathCollisionLocalTime N π π' : ℝ))))
      else 0
    (∀ᵐ η ∂P, pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ ∧ U η ≠ ∞) ∧
    Integrable (fun η => (U η).toReal) P ∧
    Integrable (fun η => Real.exp (b * (N : ℝ) * R η)) P ∧
    (∫ η, Real.exp (b * (N : ℝ) * R η) ∂P) ≤ (∫ η, (U η).toReal ∂P) ∧
    (∫ η, (U η).toReal ∂P) ≤ K
) := by
  intro d p ν hν β e q hq hneg hG hsmall
  obtain ⟨r,L,hr,hinv⟩ := uniform_real_inverse.{u} p ν β e q hq hneg hsmall
  let χ := normalizedDisorderWeightVariance ν β e
  let G := referenceWalkCollisionGreenFunction p
  obtain ⟨a,ha,hs⟩ := (exists_positive_collision_tilt_iff χ G).mpr ⟨hG,hsmall⟩
  let θ := r / (r+2)
  let B := ((1 - ((1 + χ)*ENNReal.ofReal (Real.exp a)-1)*G)⁻¹).toReal
  have hb : 0 < θ*a := mul_pos (div_pos hr (by linarith)) ha
  refine ⟨θ*a,max 1 (B^θ*L^(1-θ)), hb,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro Ω m P hP ω hi hl x N w R U
  obtain ⟨hv,hint,hex,hle,hbnd⟩ := polymer_collision_exponential_moment_le_of_inverse_moment
    p ν β e P ω hi hl x N a ha r L hr hs (hinv P ω hi hl x N).1 (hinv P ω hi hl x N).2
  have hfin := (normalizedPointToPlane_weighted_collision_exponential_moment_iSup
    p ν β e P ω hi hl x (θ*a) hb.le).1
  refine ⟨?_,hint,hex,hle,hbnd.trans (le_max_right _ _)⟩
  filter_upwards [hv,hfin] with z hz hu
  exact ⟨hz.2.2, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu N).2.2.2.2⟩

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
