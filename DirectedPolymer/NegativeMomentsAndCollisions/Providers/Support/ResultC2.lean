module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.ResultC1
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.AcrossTimes
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

theorem C2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1),
  ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (u : ℝ) (hu : 0 ≤ u),
    let w := fun η => gibbsFactor β (fun j => ω j η)
    let R := fun (N : ℕ+) η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
          (Nat.zero_le _) N.property le_rfl
      else 0
    P {η | ∃ N : ℕ+, C * Real.log ((N : ℝ) + 1) + u ≤ (N : ℝ) * R N η} ≤
      ENNReal.ofReal (Real.exp (-b * u))
) := by
  intro d p ν hν β e q hq hneg hG hsmall
  obtain ⟨b,K,hb,hK,hall⟩ := C1.{u} p ν β e q hq hneg hG hsmall
  let C := (2 + K / Real.log 2) / b
  have htwo := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨b,C,hb,div_pos (add_pos (by norm_num) (div_pos hK htwo)) hb,?_⟩
  intro Ω m P hP ω hi hl x v _ w R
  let T : ℕ → ℕ+ := fun n => ⟨n+1, Nat.succ_pos n⟩
  let E := fun n : ℕ => {z | C * Real.log (((T n):ℝ) + 1) + v ≤ (T n : ℝ) * R (T n) z}
  have hsub : {z | ∃ N : ℕ+, C * Real.log ((N:ℝ) + 1) + v ≤ (N:ℝ) * R N z} ⊆ ⋃ n, E n := by
    rintro z ⟨⟨_ | n, h⟩,hz⟩
    · exact False.elim (lt_irrefl _ h)
    · exact Set.mem_iUnion.mpr ⟨n,hz⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le E).trans
    ((ENNReal.tsum_le_tsum ?_).trans (sum_over_times (-b*v))))
  intro n
  obtain ⟨_,_,hex,h1,h2⟩ := hall P ω hi hl x (T n)
  have ht : (T n : ℝ) = (n:ℝ)+1 := by simp [T]
  rw [← ht]
  exact one_time P hb hK (by rw [ht]; simp) v (R (T n)) hex (h1.trans h2)

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
