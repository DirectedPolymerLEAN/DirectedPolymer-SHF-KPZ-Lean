module
public import DirectedPolymer.FiniteVolume.OverlapProofs.VisitPartitionRatio
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

/-- Factor the restored arrival out of the weight of each individual path. -/
private theorem restore_path {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) (k : ℕ+) (hmk : m < (k : ℕ)) (hkn : (k : ℕ) ≤ n)
    (s : PathIncrements d (n - m)) :
    unnormalizedPolymerWeight p w m n hmn x s =
      unnormalizedPolymerWeight p (weightWithoutTimeLayer w k) m n hmn x s *
        ENNReal.ofReal (w (k,pathPosition m n x s ⟨k.val,hmk.le,hkn⟩)).val := by
  let j₀ : Fin (n - m) := ⟨k.val - m - 1, by omega⟩
  let z (j : Fin (n - m)) : ℕ+ × LatticeSite d :=
    (⟨m + j.val + 1, Nat.succ_pos _⟩, pathPosition m n x s ⟨m + j.val + 1, by omega, by omega⟩)
  let y := pathPosition m n x s ⟨k.val,hmk.le,hkn⟩
  have hz : z j₀ = (k,y) := by
    have ht : m + j₀.val + 1 = k.val := by dsimp [j₀]; omega
    exact Prod.ext (Subtype.ext ht) (congrArg (pathPosition m n x s) (Subtype.ext ht))
  let u := weightWithoutTimeLayer w k
  have hw (j : Fin (n-m)) : (w (z j)).val =
      (u (z j)).val * (if j = j₀ then (w (k,y)).val else 1) := by
    by_cases hj : j = j₀
    · subst j
      simp [hz, u, weightWithoutTimeLayer]
    · have hn : (z j).1 ≠ k := by
        intro he
        have he' := congrArg (fun l : ℕ+ => l.val) he
        change m + j.val + 1 = k.val at he'
        exact hj (Fin.ext (by dsimp [j₀]; omega))
      simp [u, weightWithoutTimeLayer, hn, hj]
  change referencePathProbability p s * ENNReal.ofReal (∏ j, (w (z j)).val) = _
  simp_rw [hw]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' j₀ (fun _ => (w (k,y)).val),
    ENNReal.ofReal_mul (show 0 ≤ ∏ j, (u (z j)).val from (pathWeight u m n hmn x s).property.le),
    ← mul_assoc]
  rfl

theorem visit_as_weight_sum {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) (hf : pointToPlanePartitionFunction p w m n hmn x ≠ ∞)
    (t : Set.Icc m n) (y : LatticeSite d) :
    polymerVisitProbability p w m n hmn x hf t y =
      (∑' s : PathIncrements d (n-m), if pathPosition m n x s t = y then
        unnormalizedPolymerWeight p w m n hmn x s else 0).toReal /
        (pointToPlanePartitionFunction p w m n hmn x).toReal := by
  obtain ⟨k,hmk,hkn⟩ := t
  rw [polymerVisitProbability_eq_partition_function_ratio p w m n hmn x hf k hmk hkn y,
    GibbsOverlap.visit_weight_sum p w m k n hmk hkn x y, ENNReal.toReal_div]

theorem partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
  (m n : ℕ) (x : LatticeSite d) (k : ℕ+) (hmk : m < (k : ℕ)) (hkn : (k : ℕ) ≤ n)
  (hBefore : pointToPlanePartitionFunction p (weightWithoutTimeLayer w k)
    m n (hmk.le.trans hkn) x ≠ ∞)
  (hAfter : pointToPlanePartitionFunction p w m n (hmk.le.trans hkn) x ≠ ∞),
  let hmn := hmk.le.trans hkn
  let t : Set.Icc m n := ⟨(k : ℕ), hmk.le, hkn⟩
  let w' := weightWithoutTimeLayer w k
  let π := polymerVisitProbability p w' m n hmn x hBefore t
  let a := fun y => π y * (w (k, y)).val
  let Z := ∑' y, a y
  HasSum a ((pointToPlanePartitionFunction p w m n hmn x).toReal /
    (pointToPlanePartitionFunction p w' m n hmn x).toReal) ∧
  0 < Z ∧ ∀ y, polymerVisitProbability p w m n hmn x hAfter t y = a y / Z
) :=
by
  intro d p w m n x k hmk hkn hBefore hAfter hmn t u π a Z
  let U := (pointToPlanePartitionFunction p u m n hmn x).toReal
  let W := (pointToPlanePartitionFunction p w m n hmn x).toReal
  have hu : 0 < U := ENNReal.toReal_pos (pointToPlanePartitionFunction_pos _ _ _ _ _ _).ne' hBefore
  have hw : 0 < W := ENNReal.toReal_pos (pointToPlanePartitionFunction_pos _ _ _ _ _ _).ne' hAfter
  let q := polymerVisitProbability p w m n hmn x hAfter t
  have hq (y) : q y * (W / U) = a y := by
    have hs : (∑' s : PathIncrements d (n-m), if pathPosition m n x s t = y then
          unnormalizedPolymerWeight p w m n hmn x s else 0) =
        (∑' s : PathIncrements d (n-m), if pathPosition m n x s t = y then
          unnormalizedPolymerWeight p u m n hmn x s else 0) * ENNReal.ofReal (w (k,y)).val := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro s
      by_cases he : pathPosition m n x s t = y
      · rw [ite_eq_left he, ite_eq_left he, restore_path p w m n hmn x k hmk hkn s]
        exact congrArg (fun i => unnormalizedPolymerWeight p u m n hmn x s *
          ENNReal.ofReal (w (k,i)).val) he
      · rw [ite_eq_right he, ite_eq_right he, zero_mul]
    dsimp only [q, a, π]
    rw [visit_as_weight_sum, visit_as_weight_sum, hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (w (k,y)).property.le]
    change _ / W * (W / U) = _ / U * _
    field_simp
  obtain ⟨hs, he, _⟩ := polymerVisitProbability_normalization_and_bounds p w m n hmn x hAfter t
  have sum : HasSum a (W / U) := by
    have h := (show HasSum q 1 from hs.hasSum_iff.mpr he).mul_right (W/U)
    rw [one_mul] at h
    exact (funext hq : (fun y => q y * (W/U)) = a) ▸ h
  have hz : Z = W / U := sum.tsum_eq
  exact ⟨sum, hz.symm ▸ div_pos hw hu, fun y => (eq_div_iff (hz.symm ▸ div_pos hw hu).ne').2
    (by rw [hz]; exact hq y)⟩

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
