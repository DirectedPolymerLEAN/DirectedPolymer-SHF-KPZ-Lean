module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import DirectedPolymer.FiniteVolume.OverlapProofs.VisitPartitionRatio
import Mathlib.Tactic

/-! The one-site identity in Path Overlap, equation one-site-visit-probability.
We compare with the original environment before differentiating. Countable path
sums are split into visits and non-visits in the extended nonnegative reals. -/

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
public section


private theorem site_weight_update {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ)
    (ω : ℕ+ × LatticeSite d → ℝ) (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d)
    (r : ℝ) (a : PathIncrements d (N - m)) :
    unnormalizedPolymerWeight p (gibbsFactor β (Function.update ω (k,y) r)) m N hmN x a =
      unnormalizedPolymerWeight p (gibbsFactor β ω) m N hmN x a *
        (if pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y then
          ENNReal.ofReal (Real.exp (β * (r - ω (k,y)))) else 1) := by
  let j₀ : Fin (N - m) := ⟨k.val - m - 1, by omega⟩
  let z (j : Fin (N - m)) : ℕ+ × LatticeSite d :=
    (⟨m + j.val + 1, Nat.succ_pos _⟩, pathPosition m N x a ⟨m + j.val + 1, by omega, by omega⟩)
  let u := pathPosition m N x a ⟨k.val, hmk.le, hkN⟩
  have hz : z j₀ = (k,u) := by
    have ht : m + j₀.val + 1 = k.val := by dsimp [j₀]; omega
    exact Prod.ext (Subtype.ext ht) (congrArg (pathPosition m N x a) (Subtype.ext ht))
  let c := if u = y then Real.exp (β * (r - ω (k,y))) else 1
  have hw (j : Fin (N - m)) :
      Real.exp (β * Function.update ω (k,y) r (z j)) =
        Real.exp (β * ω (z j)) * (if j = j₀ then c else 1) := by
    by_cases hj : j = j₀
    · subst j
      rw [hz, ite_eq_left rfl]
      by_cases hu : u = y
      · rw [show c = Real.exp (β * (r - ω (k,y))) from ite_eq_left hu, hu,
          Function.update_self, ← Real.exp_add]
        congr 1
        ring
      · rw [show c = 1 from ite_eq_right hu, mul_one, Function.update_of_ne]
        exact fun h => hu (congrArg Prod.snd h)
    · have hne : z j ≠ (k,y) := by
        intro h
        have hv : m + j.val + 1 = k.val := congrArg (fun b => b.1.val) h
        apply hj
        exact Fin.ext (by dsimp [j₀]; omega)
      rw [Function.update_of_ne hne, ite_eq_right hj, mul_one]
  have hprod : (∏ j, Real.exp (β * Function.update ω (k,y) r (z j))) =
      (∏ j, Real.exp (β * ω (z j))) * c := by
    simp_rw [hw]
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' j₀ (fun _ => c)]
  have hc : ENNReal.ofReal c = if u = y then ENNReal.ofReal (Real.exp (β * (r - ω (k,y)))) else 1 := by
    by_cases h : u = y <;> simp [c,h]
  let w := pathWeight (gibbsFactor β ω) m N hmN x a
  change referencePathProbability p a *
    ENNReal.ofReal (∏ j, Real.exp (β * Function.update ω (k,y) r (z j))) = _
  rw [hprod, ENNReal.ofReal_mul (show 0 ≤ ∏ j, Real.exp (β * ω (z j)) from w.property.le),
    hc, ← mul_assoc]
  rfl

private theorem site_quotient_derivative (a b β r₀ : ℝ)
    (hne : ∀ r, a * Real.exp (β * (r - r₀)) + b ≠ 0) :
    let q := fun r => a * Real.exp (β * (r - r₀)) / (a * Real.exp (β * (r - r₀)) + b)
    ∀ r, HasDerivAt q (β * q r * (1 - q r)) r := by
  intro q r
  have h := ((((hasDerivAt_id' r).sub_const r₀).const_mul β).exp).const_mul a
  have hq := h.div (h.add_const b) (hne r)
  convert hq using 1
  dsimp [q]
  have hd := hne r
  field_simp

theorem hasDerivAt_polymerVisitProbability_update : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (hFinite : pointToPlanePartitionFunction p (gibbsFactor β ω) m N hmN x ≠ ∞)
  (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d),
  let w := fun r : ℝ => gibbsFactor β (Function.update ω (k, y) r)
  ∃ hFin : ∀ r : ℝ, pointToPlanePartitionFunction p (w r) m N hmN x ≠ ∞,
    let Q : ℝ → ℝ := fun r => polymerVisitProbability p (w r) m N hmN x
      (hFin r) ⟨(k : ℕ), hmk.le, hkN⟩ y
    ∀ r : ℝ, HasDerivAt Q (β * Q r * (1 - Q r)) r
) := by
  intro d p β ω m N hmN x hFinite k hmk hkN y w
  let weight := unnormalizedPolymerWeight p (gibbsFactor β ω) m N hmN x
  let visit := fun s : PathIncrements d (N - m) => pathPosition m N x s ⟨k.val, hmk.le, hkN⟩ = y
  let a := ∑' s, if visit s then weight s else 0
  let b := ∑' s, if visit s then 0 else weight s
  have hsum : a + b = pointToPlanePartitionFunction p (gibbsFactor β ω) m N hmN x := by
    dsimp only [a,b]
    rw [← ENNReal.tsum_add, pointToPlanePartitionFunction_eq_tsum]
    apply tsum_congr
    intro s
    by_cases h : visit s <;> simp [h,weight]
  have hf : a ≠ ∞ ∧ b ≠ ∞ := ENNReal.add_ne_top.mp (hsum ▸ hFinite)
  let c := fun r => ENNReal.ofReal (Real.exp (β * (r - ω (k,y))))
  have hpart (r : ℝ) : pointToPlanePartitionFunction p (w r) m N hmN x = a * c r + b := by
    dsimp only [a,b]
    rw [pointToPlanePartitionFunction_eq_tsum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
    apply tsum_congr
    intro s
    rw [site_weight_update p β ω m N hmN x k hmk hkN y r s]
    change weight s * (if visit s then c r else 1) = _
    by_cases h : visit s <;> simp [h]
  have hac (r : ℝ) : a * c r ≠ ∞ := ENNReal.mul_ne_top hf.1 ENNReal.ofReal_ne_top
  have hFin (r : ℝ) : pointToPlanePartitionFunction p (w r) m N hmN x ≠ ∞ := by
    rw [hpart]
    exact ENNReal.add_ne_top.mpr ⟨hac r, hf.2⟩
  have hvisit (r : ℝ) : (∑' s, if visit s then unnormalizedPolymerWeight p (w r) m N hmN x s else 0) =
      a * c r := by
    dsimp only [a]
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro s
    rw [site_weight_update p β ω m N hmN x k hmk hkN y r s]
    by_cases h : visit s <;> simp [h,weight,c,show pathPosition m N x s ⟨k.val, hmk.le, hkN⟩ = y ↔ visit s from Iff.rfl]
  have hre (r : ℝ) : (a * c r).toReal = a.toReal * Real.exp (β * (r - ω (k,y))) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hden (r : ℝ) : (pointToPlanePartitionFunction p (w r) m N hmN x).toReal =
      a.toReal * Real.exp (β * (r - ω (k,y))) + b.toReal := by
    rw [hpart, ENNReal.toReal_add (hac r) hf.2, hre]
  refine ⟨hFin, ?_⟩
  let q := fun r => a.toReal * Real.exp (β * (r - ω (k,y))) /
    (a.toReal * Real.exp (β * (r - ω (k,y))) + b.toReal)
  intro Q
  have he : Q = q := by
    funext r
    dsimp only [Q]
    rw [polymerVisitProbability_eq_partition_function_ratio p (w r) m N hmN x (hFin r) k.val hmk.le hkN y,
        ← GibbsOverlap.visit_weight_sum p (w r) m k.val N hmk.le hkN x y,
        hvisit r, ENNReal.toReal_div, hre, hden]
  rw [he]
  apply site_quotient_derivative
  intro r
  rw [← hden]
  exact (ENNReal.toReal_pos (pointToPlanePartitionFunction_pos p (w r) m N hmN x).ne' (hFin r)).ne'

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
