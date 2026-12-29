module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

open DirectedPolymer.Internal.GibbsOverlap
variable {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
  (hp : 0 < partitionFunctionWithTerminalCondition p w m N hmN x v)
  (hf : partitionFunctionWithTerminalCondition p w m N hmN x v ≠ ∞)

noncomputable def terminalMass (a : PathIncrements d (N - m)) :=
  match v with
  | none => unnormalizedPolymerWeight p w m N hmN x a
  | some z => if pathPosition m N x a ⟨N, hmN, le_rfl⟩ = z then
      unnormalizedPolymerWeight p w m N hmN x a else 0

theorem sum_terminalMass :
    (∑' a, terminalMass p w m N hmN x v a) =
    partitionFunctionWithTerminalCondition p w m N hmN x v := by
  cases v with
  | none => exact (pointToPlanePartitionFunction_eq_tsum p w m N hmN x).symm
  | some z => rfl

theorem terminalMass_ratio (a : PathIncrements d (N - m)) :
    polymerMeasureWithTerminalCondition p w m N hmN x v hp hf a =
      terminalMass p w m N hmN x v a / partitionFunctionWithTerminalCondition p w m N hmN x v := by
  cases v with
  | none =>
    change polymerMeasure p w m N hmN x hf a = unnormalizedPolymerWeight p w m N hmN x a /
      pointToPlanePartitionFunction p w m N hmN x
    unfold polymerMeasure
    rw [PMF.normalize_apply, div_eq_mul_inv, pointToPlanePartitionFunction_eq_tsum]
  | some z => rw [div_eq_mul_inv]; rfl

theorem terminalMass_factor (a : PathIncrements d (N - m)) :
    terminalMass p w m N hmN x v a =
    partitionFunctionWithTerminalCondition p w m N hmN x v *
      polymerMeasureWithTerminalCondition p w m N hmN x v hp hf a := by
  rw [terminalMass_ratio, ENNReal.mul_div_cancel hp.ne' hf]

noncomputable def siteScale (k : ℕ+) (y : LatticeSite d) (r : ℝ) (hr : 0 < r) :=
  Function.update w (k, y)
    (⟨r * (w (k, y)).val, mul_pos hr (w (k, y)).property⟩ : {z : ℝ // 0 < z})

theorem siteScale_mass (k : ℕ+) (hmk : m < k.val) (hkN : k.val ≤ N)
    (y : LatticeSite d) (r : ℝ) (hr : 0 < r) (a : PathIncrements d (N - m)) :
    unnormalizedPolymerWeight p (siteScale w k y r hr) m N hmN x a =
      unnormalizedPolymerWeight p w m N hmN x a *
        (if pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y then ENNReal.ofReal r else 1) := by
  let j₀ : Fin (N - m) := ⟨k.val - m - 1, by omega⟩
  let z (j : Fin (N - m)) : ℕ+ × LatticeSite d :=
    (⟨m + j.val + 1, Nat.succ_pos _⟩, pathPosition m N x a ⟨m + j.val + 1, by omega, by omega⟩)
  let u := pathPosition m N x a ⟨k.val, hmk.le, hkN⟩
  have hz : z j₀ = (k,u) := by
    have ht : m + j₀.val + 1 = k.val := by dsimp [j₀]; omega
    exact Prod.ext (Subtype.ext ht) (congrArg (pathPosition m N x a) (Subtype.ext ht))
  let c := if u = y then r else 1
  have hw (j : Fin (N - m)) :
      (siteScale w k y r hr (z j)).val =
        (w (z j)).val * (if j = j₀ then c else 1) := by
    unfold siteScale
    by_cases hj : j = j₀
    · subst j
      rw [hz, ite_eq_left rfl]
      by_cases hu : u = y
      · rw [show c = r from ite_eq_left hu, hu, Function.update_self]
        exact mul_comm r _
      · rw [show c = 1 from ite_eq_right hu, mul_one, Function.update_of_ne]
        exact fun h => hu (congrArg Prod.snd h)
    · have hne : z j ≠ (k,y) := by
        intro h
        have hv : m + j.val + 1 = k.val := congrArg (fun b => b.1.val) h
        apply hj
        exact Fin.ext (by dsimp [j₀]; omega)
      rw [Function.update_of_ne hne, ite_eq_right hj, mul_one]
  have hprod : (∏ j, (siteScale w k y r hr (z j)).val) =
      (∏ j, (w (z j)).val) * c := by
    simp_rw [hw]
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' j₀ (fun _ => c)]
  have hc : ENNReal.ofReal c = if u = y then ENNReal.ofReal r else 1 := by
    by_cases h : u = y <;> simp [c,h]
  change referencePathProbability p a * ENNReal.ofReal (∏ j, (siteScale w k y r hr (z j)).val) = _
  rw [hprod, ENNReal.ofReal_mul (show 0 ≤ ∏ j, (w (z j)).val from
    (pathWeight w m N hmN x a).property.le), hc, ← mul_assoc]
  rfl

theorem siteScale_terminal (k : ℕ+) (hmk : m < k.val) (hkN : k.val ≤ N)
    (y : LatticeSite d) (r : ℝ) (hr : 0 < r) (a : PathIncrements d (N - m)) :
    terminalMass p (siteScale w k y r hr) m N hmN x v a =
      terminalMass p w m N hmN x v a *
        (if pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y then ENNReal.ofReal r else 1) := by
  cases v <;> simp only [terminalMass, siteScale_mass p w m N hmN x k hmk hkN y r hr a,
    ite_mul, zero_mul]

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
