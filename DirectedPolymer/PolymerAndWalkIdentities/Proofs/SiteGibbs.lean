module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.SiteUpdate
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

variable {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
  (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
  (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
  (k : ℕ+) (hmk : m < k.val) (hkN : k.val ≤ N) (y : LatticeSite d)

theorem scale_gibbs (r : ℝ) :
    siteScale (gibbsFactor β ω) k y (Real.exp (β * (r - ω (k,y)))) (Real.exp_pos _) =
    gibbsFactor β (Function.update ω (k,y) r) := by
  funext i
  apply Subtype.ext
  by_cases h : i = (k,y)
  · subst i
    simp only [siteScale, Function.update_self, gibbsFactor, ← Real.exp_add]
    congr 1
    ring
  · simp [siteScale, Function.update_of_ne h, gibbsFactor]

theorem gibbs_partition (r : ℝ) :
    let μ := polymerMeasureWithTerminalCondition p (gibbsFactor β ω) m N hmN x v hp hf
    let q := ∑' a, if pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y then (μ a).toReal else 0
    let Z := partitionFunctionWithTerminalCondition p (gibbsFactor β (Function.update ω (k,y) r)) m N hmN x v
    0 < Z ∧ Z ≠ ∞ ∧ Z = partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v *
      ENNReal.ofReal (1 - q + Real.exp (β * (r - ω (k,y))) * q) := by
  intro μ q Z
  unfold Z
  rw [← scale_gibbs β ω k y r]
  exact A1 p (gibbsFactor β ω) m N hmN x v hp hf k hmk hkN y _ (Real.exp_pos _)

theorem gibbs_expectation (r : ℝ)
    (hp' : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β (Function.update ω (k,y) r)) m N hmN x v)
    (hf' : partitionFunctionWithTerminalCondition p (gibbsFactor β (Function.update ω (k,y) r)) m N hmN x v ≠ ∞)
    (F : PathIncrements d (N - m) → ℝ) (hF : ∃ C : ℝ, ∀ a, |F a| ≤ C) :
    let μ := polymerMeasureWithTerminalCondition p (gibbsFactor β ω) m N hmN x v hp hf
    let hit := fun a : PathIncrements d (N - m) => pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
    let q := ∑' a, if hit a then (μ a).toReal else 0
    let t := Real.exp (β * (r - ω (k,y)))
    let μ' := polymerMeasureWithTerminalCondition p (gibbsFactor β (Function.update ω (k,y) r)) m N hmN x v hp' hf'
    (∑' a, (μ' a).toReal * F a) =
      ((∑' a, (μ a).toReal * F a) + (t - 1) * ∑' a, if hit a then (μ a).toReal * F a else 0) /
      (1 - q + t * q) := by
  revert hp' hf'
  rw [← scale_gibbs β ω k y r]
  intro hp' hf'
  obtain ⟨_,_,e⟩ := A2 p (gibbsFactor β ω) m N hmN x v hp hf k hmk hkN y
    (Real.exp (β * (r - ω (k,y)))) (Real.exp_pos _) F hF
  exact e

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d),
  let w := fun r : ℝ => gibbsFactor β (Function.update ω (k, y) r)
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  ∃ (hp' : ∀ r : ℝ, 0 < partitionFunctionWithTerminalCondition p (w r) m N hmN x v)
    (hf' : ∀ r : ℝ, partitionFunctionWithTerminalCondition p (w r) m N hmN x v ≠ ∞),
    let μ := fun r : ℝ =>
      polymerMeasureWithTerminalCondition p (w r) m N hmN x v (hp' r) (hf' r)
    let Q := fun r : ℝ => ∑' a, if hit a then (μ r a).toReal else 0
    ∀ r : ℝ, Q r = Q 0 * Real.exp (β * r) / (1 - Q 0 + Q 0 * Real.exp (β * r))
) := by
  intro d p β ω m N hmN x v hp hf k hmk hkN y w
  have h := gibbs_partition p β ω m N hmN x v hp hf k hmk hkN y
  refine ⟨fun r => (h r).1, fun r => (h r).2.1, ?_⟩
  intro μ Q r
  let hit := fun a : PathIncrements d (N-m) => pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  let F := fun a => if hit a then (1 : ℝ) else 0
  have bf : ∃ C, ∀ a, |F a| ≤ C := ⟨1, fun a => by unfold F; split <;> simp⟩
  have e := gibbs_expectation p β (Function.update ω (k,y) 0) m N hmN x v
      (h 0).1 (h 0).2.1 k hmk hkN y r
  simp only [Function.update_idem, Function.update_self, sub_zero] at e
  have ee := e (h r).1 (h r).2.1 F bf
  have ev (s : ℝ) : (∑' a, (μ s a).toReal * F a) = Q s := by
    exact tsum_congr fun a => by simp [F, hit, mul_ite]
  have ei (s : ℝ) : (∑' a, if hit a then (μ s a).toReal * F a else 0) = Q s := by
    exact tsum_congr fun a => by simp [F, hit, mul_ite]; tauto
  change (∑' a, (μ r a).toReal * F a) =
    ((∑' a, (μ 0 a).toReal * F a) + (Real.exp (β * r) - 1) *
    ∑' a, if hit a then (μ 0 a).toReal * F a else 0) /
      (1 - Q 0 + Real.exp (β * r) * Q 0) at ee
  rw [ev, ev, ei] at ee
  rw [ee]
  congr 1 <;> ring

theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d),
  let μ := polymerMeasureWithTerminalCondition p (gibbsFactor β ω) m N hmN x v hp hf
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  let q := ∑' a, if hit a then (μ a).toReal else 0
  let w := fun r : ℝ => gibbsFactor β (Function.update ω (k, y) r)
  HasDerivAt (fun r => Real.log
    (partitionFunctionWithTerminalCondition p (w r) m N hmN x v).toReal)
    (β * q) (ω (k, y))
) := by
  intro d p β ω m N hmN x v hp hf k hmk hkN y μ hit q w
  let Z := partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v
  let u := ω (k,y)
  have hz : 0 < Z.toReal := ENNReal.toReal_pos hp.ne' hf
  have e : (fun r : ℝ => Real.log (partitionFunctionWithTerminalCondition p (w r) m N hmN x v).toReal) =
      fun r => Real.log (Z.toReal * (1 - q + Real.exp (β * (r - u)) * q)) := by
    funext r
    have he := (gibbs_partition p β ω m N hmN x v hp hf k hmk hkN y r).2.2
    have he' := (scaled_sum μ hit (Real.exp (β * (r-u))) (Real.exp_pos _)).1
    unfold w
    rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal he'.le]
  rw [e]
  have hd := (((((hasDerivAt_id' u).sub_const u).const_mul β).exp).mul_const q).const_add (1-q)
  have hn : Z.toReal * (1 - q + Real.exp (β * (u-u)) * q) ≠ 0 := by
    simpa using hz.ne'
  convert ((hd.const_mul Z.toReal).log hn) using 1
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, mul_one, sub_add_cancel]
  field_simp

theorem shifted_deriv (β r q a b : ℝ) :
    HasDerivAt (fun s => (a + (Real.exp (β * (s-r)) - 1) * b) /
      (1 - q + Real.exp (β * (s-r)) * q)) (β * (b - a*q)) r := by
  have hd := (((hasDerivAt_id' r).sub_const r).const_mul β).exp
  have hn : 1 - q + Real.exp (β * (r-r)) * q ≠ 0 := by simp
  convert ((((hd.sub_const 1).mul_const b).const_add a).div
      ((hd.mul_const q).const_add (1-q)) hn) using 1
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, mul_one, sub_add_cancel, zero_mul, add_zero]
  ring

theorem A5 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d)
    (F : PathIncrements d (N - m) → ℝ) (hF : ∃ C : ℝ, ∀ a, |F a| ≤ C),
  let w := fun r : ℝ => gibbsFactor β (Function.update ω (k, y) r)
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  ∃ (hp' : ∀ r : ℝ, 0 < partitionFunctionWithTerminalCondition p (w r) m N hmN x v)
    (hf' : ∀ r : ℝ, partitionFunctionWithTerminalCondition p (w r) m N hmN x v ≠ ∞),
    let μ := fun r : ℝ =>
      polymerMeasureWithTerminalCondition p (w r) m N hmN x v (hp' r) (hf' r)
    let E := fun r : ℝ => ∑' a, (μ r a).toReal * F a
    ∀ r : ℝ, HasDerivAt E
      (β * ((∑' a, if hit a then (μ r a).toReal * F a else 0) -
        E r * ∑' a, if hit a then (μ r a).toReal else 0)) r
) := by
  intro d p β ω m N hmN x v hp hf k hmk hkN y F hF w hit
  have h := gibbs_partition p β ω m N hmN x v hp hf k hmk hkN y
  refine ⟨fun r => (h r).1, fun r => (h r).2.1, ?_⟩
  intro μ E r
  let q := ∑' a, if hit a then (μ r a).toReal else 0
  let a := E r
  let b := ∑' j, if hit j then (μ r j).toReal * F j else 0
  have he : E = fun s => (a + (Real.exp (β * (s-r)) - 1) * b) /
      (1 - q + Real.exp (β * (s-r)) * q) := by
    funext s
    have e := gibbs_expectation p β (Function.update ω (k,y) r) m N hmN x v
      (h r).1 (h r).2.1 k hmk hkN y s
    simp only [Function.update_idem, Function.update_self] at e
    exact e (h s).1 (h s).2.1 F hF
  change HasDerivAt E (β * (b - a*q)) r
  rw [he]
  exact shifted_deriv β r q a b

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
