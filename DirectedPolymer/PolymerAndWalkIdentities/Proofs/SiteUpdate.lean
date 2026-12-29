module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.SiteMass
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

theorem scaled_sum {α : Type} (μ : PMF α) (H : α → Prop) [DecidablePred H]
    (r : ℝ) (hr : 0 < r) :
    let q := ∑' a, if H a then (μ a).toReal else 0
    0 < 1 - q + r * q ∧
    (∑' a, μ a * (if H a then ENNReal.ofReal r else 1)) = ENNReal.ofReal (1 - q + r * q) := by
  intro q
  let s := ∑' a, if H a then μ a else 0
  let t := ∑' a, if H a then 0 else μ a
  have hst : s + t = 1 := by
    unfold s t
    rw [← ENNReal.tsum_add, ← μ.tsum_coe]
    exact tsum_congr fun a => by split <;> simp
  have hs : s ≠ ∞ := (lt_of_le_of_lt (le_trans (show s ≤ s+t by exact le_add_of_nonneg_right zero_le) hst.le) ENNReal.one_lt_top).ne
  have ht : t ≠ ∞ := (lt_of_le_of_lt (le_trans (show t ≤ s+t by exact le_add_of_nonneg_left zero_le) hst.le) ENNReal.one_lt_top).ne
  have hq : q = s.toReal := by
    unfold s
    rw [ENNReal.tsum_toReal_eq (fun a => by split; exact μ.apply_ne_top a; simp)]
    exact tsum_congr fun a => by split <;> simp
  have h := congrArg ENNReal.toReal hst
  rw [ENNReal.toReal_add hs ht, ENNReal.toReal_one, ← hq] at h
  have htn := ENNReal.toReal_nonneg (a := t)
  have hqn : 0 ≤ q := hq.symm ▸ ENNReal.toReal_nonneg
  constructor
  · by_cases hq0 : q = 0
    · simp [hq0]
    · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos hr (lt_of_le_of_ne hqn (Ne.symm hq0)))
  · rw [show 1 - q = t.toReal by linarith, ENNReal.ofReal_add htn (mul_nonneg hr.le hqn),
        ENNReal.ofReal_mul hr.le, hq, ENNReal.ofReal_toReal hs, ENNReal.ofReal_toReal ht]
    unfold s t
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact tsum_congr fun a => by split <;> simp [mul_comm]

theorem A1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p w m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d) (r : ℝ) (hr : 0 < r),
  let w' := Function.update w (k, y)
    (⟨r * (w (k, y)).val, mul_pos hr (w (k, y)).property⟩ : {z : ℝ // 0 < z})
  let μ := polymerMeasureWithTerminalCondition p w m N hmN x v hp hf
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  let q := ∑' a, if hit a then (μ a).toReal else 0
  let Z' := partitionFunctionWithTerminalCondition p w' m N hmN x v
  0 < Z' ∧ Z' ≠ ∞ ∧
    Z' = partitionFunctionWithTerminalCondition p w m N hmN x v *
      ENNReal.ofReal (1 - q + r * q)
) := by
  intro d p w m N hmN x v hp hf k hmk hkN y r hr w' μ hit q Z'
  obtain ⟨hpos,hsum⟩ := scaled_sum μ hit r hr
  have e : Z' = partitionFunctionWithTerminalCondition p w m N hmN x v *
      ENNReal.ofReal (1 - q + r * q) := by
    unfold Z' w'
    rw [← sum_terminalMass, ← hsum, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    erw [siteScale_terminal p w m N hmN x v k hmk hkN y r hr a,
      terminalMass_factor p w m N hmN x v hp hf a, mul_assoc]
  refine ⟨?_,?_,e⟩
  · rw [e]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' (ENNReal.ofReal_pos.mpr hpos).ne')
  · rw [e]
    exact ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top

theorem A2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p w m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d) (r : ℝ) (hr : 0 < r)
    (F : PathIncrements d (N - m) → ℝ) (hF : ∃ C : ℝ, ∀ a, |F a| ≤ C),
  let w' := Function.update w (k, y)
    (⟨r * (w (k, y)).val, mul_pos hr (w (k, y)).property⟩ : {z : ℝ // 0 < z})
  let μ := polymerMeasureWithTerminalCondition p w m N hmN x v hp hf
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  let q := ∑' a, if hit a then (μ a).toReal else 0
  ∃ (hp' : 0 < partitionFunctionWithTerminalCondition p w' m N hmN x v)
    (hf' : partitionFunctionWithTerminalCondition p w' m N hmN x v ≠ ∞),
    let μ' := polymerMeasureWithTerminalCondition p w' m N hmN x v hp' hf'
    (∑' a, (μ' a).toReal * F a) =
      ((∑' a, (μ a).toReal * F a) +
        (r - 1) * ∑' a, if hit a then (μ a).toReal * F a else 0) /
          (1 - q + r * q)
) := by
  intro d p w m N hmN x v hp hf k hmk hkN y r hr F hF w' μ hit q
  obtain ⟨hp',hf',he⟩ := A1 p w m N hmN x v hp hf k hmk hkN y r hr
  refine ⟨hp',hf',?_⟩
  intro μ'
  let c := 1 - q + r * q
  have hc : 0 < c := (scaled_sum μ hit r hr).1
  obtain ⟨C,hC⟩ := hF
  have s : Summable (fun a => (μ a).toReal * F a) := by
    apply ((pmf_real_summable μ).mul_right C).of_norm_bounded
    intro a
    rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC a) ENNReal.toReal_nonneg
  have st : Summable (fun a => if hit a then (μ a).toReal * F a else 0) :=
    (s.indicator {a | hit a}).congr fun a => by simp [Set.indicator]
  rw [← tsum_mul_left, ← s.tsum_add (st.mul_left (r - 1)), ← tsum_div_const]
  apply tsum_congr
  intro a
  have e : μ' a = (partitionFunctionWithTerminalCondition p w m N hmN x v * μ a *
      (if hit a then ENNReal.ofReal r else 1)) /
        (partitionFunctionWithTerminalCondition p w m N hmN x v * ENNReal.ofReal c) := by
    unfold μ'
    rw [terminalMass_ratio]
    erw [siteScale_terminal p w m N hmN x v k hmk hkN y r hr a,
      terminalMass_factor p w m N hmN x v hp hf a, he]
  have hz := ENNReal.toReal_pos hp.ne' hf
  rw [e, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le]
  change _ = _ / c
  by_cases h : hit a <;> simp only [h, ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_ofReal hr.le]
    <;> field_simp <;> ring

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
