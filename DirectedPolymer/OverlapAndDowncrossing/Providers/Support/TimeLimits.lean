module
public import DirectedPolymer.NegativeMoments.Providers.Support.LogConvergence
public import DirectedPolymer.NegativeMoments.Providers.Support.LogTail
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
public section

private def timeIndex (i : ℕ) : ℕ+ := ⟨i+1, i.succ_pos⟩

private theorem timeIndex_tends : Tendsto timeIndex atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (j:ℕ)] with i hi
  exact show (j:ℕ) ≤ i+1 from Nat.le_succ_of_le hi

private theorem index_back (i : ℕ+) : timeIndex ((i : ℕ) - 1) = i :=
  Subtype.ext (Nat.sub_add_cancel i.property)

theorem count_bounded {X : ℕ+ → ℝ} {c : ℝ} (h : Tendsto X atTop (𝓝 c)) :
    (⨆ N, ENNReal.ofReal (X N)) < ∞ := by
  obtain ⟨b,hb⟩ := (h.comp timeIndex_tends).bddAbove_range
  refine lt_of_le_of_lt (b := ENNReal.ofReal b) (iSup_le fun i =>
    ENNReal.ofReal_le_ofReal (hb ⟨(i:ℕ)-1,?_⟩)) ENNReal.ofReal_lt_top
  exact congrArg X (index_back i)

theorem count_moments {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ+ → Ω → ℝ} {l : Ω → ℝ} {r b K : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hm : ∀ i, AEMeasurable (X i) P) (hn : ∀ i z, 0 ≤ X i z)
    (hl : AEMeasurable l P) (hc : ∀ᵐ z ∂P, Tendsto (fun i => X i z) atTop (𝓝 (l z)))
    (ht : ∀ v : ℝ, 0 ≤ v →
      P {z | ENNReal.ofReal v ≤ ⨆ i, ENNReal.ofReal (X i z)} ≤
      ENNReal.ofReal (K * Real.exp (-b * v))) :
    (∀ i, MemLp (X i) (ENNReal.ofReal r) P) ∧ MemLp l (ENNReal.ofReal r) P ∧
    Tendsto (fun i => eLpNorm (X i - l) (ENNReal.ofReal r) P) atTop (𝓝 0) := by
  let S := fun z => ⨆ i, ENNReal.ofReal (X i z)
  have hS : AEMeasurable S P := AEMeasurable.iSup fun i => (hm i).ennreal_ofReal
  have hfin : (∫⁻ z, S z ^ r ∂P) < ∞ := by
    refine NegativeMoments.Proofs.tail_integral hS hr hb K ?_
    intro v hv
    refine (measure_mono fun z (h : ENNReal.ofReal v < S z) => h.le).trans
      ((ht v hv.le).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_comm K]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  let g := fun i => X (timeIndex i)
  have hdom : (∫⁻ z, (⨆ n, ENNReal.ofReal |g n z|) ^ r ∂P) < ∞ := by
    refine (lintegral_mono fun z => ENNReal.rpow_le_rpow (iSup_le fun n => ?_) hr.le).trans_lt hfin
    rw [abs_of_nonneg (hn (timeIndex n) z)]
    exact le_iSup (fun i => ENNReal.ofReal (X i z)) (timeIndex n)
  obtain ⟨ha,ha',ht'⟩ := NegativeMoments.Proofs.log_envelope (g := g) hr
    (fun n => hm _) hl (hc.mono fun z hz => hz.comp timeIndex_tends) hdom
  have back : Tendsto (fun i : ℕ+ => (i:ℕ)-1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (timeIndex n)] with i hi
    exact Nat.le_sub_one_of_lt (show n+1 ≤ (i:ℕ) from hi)
  refine ⟨fun i => ?_,ha', (ht'.comp back).congr' (Eventually.of_forall fun i => ?_)⟩
  · simpa only [g,index_back] using ha ((i:ℕ)-1)
  · simp only [Function.comp_apply,g,index_back]

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
