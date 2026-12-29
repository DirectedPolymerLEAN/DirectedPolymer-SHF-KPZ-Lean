module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.Extend
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.NegativeMoments.A3
public import DirectedPolymer.Frozen.NegativeMoments.B1
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.StoppedMoments.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

lemma reciprocal_hit {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → ℝ≥0∞) (hp : ∀ n z, 0 < W n z)
    (hm : ∀ n, AEMeasurable (W n) P) (a : ℝ) (ha : 1 < a) :
    let H := valueAtFirstCrossing (fun n z => (W n z)⁻¹) (ENNReal.ofReal a)
    AEMeasurable H P ∧ (∀ z, H z ≠ ∞) ∧ (∀ z, H z = 0 ∨ 1 ≤ H z) := by
  intro H
  let V := fun n z => (W n z)⁻¹
  have hf (z) : H z ≠ ∞ ∧ (H z = 0 ∨ 1 ≤ H z) := by
    have h := firstCrossingTime_and_valueAtFirstCrossing V (ENNReal.ofReal a) z
    change valueAtFirstCrossing V (ENNReal.ofReal a) z ≠ ∞ ∧ _
    by_cases ht : firstCrossingTime V (ENNReal.ofReal a) z = ⊤
    · exact ⟨(h.2.2.1 ht).trans_ne ENNReal.zero_ne_top,Or.inl (h.2.2.1 ht)⟩
    obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp ht
    exact ⟨(h.2.2.2 n hn.symm).trans_ne (ENNReal.inv_ne_top.mpr (hp n z).ne'),
      Or.inr (((ENNReal.one_lt_ofReal.mpr ha).le.trans
        (((h.1 n).mp hn.symm).2.1)).trans_eq (h.2.2.2 n hn.symm).symm)⟩
  exact ⟨StoppedMoments.Proofs.crossing_aemeasurable P V (fun i => (hm i).inv) _,
    fun z => (hf z).1,fun z => (hf z).2⟩

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
