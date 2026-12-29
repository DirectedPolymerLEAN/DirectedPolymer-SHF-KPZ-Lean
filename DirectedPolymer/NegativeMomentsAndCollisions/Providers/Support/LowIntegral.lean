module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.SmallSite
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

lemma low_integral {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} {a : ι → ℝ}
    {q K : ℝ} {g : ℝ → ℝ} (hq : 0 < q) (hK : 0 < K)
    (hlo : ∀ y : ℝ, y ≤ 1 / 4 → g y = y ^ (-q) - K)
    (hhi : ∀ y : ℝ, 1 / 4 < y → g y = 0)
    (hg : Measurable g) (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (ha : ∀ i, 0 ≤ a i) (hs : HasSum a 1)
    {S : Ω → ℝ} (hS : Measurable S) (hss : ∀ᵐ z ∂P, HasSum (fun i => a i * Y i z) (S z))
    (hI : Integrable (fun z => (Real.sqrt (S z) - 1)^2) P)
    (i : ι) (hp : ∀ᵐ z ∂P, 0 < Y i z)
    (hneg : Integrable (fun z => Y i z ^ (-q)) P)
    (hgi : Integrable (fun z => g (Y i z)) P) (hgz : (∫ z, g (Y i z) ∂P) ≤ 0) :
    (∫ z in {t | S t ≤ 1 / 4}, Y i z ^ (-q) ∂P) ≤
      (K + (1/4 : ℝ) ^ (-q)) * 16 * ∫ z, (Real.sqrt (S z) - 1)^2 ∂P := by
  classical
  let D : Set ι := {i}
  let T := fun z => ∑' j : ↥(Dᶜ : Set ι), a j * Y j z
  have ht : Measurable T := Measurable.tsum fun j : ↥(Dᶜ : Set ι) => (hm j).const_mul _
  have hind : IndepFun (Y i) T P := by
    have h := hi.indepFun_set D Dᶜ disjoint_compl_right hm
    exact h.comp (measurable_pi_apply (⟨i,rfl⟩ : D))
      (show Measurable (fun f : ↥(Dᶜ : Set ι) → ℝ => ∑' j : ↥(Dᶜ : Set ι), a j * f j) from
        Measurable.tsum fun j => (measurable_pi_apply j).const_mul _)
  let E := {t | T t ≤ 1 / 4}
  have hE : MeasurableSet E := measurableSet_le ht measurable_const
  let U := E.indicator (fun _ => (1:ℝ))
  have hu : Integrable U P := (integrable_const _).indicator hE
  have hpair : IndepFun (fun z => g (Y i z)) U P :=
    hind.comp hg (show Measurable ((Set.Iic (1/4 : ℝ)).indicator (fun _ => (1:ℝ))) from
      measurable_const.indicator measurableSet_Iic)
  have he : (∫ z, E.indicator (fun t => g (Y i t)) z ∂P) ≤ 0 := by
    have heq : E.indicator (fun t => g (Y i t)) = (fun t => g (Y i t)) * U := by
      ext z
      by_cases hz : z ∈ E <;> simp [U,hz]
    rw [heq,hpair.integral_mul_eq_mul_integral hgi.1 hu.1]
    exact mul_nonpos_of_nonpos_of_nonneg hgz
      (integral_nonneg (Set.indicator_nonneg (fun _ _ => one_pos.le)))
  have hE' : MeasurableSet {t | S t ≤ 1 / 4} := measurableSet_le hS measurable_const
  let b := (K + (1/4 : ℝ) ^ (-q)) * 16
  rw [← integral_indicator hE', ← integral_const_mul]
  refine le_trans (integral_mono_ae (hneg.indicator hE')
    ((hI.const_mul b).add (hgi.indicator hE)) ?_) ?_
  · filter_upwards [hp,hss] with z hz hh
    have h1 := hh.summable.tsum_subtype_add_tsum_subtype_compl D
    have heq : S z = a i * Y i z + T z := by
      rw [← hh.tsum_eq,← h1]
      congr 1
      rw [tsum_eq_single (⟨i,rfl⟩ : D) (fun j hj => False.elim (hj (Subtype.ext j.property)))]
    have h2 := (hs.summable.le_tsum i (fun j _ => ha j)).trans_eq hs.tsum_eq
    simpa only [Pi.add_apply, Set.indicator,Set.mem_ofPred_eq,E,b] using
      small_scalar hq hK hlo hhi hz (ha i) h2 heq
  · exact (integral_add (hI.const_mul b) (hgi.indicator hE)).trans_le (add_le_of_nonpos_right he)

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
