module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.LowIntegral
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

lemma average_inverse {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} {a : ι → ℝ}
    (q : ℝ) (hq : 0 < q)
    (ha : ∀ i, 0 ≤ a i) (hs : HasSum a 1)
    (hp : ∀ᵐ z ∂P, ∀ i, 0 < Y i z)
    {S : Ω → ℝ} (hS : Measurable S)
    (hss : ∀ᵐ z ∂P, HasSum (fun i => a i * Y i z) (S z) ∧ 0 < S z)
    (hne : ∀ i, Integrable (fun z => Y i z ^ (-q)) P)
    (b : ℝ) (hb : ∀ i, (∫ z, Y i z ^ (-q) ∂P) = b)
    (C : ℝ) (hc : ∀ i, (∫ z in {t | S t ≤ 1 / 4}, Y i z ^ (-q) ∂P) ≤ C) :
    Integrable (fun z => S z ^ (-q)) P ∧
    (∫ z in {t | S t ≤ 1 / 4}, S z ^ (-q) ∂P) ≤ C := by
  let Z := fun i z => Y i z ^ (-q)
  let T := fun z => ∑' i, a i * Z i z
  let D := {t | S t ≤ 1 / 4}
  have hZ : ∀ᵐ z ∂P, ∀ i, 0 < Z i z :=
    hp.mono fun z hz i => Real.rpow_pos_of_pos (hz i) _
  obtain ⟨ht,hi,_⟩ := average_sum ha hs Z hZ hne b hb
  have hj : ∀ᵐ z ∂P, S z ^ (-q) ≤ T z := by
    have ha' : (∑' i, ENNReal.ofReal (a i)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg ha hs.summable, hs.tsum_eq, ENNReal.ofReal_one]
    filter_upwards [hss,hp,ht] with z hz hy hu
    refine PolymerComparisons.Proofs.ratio_jensen ha' hy hz.2 ?_
      (NegativeMoments.Proofs.convex_inverse hq) ?_
    · simpa only [fun i => ENNReal.toReal_ofReal (ha i)] using hz.1
    · simpa only [fun i => ENNReal.toReal_ofReal (ha i)] using hu.1
  have hsn : ∀ᵐ z ∂P, 0 ≤ S z ^ (-q) :=
    hss.mono fun z hz => Real.rpow_nonneg hz.2.le _
  have hsi := hi.mono_nonneg (hS.pow_const (-q)).aestronglyMeasurable hsn hj
  refine ⟨hsi,(integral_mono_ae (μ := P.restrict D) hsi.integrableOn hi.integrableOn
    (ae_restrict_of_ae hj)).trans ?_⟩
  have hn (i) : ∀ᵐ z ∂P.restrict D, 0 ≤ a i * Z i z :=
    ae_restrict_of_ae (hZ.mono fun z hz => mul_nonneg (ha i) (hz i).le)
  have hm (i) : Integrable (fun z => a i * Z i z) (P.restrict D) :=
    ((hne i).const_mul _).integrableOn
  have hb' (i) : (∫ z in D, a i * Z i z ∂P) ≤ a i * b := by
    rw [integral_const_mul,← hb i]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (hne i) (hZ.mono fun z hz => (hz i).le)) (ha i)
  have hu := Summable.of_nonneg_of_le (fun i => integral_nonneg_of_ae (hn i))
    hb' (hs.mul_right b).summable
  have ht' := (PredictiveOverlapAndSecondMoments.mixture_sum
    (F := fun i z => a i * Z i z) hn hm hu).2.2
  refine (hasSum_le (fun i => ?_) ht' (hs.mul_right C)).trans (one_mul C).le
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hc i) (ha i)

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
