module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Upper
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

variable {ι : Type v} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {π : ι → ℝ} {Y : ι → Ω → ℝ}

theorem lower_by_test {Z X : Ω → ℝ} (hz : Integrable Z P)
    (he : (∫ η, Z η ∂P) = 1) (hpos : ∀ᵐ η ∂P, 0 < Z η)
    (hl : Integrable (fun η => Real.log (Z η)) P)
    (hx : Integrable X P) (hb : ∀ᵐ η ∂P, X η ∈ Set.Icc (0:ℝ) 1)
    (hxz : Integrable (fun η => X η * Z η) P)
    {a q : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hc : a*q ≤ (∫ η, X η * Z η ∂P) - ∫ η, X η ∂P)
    (hv : (∫ η, (X η - ∫ ξ, X ξ ∂P)^2 ∂P) ≤ q) :
    a^2 / 4 * q ≤ -(∫ η, Real.log (Z η) ∂P) := by
  let m := ∫ η, X η ∂P
  have hm : 0 ≤ m := integral_nonneg_of_ae (hb.mono fun _ h => h.1)
  have hL : MemLp X 2 P := MemLp.of_bound hx.1 1 <| hb.mono fun η h => by
    rw [Real.norm_of_nonneg h.1]; exact h.2
  have hv' : Integrable (fun η => (X η - m)^2) P := (hL.sub (memLp_const m)).integrable_sq
  have hz' : Integrable (fun η => Z η - 1) P := hz.sub (integrable_const _)
  have hz1 : (∫ η, Z η - 1 ∂P) = 0 := by
    rw [integral_sub hz (integrable_const _),he, integral_const]; simp
  have hg : Integrable (fun η => X η * Z η - X η) P := hxz.sub hx
  have hf : Integrable (fun η => X η * Z η - X η - m * (Z η - 1)) P :=
    hg.sub (hz'.const_mul _)
  have hle : (∫ η, a/2 * (X η * Z η - X η - m*(Z η-1)) -
      (a/2)^2 * (X η - m)^2 ∂P) ≤ ∫ η, Z η - 1 - Real.log (Z η) ∂P := by
    apply integral_mono_ae ((hf.const_mul _).sub (hv'.const_mul _)) (hz'.sub hl)
    filter_upwards [hpos,hb] with η hη hh
    have ht : a/2 * (X η - m) ≤ 1/2 := by
      nlinarith [hh.2,mul_nonneg ha.le hm]
    simp only [Pi.sub_apply]
    linarith only [loss_lower hη ht]
  rw [integral_sub (hf.const_mul _) (hv'.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub hg (hz'.const_mul _),integral_sub hxz hx,integral_const_mul,
    integral_sub hz' hl,hz1,mul_zero,sub_zero,zero_sub] at hle
  change (∫ η, (X η - m)^2 ∂P) ≤ q at hv
  linarith only [hle,mul_le_mul_of_nonneg_left hc ha.le,
    mul_le_mul_of_nonneg_left hv (sq_nonneg a)]

omit [IsProbabilityMeasure P] in
theorem threshold [Countable ι] (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hi : iIndepFun Y P) (hy : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
    (hm : ∀ i, Integrable (Y i) P) (he : ∀ i, (∫ η, Y i η ∂P) = 1)
    (i : ι) (D : Ω → ℝ) (hD : ∀ η, D η = if 1 < Y i η then 1 else 0)
    (hd : Integrable D P) (hb : ∀ η, D η ∈ Set.Icc (0:ℝ) 1) :
    let Z := fun η => ∑' j, π j * Y j η
    (∫ η, D η * Z η ∂P) = (∫ η, D η ∂P) + π i * ∫ η, max 0 (Y i η - 1) ∂P := by
  intro Z
  let F (j : ι) (η : Ω) := D η * (π j * Y j η)
  have hint (j) : Integrable (F j) P := ((hm j).const_mul _).bdd_mul hd.1
    (c := 1) (Eventually.of_forall fun η => by rw [Real.norm_of_nonneg (hb η).1]; exact (hb η).2)
  have hn (j) : ∀ᵐ η ∂P, 0 ≤ F j η := (hy j).mono fun η h =>
    mul_nonneg (hb η).1 (mul_nonneg (hp j) h.le)
  let m := ∫ η, D η ∂P
  let b := ∫ η, max 0 (Y i η - 1) ∂P
  have ha : HasSum (fun j => ∫ η, F j η ∂P) (m + π i * b) := by
    have hsingle : HasSum (fun j => if j = i then π i * b else 0) (π i * b) :=
      hasSum_ite_eq i _
    have h := (hs.mul_right m).add hsingle
    rw [one_mul] at h
    refine h.congr_fun ?_
    intro j
    have herr : (∫ η, F j η ∂P) = π j * (∫ η, D η * Y j η ∂P) := by
      rw [← integral_const_mul]; apply integral_congr_ae
      exact Eventually.of_forall fun η => by dsimp [F]; ring
    rw [herr]
    by_cases hji : j = i
    · subst j
      have hmul : Integrable (fun η => D η * Y i η) P := (hm i).bdd_mul hd.1
        (c := 1) (Eventually.of_forall fun η => by rw [Real.norm_of_nonneg (hb η).1]; exact (hb η).2)
      have hsub : b = (∫ η, D η * Y i η ∂P) - m := by
        dsimp only [m,b]
        rw [← integral_sub hmul hd]
        apply integral_congr_ae
        refine Eventually.of_forall fun η => ?_
        dsimp only
        rw [hD]
        split
        · rw [max_eq_right (by linarith)]; ring
        · rw [max_eq_left (by linarith)]; ring
      rw [ite_eq_left rfl, hsub]; ring
    · have hdi : IndepFun D (Y j) P := by
        rw [show D = (fun x : ℝ => if 1 < x then (1:ℝ) else 0) ∘ Y i from funext hD]
        exact (hi.indepFun (Ne.symm hji)).comp
          (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)
          measurable_id
      have hi' : (∫ η, D η * Y j η ∂P) = m * (∫ η, Y j η ∂P) :=
        hdi.integral_mul_eq_mul_integral hd.1 (hm j).1
      rw [ite_eq_right hji,hi',he]; ring
  have h := (mixture_sum hn hint ha.summable).2.2
  have heq : (fun η => D η * Z η) = fun η => ∑' j, F j η := by
    ext η; exact tsum_mul_left.symm
  rw [heq]
  exact h.unique ha

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
