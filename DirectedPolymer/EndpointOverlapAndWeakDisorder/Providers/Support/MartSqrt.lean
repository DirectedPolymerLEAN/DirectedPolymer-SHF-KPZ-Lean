module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.FiniteEnergy
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open PredictiveOverlapAndSecondMoments

variable {ι : Type v} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {π : ι → ℝ} {Y : ι → Ω → ℝ}

theorem integrable_root {Z : Ω → ℝ} (hz : Integrable Z P) :
    Integrable (fun η => Real.sqrt (Z η)) P := by
  apply (hz.abs.add (integrable_const (1:ℝ))).mono' hz.aemeasurable.sqrt.aestronglyMeasurable
  refine Eventually.of_forall fun η => ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (Z η) ≤ |Z η| + 1
  exact (Real.sqrt_le_sqrt (le_abs_self _)).trans (by
    nlinarith only [Real.sq_sqrt (abs_nonneg (Z η)),sq_nonneg (Real.sqrt |Z η| - 1),
      abs_nonneg (Z η)])

theorem root_scalar {z t : ℝ} (hz : 0 ≤ z) (ht : t ≤ 1/2) :
    t*(z-1)-2*t^2 ≤ z + 1 - 2 * Real.sqrt z := by
  have H := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (Real.sqrt z - 1))
  linarith only [H, sq_nonneg (Real.sqrt z - 1 - 2*t), Real.sq_sqrt hz,
    congrArg (fun x => t*x) (Real.sq_sqrt hz)]

theorem root_by_test {Z X : Ω → ℝ} (hz : Integrable Z P)
    (he : (∫ η, Z η ∂P) = 1) (hpos : ∀ᵐ η ∂P, 0 ≤ Z η)
    (hx : Integrable X P) (hb : ∀ᵐ η ∂P, X η ∈ Set.Icc (0:ℝ) 1)
    (hxz : Integrable (fun η => X η * Z η) P)
    {a q : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hc : a*q ≤ (∫ η, X η * Z η ∂P) - ∫ η, X η ∂P)
    (hv : (∫ η, (X η - ∫ ξ, X ξ ∂P)^2 ∂P) ≤ q) :
    a^2 / 16 * q ≤ 1 - (∫ η, Real.sqrt (Z η) ∂P) := by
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
  have hsa := integrable_root hz
  have hle : (∫ η, a/4 * (X η * Z η - X η - m*(Z η-1)) -
      (2*(a/4)^2) * (X η - m)^2 ∂P) ≤ ∫ η, Z η + 1 - 2 * Real.sqrt (Z η) ∂P := by
    apply integral_mono_ae ((hf.const_mul _).sub (hv'.const_mul _))
      ((hz.add (integrable_const _)).sub (hsa.const_mul _))
    filter_upwards [hpos,hb] with η hη hh
    have ht : a/4 * (X η - m) ≤ 1/2 := by
      nlinarith only [ha1, mul_le_of_le_one_right ha.le hh.2,mul_nonneg ha.le hm]
    simp only [Pi.sub_apply,Pi.add_apply]
    linarith only [root_scalar hη ht]
  rw [integral_sub (hf.const_mul _) (hv'.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub hg (hz'.const_mul _),integral_sub hxz hx,integral_const_mul,
    integral_sub (show Integrable (fun η => Z η + 1) P from hz.add (integrable_const _)) (hsa.const_mul _),hz1,mul_zero,sub_zero,
    integral_add hz (integrable_const _),he,integral_const,integral_const_mul] at hle
  simp only [probReal_univ, one_smul] at hle
  change (∫ η, (X η - m)^2 ∂P) ≤ q at hv
  linarith only [hle,mul_le_mul_of_nonneg_left hc ha.le,
    mul_le_mul_of_nonneg_left hv (sq_nonneg a)]


/- The centered finite indicator test used in the logarithmic estimate of
PredictiveOverlapAndSecondMoments.Lower also controls the square-root loss.
Here the site weights need only a first moment. -/
set_option maxHeartbeats 900000 in
theorem root_drift [Countable ι] (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hi : iIndepFun Y P) (hy : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
    (hint : ∀ i, Integrable (Y i) P) (hmean : ∀ i, (∫ η, Y i η ∂P) = 1)
    {a : ℝ} (ha : 0 < a) (haY : ∀ i, a ≤ ∫ η, max 0 (Y i η - 1) ∂P) :
    let Z := fun η => ∑' i, π i * Y i η
    Integrable Z P ∧ (∫ η, Z η ∂P) = 1 ∧
      a^2/16 * (∑' i, π i^2) ≤ 1 - ∫ η, Real.sqrt (Z η) ∂P := by
  intro Z
  have hnn (i) : ∀ᵐ η ∂P, 0 ≤ π i * Y i η := (hy i).mono fun _ h => mul_nonneg (hp i) h.le
  have hzs : ∀ᵐ η ∂P, 0 ≤ Z η := (ae_all_iff.mpr hnn).mono fun _ h => tsum_nonneg h
  have hsum : HasSum (fun i => ∫ η, π i * Y i η ∂P) 1 := by
    simp_rw [integral_const_mul,hmean,mul_one]
    exact hs
  obtain ⟨_,hz,he⟩ := mixture_sum hnn (fun i => (hint i).const_mul _) hsum.summable
  have h1 : (∫ η, Z η ∂P) = 1 := he.unique hsum
  refine ⟨hz,h1,?_⟩
  have ha1 : a ≤ 1 := by
    have hn : Nonempty ι := by
      by_contra! h
      have ht := hs.tsum_eq
      simp at ht
    obtain ⟨i⟩ := hn
    refine (haY i).trans ((integral_mono_ae ?_ (hint i) ?_).trans_eq (hmean i))
    · by_contra hni
      have h := haY i
      rw [integral_undef hni] at h
      exact ha.not_ge h
    · filter_upwards [hy i] with η hη
      exact max_le hη.le (sub_le_self _ zero_le_one)
  let D := fun i η => if 1 < Y i η then (1:ℝ) else 0
  have hiD : iIndepFun D P := hi.comp (fun _ x => if 1 < x then (1:ℝ) else 0)
    (fun _ => measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)
  have hb (i η) : D i η ∈ Set.Icc (0:ℝ) 1 := by dsimp [D]; split <;> simp
  have hm (i) : AEMeasurable (D i) P :=
    (show Measurable (fun x => if (1:ℝ) < x then (1:ℝ) else 0) from
      measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const).comp_aemeasurable
        (hint i).aemeasurable
  have hn (i η) : ‖D i η‖ ≤ 1 := by rw [Real.norm_of_nonneg (hb i η).1]; exact (hb i η).2
  have hL (i) : MemLp (D i) 2 P := MemLp.of_bound (hm i).aestronglyMeasurable 1
    (Eventually.of_forall (hn i))
  have hD (i) := (hL i).integrable (by norm_num)
  have h2 (i) : (∫ η, D i η ^ 2 ∂P) ≤ 1 := by
    have hle : ∀ η, D i η ^ 2 ≤ (1:ℝ) := fun η => by dsimp [D]; split <;> simp
    simpa using integral_mono (hL i).integrable_sq (integrable_const _) hle
  have hz' : Integrable Z P := hz
  have hdz (i) : Integrable (fun η => D i η * Z η) P :=
    hz'.bdd_mul (hD i).1 (Eventually.of_forall (hn i))
  apply le_of_tendsto ((weight_sq hp hs).hasSum.mul_left (a^2/16))
  refine Eventually.of_forall fun s => ?_
  rw [← Finset.mul_sum]
  let X (η : Ω) := ∑ i ∈ s, π i * D i η
  have hx : Integrable X P := integrable_finsetSum s (fun i _ => (hD i).const_mul _)
  have hxz : (fun η => X η * Z η) = fun η => ∑ i ∈ s, π i * (D i η * Z η) := by
    ext η; dsimp [X]; rw [Finset.sum_mul]; simp only [mul_assoc]
  refine root_by_test hz' h1 hzs hx ?_ ?_ ha ha1 ?_
    (by simpa only [one_mul] using finite_variance (s := s) hiD hL h2 π)
  · refine Eventually.of_forall fun η => ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hb i η).1,?_⟩
    exact (Finset.sum_le_sum (s := s) fun i _ =>
      mul_le_of_le_one_right (hp i) (hb i η).2).trans
      ((hs.summable.sum_le_tsum s (fun i _ => hp i)).trans_eq hs.tsum_eq)
  · rw [hxz]
    exact integrable_finsetSum s (fun i _ => (hdz i).const_mul _)
  · rw [hxz]
    dsimp only [X]
    rw [integral_finsetSum s (fun i _ => (hdz i).const_mul (π i)),
        integral_finsetSum s (fun i _ => (hD i).const_mul (π i)),
        ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_const_mul,integral_const_mul]
    have hi' : (∫ η, D i η * Z η ∂P) =
        (∫ η, D i η ∂P) + π i * ∫ η, max 0 (Y i η - 1) ∂P :=
      threshold hp hs hi hy hint hmean i (D i) (fun _ => rfl) (hD i) (hb i)
    rw [hi']
    linarith only [mul_le_mul_of_nonneg_left (haY i) (sq_nonneg (π i))]

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
