module

public import DirectedPolymer.FreeEnergy.Proofs.Concentration.CountableApproximation
public import DirectedPolymer.GaussianPartitionFunction.Critical2DKPZ.PolymerCalculus.LogSumExp
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic
public import DirectedPolymer.Frozen.GaussianConvexity.G1
public import DirectedPolymer.Frozen.GaussianConvexity.G2
public import DirectedPolymer.Frozen.GaussianConvexity.G3

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open Critical2DKPZ (IsEhrhardType)
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianPartitionFunction
public section

/-- The image law of finitely many distinct scaled sites, including an empty family. -/
theorem finite_sites {Ω : Type u} [MeasurableSpace Ω] {J : Type} {k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : J → Ω → ℝ}
    (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f P)
    {ν : Measure ℝ} (hl : ∀ j, IdentDistrib (f j) id P ν)
    (β : ℝ) (e : Fin k → J) (he : Function.Injective e)
    (h : ℝ → ℝ) (hh : Measurable h)
    (hs : ν.map (fun r => β * r) = (gaussianReal 0 1).map h) :
    P.map (fun η i => β * f (e i) η) =
      (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun z i => h (z i)) := by
  have hi' : iIndepFun (fun i η => β * f (e i) η) P :=
    (hi.precomp he).comp (fun _ r => β * r) (by fun_prop)
  rw [iIndepFun.map_fun_eq_pi_map (f := fun i η => β * f (e i) η) (by fun_prop) hi',
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have ht (i : Fin k) : P.map (fun η => β * f (e i) η) = (gaussianReal 0 1).map h := by
    have h0 : P.map (f (e i)) = ν := by simpa using (hl (e i)).map_eq
    rw [← hs, ← h0, Measure.map_map (by fun_prop) (hf (e i))]
    rfl
  simp_rw [ht]
  exact (Measure.pi_map_pi (μ := fun _ : Fin k => gaussianReal 0 1)
    (f := fun _ => h) (fun _ => hh.aemeasurable)).symm

/-- Each path exponent is a sum of convex functions of individual coordinates. -/
theorem convex_energy {k L : ℕ} (a : Fin L → Fin k)
    {h : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ h) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin k) =>
      ∑ j, (h (z (a j)) - c)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hle := hc.2 (Set.mem_univ (x (a j))) (Set.mem_univ (y (a j))) hr hs hrs
  simp only [smul_eq_mul] at hle
  linarith [congrArg (fun z => z * c) hrs]

/-- Enumerate sites, not visits. Paths meeting at a site use the same Gaussian. -/
theorem finite_paths {Ω : Type u} [MeasurableSpace Ω] {J ι : Type} {L : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : J → Ω → ℝ}
    (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f P)
    {ν : Measure ℝ} (hl : ∀ j, IdentDistrib (f j) id P ν)
    (β c : ℝ) (hs : IsEhrhardType (ν.map (fun r => β * r)))
    (q : PMF ι) (a : ι → Fin L → J) (S : Finset ι)
    (i₀ : ι) (hi₀ : i₀ ∈ q.support) (hS : i₀ ∈ S) :
    IsEhrhardType (P.map fun η => Real.log (∑ i ∈ S, (q i).toReal *
      Real.exp (∑ j, (β * f (a i j) η - c)))) := by
  obtain ⟨h, hm, hc, hν⟩ := (isEhrhardType_iff_exists_monotone_convex _).mp hs
  let T := Finset.univ.image (fun z : ↥S × Fin L => a z.1.val z.2)
  let e := Fintype.equivFin ↥T
  let k := Fintype.card ↥T
  let emb : Fin k → J := fun i => (e.symm i).val
  have he : Function.Injective emb := Subtype.val_injective.comp e.symm.injective
  let idx (i : ↥S) (j : Fin L) : Fin k :=
    e ⟨a i.val j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
  have hid (i : ↥S) (j : Fin L) : emb (idx i j) = a i.val j := by simp [idx, emb]
  let w := fun i : ↥S => (q i.val).toReal
  have hp : ∃ i, 0 < w i :=
    ⟨⟨i₀, hS⟩, ENNReal.toReal_pos ((q.mem_support_iff _).mp hi₀) (q.apply_ne_top _)⟩
  let H := fun z : Fin k → ℝ =>
    Real.log (∑ i : ↥S, w i * Real.exp (∑ j, (z (idx i j) - c)))
  have hH : Measurable H := by unfold H; fun_prop
  let Y := fun z : EuclideanSpace ℝ (Fin k) => fun i => h (z i)
  have hh := hm.measurable
  have hY : Measurable Y := by unfold Y; fun_prop
  have hconv : ConvexOn ℝ Set.univ (H ∘ Y) :=
    Critical2DKPZ.PolymerCalculus.convexOn_log_weighted_exp_sum
      (f := fun i (z : EuclideanSpace ℝ (Fin k)) => ∑ j, (h (z (idx i j)) - c))
      convex_univ (fun i => ENNReal.toReal_nonneg) hp (fun i => convex_energy (idx i) hc c)
  have ht := isEhrhardType_map_of_convex_gaussian (stdGaussian _) _ hconv
  have hmap := finite_sites hf hi hl β emb he h hh hν
  rw [← Measure.map_map hH hY, ← hmap, Measure.map_map hH (by fun_prop)] at ht
  convert ht using 2
  funext η
  simp only [Function.comp_apply, H, w, hid]
  rw [← Finset.sum_attach]
  rfl

/-- Approximate the single joint path law by finite sets containing one fixed
atom. Only almost sure convergence is needed for weak closure. -/
theorem countable_paths {Ω : Type u} [MeasurableSpace Ω] {J ι : Type} [Countable ι] {L : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : J → Ω → ℝ}
    (hf : ∀ j, Measurable (f j)) (hi : iIndepFun f P)
    {ν : Measure ℝ} (hl : ∀ j, IdentDistrib (f j) id P ν)
    (β c : ℝ) (hs : IsEhrhardType (ν.map (fun r => β * r)))
    (q : PMF ι) (a : ι → Fin L → J) (W : Ω → ℝ≥0∞)
    (hw : ∀ η, W η = ∑' i, q i * ENNReal.ofReal
      (Real.exp (∑ j, (β * f (a i j) η - c))))
    (hm : Measurable W) (ht : ∀ᵐ η ∂P, W η < ⊤) :
    IsEhrhardType (P.map fun η => Real.log (W η).toReal) := by
  obtain ⟨i₀, hi₀⟩ := q.support_nonempty
  obtain ⟨s, _, hs'⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  let S := fun n => insert i₀ (s n)
  have hS : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun n => Finset.subset_insert i₀ (s n)) hs'
  let X := fun i η => Real.exp (∑ j, (β * f (a i j) η - c))
  let U := fun n η => Real.log (∑ i ∈ S n, (q i).toReal * X i η)
  have hU : ∀ n, AEMeasurable (U n) P := by
    intro n
    unfold U X
    fun_prop
  have hlim : ∀ᵐ η ∂P, Tendsto (fun n => U n η) atTop (𝓝 (Real.log (W η).toReal)) := by
    filter_upwards [ht] with η hη
    rw [hw] at hη ⊢
    exact (FreeEnergy.partial_log_tendsto q (fun i => X i η)
      (fun _ => Real.exp_pos _) i₀ hi₀ hη.ne).comp hS
  have hdist := tendstoInDistribution_of_ae_tendsto (X := U)
    (Z := fun η => Real.log (W η).toReal) hU (by fun_prop) hlim
  exact isEhrhardType_of_tendsto _ _ hdist.tendsto
    (fun n => finite_paths hf hi hl β c hs q a (S n) i₀ hi₀ (Finset.mem_insert_self ..))

end
end DirectedPolymer.Internal.GaussianPartitionFunction
