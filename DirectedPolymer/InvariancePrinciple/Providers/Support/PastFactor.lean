module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation
public import DirectedPolymer.InvariancePrinciple.PolymerExpectation
public import DirectedPolymer.InvariancePrinciple.RescaledWalkPath
public import DirectedPolymer.InvariancePrinciple.Providers.Support.Refresh
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

open Critical2DKPZ.Gaussian
variable {d : ℕ+}
@[expose] noncomputable def along (x : LatticeSite d) (m : ℕ) (a : ℕ+ × LatticeSite d → ℝ)
    (b : ℕ → LatticeSite d) := ∏ j : Fin m, a (walkSite x b j.val)

lemma after_weight (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (m : ℕ) (a : ℕ+ × LatticeSite d → ℝ) (J : (ℕ → LatticeSite d) → ℝ)
    (hs : ∀ b c, (∀ i, m ≤ i → b i = c i) → J b = J c)
    (hi : Integrable (fun b => J b * along x m a b) (referenceWalkIncrementLaw p)) :
    weightedPathExpectation p a x m J =
      (∫ b, J b ∂referenceWalkIncrementLaw p) * weightedPathExpectation p a x m (fun _ => 1) := by
  let R := referenceWalkIncrementLaw p
  let s := Finset.range m
  have hp (b c) : along x m a (s.piecewise b c) = along x m a b := by
    refine Finset.prod_congr rfl fun j _ => congrArg a ?_
    unfold walkSite
    congr 2
    exact Finset.sum_congr rfl fun i hi =>
      s.piecewise_eq_of_mem b c (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi; omega))
  have hJ (b c) : J (s.piecewise b c) = J c :=
    hs _ _ (fun i h => by simp [s, Finset.piecewise, not_lt.mpr h])
  change (∫ b, J b * along x m a b ∂R) = (∫ b, J b ∂R) * ∫ b, 1 * along x m a b ∂R
  erw [← integral_integral_piecewise (fun _ : ℕ => p.toMeasure) (s := s) hi]
  simp_rw [hJ,hp, integral_mul_const, one_mul, integral_const_mul]
  rfl

lemma at_cutoff (p : PMF (LatticeSite d))
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (w : (ℕ+ × LatticeSite d) → Ω → ℝ) (hind : iIndepFun w P)
    (hi : ∀ j, Integrable (w j) P) (hp : ∀ j, ∀ᵐ η ∂P, 0 ≤ w j η)
    (hw : ∀ j, (∫ η, w j η ∂P) = 1) (x : LatticeSite d) (m : ℕ)
    (F : (ℕ → LatticeSite d) → ℝ) (hf : Measurable F) (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1) :
    let R := referenceWalkIncrementLaw p
    let W := fun η n f => weightedPathExpectation p (fun j => w j η) x n f
    (∫ η, |W η m F - (∫ b, F b ∂R) * W η m (fun _ => 1)| ∂P) ≤
      ∫ z, |F z.1 - F (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R) := by
  intro R W
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  obtain ⟨J, hj, ij, hs, he, hu⟩ := refresh p m F hf hb
  have ii : Integrable F R := bounded_integrable hf hb
  have H := A2 p P w hind hi hp hw x m
  obtain ⟨h1,h2,_⟩ := H F ii hf
  have h3 := (H J ij hj).1
  have h4 := (H (fun _ => 1) (integrable_const _) measurable_const).2.1
  have h5 := H (fun b => |F b - J b|) (ii.sub ij).abs (by simp_rw [← Real.norm_eq_abs]; exact (hf.sub hj).norm)
  refine le_trans ?_ hu
  rw [← h5.2.2]
  refine integral_mono_ae (h2.sub (h4.const_mul _)).abs h5.2.1 ?_
  filter_upwards [h1,h3,ae_all_iff.mpr hp] with η hF hJ hpos
  let a := fun i => w i η
  change |W η m F - (∫ b, F b ∂R) * W η m (fun _ => 1)| ≤
    ∫ b, |F b - J b| * along x m a b ∂R
  have eq : W η m J = (∫ b, F b ∂R) * W η m (fun _ => 1) :=
    (after_weight p x m a J hs hJ).trans (congrArg (· * W η m (fun _ => 1)) he)
  rw [← eq]
  change |(∫ b, F b * along x m a b ∂R) - ∫ b, J b * along x m a b ∂R| ≤ _
  erw [← integral_sub hF hJ]
  have h0 (b) : 0 ≤ along x m a b := Finset.prod_nonneg fun _ _ => hpos _
  have hd : |∫ b, (F b - J b) * along x m a b ∂R| ≤ ∫ b, |(F b - J b) * along x m a b| ∂R :=
    abs_integral_le_integral_abs
  simp_rw [abs_mul,abs_of_nonneg (h0 _),sub_mul] at hd
  exact hd

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
