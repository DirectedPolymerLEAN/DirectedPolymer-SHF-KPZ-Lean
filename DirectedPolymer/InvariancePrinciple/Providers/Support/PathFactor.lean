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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.SpliceHarris
public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultA2
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

variable {d : ℕ+}
@[expose] def walkSite (x : LatticeSite d) (b : ℕ → LatticeSite d) (n : ℕ) : ℕ+ × LatticeSite d :=
  (⟨n+1,Nat.succ_pos n⟩,x + ∑ i ∈ Finset.range (n+1), b i)
@[expose] noncomputable def pathFactor (x : LatticeSite d) (b : ℕ → LatticeSite d)
    (m k : ℕ) (a : ℕ+ × LatticeSite d → ℝ) : ℝ :=
  ∏ j : Fin k, max (a (walkSite x b (m + j.val))) 0

lemma pathFactor_nonneg (x : LatticeSite d) (b : ℕ → LatticeSite d)
    (m k : ℕ) (a : ℕ+ × LatticeSite d → ℝ) : 0 ≤ pathFactor x b m k a :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

lemma pathFactor_mono (x : LatticeSite d) (b : ℕ → LatticeSite d)
    (m k : ℕ) : Monotone (pathFactor x b m k) := by
  intro a c h
  exact Finset.prod_le_prod₀ (fun _ _ => le_max_right _ _) (fun _ _ => max_le_max (h _) le_rfl)

lemma pathFactor_meas (x : LatticeSite d) (m k : ℕ) :
    Measurable (fun z : (ℕ+ × LatticeSite d → ℝ) × (ℕ → LatticeSite d) =>
      pathFactor x z.2 m k z.1) := by
  apply Finset.measurable_prod
  intro j _
  have h : Measurable (fun y : (ℕ+ × LatticeSite d → ℝ) × LatticeSite d =>
      y.1 (⟨m+j.val+1,Nat.succ_pos _⟩,y.2)) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply (X := fun _ : ℕ+ × LatticeSite d => ℝ) (⟨m+j.val+1,Nat.succ_pos _⟩,i)
  exact (h.comp (measurable_fst.prodMk (show Measurable (fun z :
    (ℕ+ × LatticeSite d → ℝ) × (ℕ → LatticeSite d) => (walkSite x z.2 (m+j.val)).2) by
      unfold walkSite; fun_prop))).max measurable_const

lemma pathFactor_split (x : LatticeSite d) (b : ℕ → LatticeSite d)
    {m N : ℕ} (h : m ≤ N) (a : ℕ+ × LatticeSite d → ℝ) :
    pathFactor x b 0 m a * pathFactor x b m (N-m) a = pathFactor x b 0 N a := by
  let f := fun i => max (a (walkSite x b i)) 0
  simp only [pathFactor, zero_add]
  rw [Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range (fun i => f (m+i)),
      Fin.prod_univ_eq_prod_range f, ← Finset.prod_range_add, Nat.add_sub_of_le h]

lemma pathFactor_mean (μ : (ℕ+ × LatticeSite d) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, (∫ a, max (a i) 0 ∂Measure.infinitePi μ) = 1)
    (x : LatticeSite d) (b : ℕ → LatticeSite d) (m k : ℕ) :
    Integrable (pathFactor x b m k) (Measure.infinitePi μ) ∧
    (∫ a, pathFactor x b m k a ∂Measure.infinitePi μ) = 1 := by
  let I := fun j : Fin k => walkSite x b (m + j.val)
  have hi : Function.Injective I := by
    intro j l e
    have hh := congrArg (fun q : ℕ+ × LatticeSite d => q.1.val) e
    exact Fin.ext (Nat.add_left_cancel (Nat.succ.inj hh))
  have hind := (iIndepFun_infinitePi (P := μ) (X := fun _ r => max r 0)
    (fun i => measurable_id.max measurable_const)).precomp hi
  have hh : (∫ a, pathFactor x b m k a ∂Measure.infinitePi μ) = 1 := by
    refine (hind.integral_fun_prod_eq_prod_integral
      (fun j => ((measurable_pi_apply (I j)).max measurable_const).aestronglyMeasurable)).trans ?_
    simp [h]
  exact ⟨by by_contra hn; exact zero_ne_one ((integral_undef hn).symm.trans hh), hh⟩

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
