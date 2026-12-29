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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.PathFactor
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
lemma fixed_path (μ : (ℕ+ × LatticeSite d) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, (∫ a, max (a i) 0 ∂Measure.infinitePi μ) = 1)
    (x : LatticeSite d) (b : ℕ → LatticeSite d) {m N : ℕ} (hmN : m ≤ N)
    (E : (ℕ+ × LatticeSite d → ℝ) → ℝ) (hE : Measurable E)
    (hb : ∀ a, E a ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ a c, a ≤ c → (∀ i : ℕ+ × LatticeSite d, i.1.val ≤ m → a i = c i) → E a ≤ E c) :
    (∫ a, pathFactor x b 0 m a * E a ∂Measure.infinitePi μ) ≤
      ∫ a, pathFactor x b 0 N a * E a ∂Measure.infinitePi μ := by
  let s := (Finset.range (N-m)).image (fun i => walkSite x b (m+i))
  have outside (i : ℕ+ × LatticeSite d) (hi : i.1.val ≤ m) : i ∉ s := by
    rintro hm
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hm
    simp [walkSite] at hi
  have hsplit : (fun a => pathFactor x b 0 m a * pathFactor x b m (N-m) a) =
      pathFactor x b 0 N := funext (pathFactor_split x b hmN)
  have hv := pathFactor_mean μ h x b m (N-m)
  have hu := pathFactor_mean μ h x b 0 m
  have hf (k l) : Measurable (pathFactor x b k l) :=
    (pathFactor_meas x k l).comp (measurable_id.prodMk (measurable_const (a := b)))
  have hh : Integrable (fun a => pathFactor x b 0 m a * pathFactor x b m (N-m) a)
      (Measure.infinitePi μ) := hsplit.symm ▸ (pathFactor_mean μ h x b 0 N).1
  simp_rw [← pathFactor_split x b hmN]
  refine splice_harris μ s _ _ E ?_ ?_ (hf _ _) (hf _ _) hE
    (pathFactor_nonneg _ _ _ _) (pathFactor_nonneg _ _ _ _) hb (pathFactor_mono _ _ _ _)
    ?_ hu.1 hv.1 hh hv.2
  · intro a c
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [Finset.piecewise_eq_of_notMem _ _ _ (outside _ (by simp [walkSite]))]
  · intro a c
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩)]
  · intro b a c hac
    apply he
    · intro i
      simp only [Finset.piecewise]
      split
      · exact hac _
      · exact le_rfl
    · intro i hi
      simp [Finset.piecewise, outside i hi]

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
