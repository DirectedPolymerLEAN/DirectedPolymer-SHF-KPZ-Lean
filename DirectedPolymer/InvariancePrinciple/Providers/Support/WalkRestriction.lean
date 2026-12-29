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
public import Mathlib.Probability.Independence.InfinitePi
public import DirectedPolymer.InfiniteVolume.Providers.Support.Mass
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
lemma initialWalkLaw (p : PMF (LatticeSite d)) (n : ℕ) :
    (referenceWalkIncrementLaw p).map (fun b (i : Fin n) => b i.val) =
      Measure.pi (fun _ : Fin n => p.toMeasure) := by
  have h : iIndepFun (fun (j : ℕ) (b : ℕ → LatticeSite d) => b j)
      (referenceWalkIncrementLaw p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => p.toMeasure)
      (X := fun _ => id) (fun _ => measurable_id)
  have q := (h.precomp (Fin.val_injective (n := n))).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply _).aemeasurable)
  simpa only [referenceWalkIncrementLaw, Measure.infinitePi_map_eval] using q

lemma propPosition (x : LatticeSite d) (N : ℕ) (b : ℕ → LatticeSite d) (j : Fin N) :
    pathPosition 0 N x (fun i => b i.val)
      ⟨0 + j.val + 1, Nat.zero_le _, by omega⟩ =
      x + ∑ i ∈ Finset.range (j.val+1), b i := by
  unfold pathPosition
  simp only [Nat.zero_add, Nat.sub_zero, Nat.add_le_add_iff_right]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ j.val then b k else 0)]
  rw [← Finset.sum_filter]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma productOfPathWeights (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (x : LatticeSite d) (N : ℕ) (b : ℕ → LatticeSite d) :
    (∏ j : Fin N, (w (⟨j.val + 1, Nat.succ_pos _⟩,
      x + ∑ i ∈ Finset.range (j.val + 1), b i)).val) =
      (pathWeight w 0 N (Nat.zero_le _) x (fun i => b i.val)).val := by
  simp only [pathWeight, Nat.sub_zero]
  apply Finset.prod_congr rfl
  intro j _
  refine congrArg (fun z => (w z).val) (Prod.ext ?_ (propPosition x N b j).symm)
  exact Subtype.ext (by simp only [Nat.zero_add])

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
