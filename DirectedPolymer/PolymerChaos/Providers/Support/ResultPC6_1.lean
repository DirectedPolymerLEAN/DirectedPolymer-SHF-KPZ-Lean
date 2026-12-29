module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.Picks
import Mathlib.Tactic
public import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι u uα uγ
namespace DirectedPolymer.Internal.PolymerChaos.Proofs
public section

open DirectedPolymer.Internal.SpatialMoments
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {p : PMF (LatticeSite d)} {m n : ℕ} {hmn : m ≤ n} {x y : LatticeSite d}
  {g : LatticeSite d → ℝ} {A : Finset (ℕ+ × LatticeSite d)}

open Finset

theorem ordered_sum (K : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) (k : ℕ) :
    (∑ A ∈ (Icc (m+1) n).powersetCard k, links K m A * g (max m (A.sup id))) =
      block K g k m n := by
  induction k generalizing m with
  | zero =>
    unfold block
    rw [sum_eq_single m]
    · simp [links,chain,renewalKernelConvolution]
    · intro j hj hn
      simp [chain,(mem_Icc.mp hj).1,renewalKernelConvolution,Ne.symm hn]
    · simp [hmn]
  | succ k ih =>
    rw [pick_sum,block_step]
    refine sum_congr rfl fun r hr => ?_
    have hm := (mem_Icc.mp hr).1
    have h : m ≤ r := by omega
    rw [← ih r (mem_Icc.mp hr).2,mul_sum]
    refine sum_congr rfl fun B hb => ?_
    have hs (b) (h : b ∈ B) : r < b := (mem_Icc.mp ((mem_powersetCard.mp hb).1 h)).1
    rw [links_insert K h hs,sup_insert,mul_assoc]
    have he : max m (id r ⊔ B.sup id) = max r (B.sup id) :=
      (max_assoc m r _).symm.trans (by rw [max_eq_right h])
    rw [he]

theorem PC6_1 : (
∀ (K : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) (k : ℕ),
  let prev := fun (A : Finset ℕ) (t : ℕ) => max m ((A.filter (fun s => s < t)).sup id)
  (∑ A ∈ (Finset.Icc (m + 1) n).powersetCard k,
    (∏ t ∈ A, K (prev A t) t) * g (max m (A.sup id))) =
  ∑ j : Fin (n - m + 1),
    renewalKernelConvolution (fun s r => K s (s + (r : ℕ))) k m (m + j.val)
      (Nat.le_add_right _ _) * g (m + j.val)
) := by
  intro K g m n h k
  exact (ordered_sum K g m n h k).trans (block_fin K g k m n h)

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
