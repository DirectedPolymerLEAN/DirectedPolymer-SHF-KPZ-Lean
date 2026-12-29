module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.Markov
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

theorem visit_push (hg : Summable (fun y => (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y|))
    (k : ℕ) (a : ℕ → ℕ+ × LatticeSite d) (t : ℕ → ℕ) (z : ℕ → LatticeSite d)
    (hm : t 0 = m) (hx : z 0 = x) (hta : ∀ j, t (j+1) = (a j).1.val)
    (hza : ∀ j, z (j+1) = (a j).2)
    (ht : ∀ j < k, t j < t (j+1)) (hn : t k ≤ n) :
    HasSum (fun y => (∏ j ∈ Finset.range k, q p (t (j+1)-t j) (z j) (z (j+1))) *
        q p (n-t k) (z k) y * g y)
      (referenceWalkVisitWeight p m n hmn x g ((Finset.range k).image a)) := by
  let S := (Finset.range k).image a
  let w := fun b : PathIncrements d (n-m) =>
    if S ⊆ pathArrivalSites m n hmn x b then referencePathProbability p b else 0
  let e := fun b : PathIncrements d (n-m) => pathPosition m n x b ⟨n,hmn,le_rfl⟩
  have hw : ∀ b, w b ≠ ⊤ := fun b => by unfold w; split <;> simp [ref_ne]
  have hs : Summable fun b => (w b).toReal * g (e b) := by
    refine (pay hg).summable.of_norm_bounded fun b => ?_
    unfold w e
    split
    · simp [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    · simp only [ENNReal.toReal_zero, zero_mul, norm_zero]; positivity
  have he : referenceWalkVisitWeight p m n hmn x g S =
      ∑' b, (w b).toReal * g (e b) := by
    unfold referenceWalkVisitWeight
    exact tsum_congr fun b => by simp [w,e,apply_ite ENNReal.toReal,ite_mul]
  rw [he]
  refine (push_real w e g hw hs).congr_fun fun y => ?_
  have mono : StrictMonoOn t (Set.Iic k) :=
    strictMonoOn_Iic_of_lt_succ (fun i hi => ht i hi)
  have lo (j) (hj : j ≤ k) : m ≤ t j := hm ▸ mono.monotoneOn (Nat.zero_le k) hj (Nat.zero_le _)
  have eq : (∑' b, if e b = y then w b else 0) =
      marked p x (n-m) k (fun j => t j - m) z y := by
    unfold marked
    refine tsum_congr fun b => ?_
    have hiff : S ⊆ pathArrivalSites m n hmn x b ↔
        ∀ j < k, x + incrementPrefixSum b (t (j+1)-m) = z (j+1) := by
      simp only [S,Finset.image_subset_iff,Finset.mem_range,mem_arr,hta,hza]
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have hl := lo j hj.le
      have hu := mono.monotoneOn (show j+1 ∈ Set.Iic k from hj) (Set.mem_Iic.mpr le_rfl) hj
      have h := ht j hj
      rw [hta] at h hu
      exact ⟨fun hh => hh.2.2,fun hh => ⟨hl.trans_lt h, hu.trans hn,hh⟩⟩
    simp only [e,w,hiff,pathPosition_endpoint m n hmn]
    split_ifs <;> first | rfl | tauto
  have hinc (j) (hj : j < k) : t j - m < t (j+1) - m := by
    have := lo j hj.le
    have := ht j hj
    omega
  have mm := mark_real p x k (fun j => t j - m) z hinc (by simp [hm]) hx (n-m) y (Nat.sub_le_sub_right hn _)
  have hp : ∀ j ∈ Finset.range k, q p (t (j+1) - m - (t j - m)) (z j) (z (j+1)) =
      q p (t (j+1)-t j) (z j) (z (j+1)) := by
    intro j hj
    have := lo j (Finset.mem_range.mp hj).le
    rw [show t (j+1) - m - (t j - m) = t (j+1)-t j by omega]
  have := lo k le_rfl
  rw [Finset.prod_congr rfl hp,show n-m-(t k-m) = n-t k by omega] at mm
  exact congrArg (fun u : ℝ => u * g y) (mm.symm.trans (congrArg ENNReal.toReal eq.symm))

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
