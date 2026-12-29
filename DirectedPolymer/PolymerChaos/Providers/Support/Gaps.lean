module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.BasicRenewalEstimates.ConvolutionTotals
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
noncomputable abbrev chain (K : ℕ → ℕ → ℝ) (k m j : ℕ) : ℝ :=
  if h : m ≤ j then renewalKernelConvolution (fun s r => K s (s + (r : ℕ))) k m j h else 0

noncomputable abbrev block (K : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (k m n : ℕ) :=
  ∑ j ∈ Icc m n, chain K k m j * g j

theorem chain_step (K : ℕ → ℕ → ℝ) (k m n j : ℕ) (h : j ∈ Icc m n) :
    chain K (k+1) m j = ∑ r ∈ Icc (m+1) n, K m r * chain K k r j := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  rw [chain,dite_eq_left hl,renewalKernelConvolution]
  rw [← sum_subset (s₁:=Icc (m+1) j) (s₂:=Icc (m+1) n)
    (Icc_subset_Icc le_rfl hu) (fun r hr hn => ?_)]
  · refine sum_bij (fun i _ => m+(i.val+1)) (fun i _ => mem_Icc.mpr ⟨by omega,by omega⟩)
      (fun i _ l _ h => Fin.ext (by omega)) ?_ ?_
    · intro r hr
      obtain ⟨_,_⟩ := mem_Icc.mp hr
      exact ⟨⟨r-m-1,by omega⟩,mem_univ _,by simp only; omega⟩
    · intro i _
      rw [chain,dite_eq_left (by omega)]
      rfl
  · simp only [mem_Icc] at hr hn
    simp [chain, show ¬ r ≤ j by omega]

theorem block_step (K : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (k m n : ℕ) :
    block K g (k+1) m n = ∑ r ∈ Icc (m+1) n, K m r * block K g k r n := by
  unfold block
  calc
    _ = ∑ j ∈ Icc m n, ∑ r ∈ Icc (m+1) n, K m r * chain K k r j * g j := by
      exact sum_congr rfl fun j hj => by rw [chain_step K k m n j hj,sum_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      simp only [mul_assoc,mul_sum]
      have h := mem_Icc.mp hr
      symm
      refine sum_subset (Icc_subset_Icc (by omega) le_rfl) fun j hj hn => ?_
      simp only [mem_Icc] at hj hn
      simp [chain,show ¬ r ≤ j by omega]

theorem block_fin (K : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (k m n : ℕ) (h : m ≤ n) :
    block K g k m n = ∑ j : Fin (n-m+1),
      renewalKernelConvolution (fun s r => K s (s+(r:ℕ))) k m (m+j.val)
        (Nat.le_add_right _ _) * g (m+j.val) := by
  symm
  refine sum_bij (fun i _ => m+i.val) (fun i _ => mem_Icc.mpr ⟨by omega,by omega⟩)
    (fun i _ j _ h => Fin.ext (by omega)) ?_ ?_
  · intro r hr
    obtain ⟨_,_⟩ := mem_Icc.mp hr
    exact ⟨⟨r-m,by omega⟩,mem_univ _,by simp only; omega⟩
  · intro i _
    rw [chain,dite_eq_left (by omega)]

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
