module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.FreeSquare
public import DirectedPolymer.PolynomialChaos.Providers.Support.Group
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

open Finset PolynomialChaos.Proofs

theorem finite_orders {ι : Type*} {ξ : ι → Ω → ℝ} (hi : iIndepFun ξ P)
    (h2 : ∀ i, MemLp (ξ i) 2 P) (h0 : ∀ i, ∫ η, ξ i η ∂P = 0)
    {ψ : Finset ι → ℝ} {X : Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hx : HasPolynomialChaos P ξ ψ X) (hy : ∀ k, HasPolynomialChaos P ξ (slice ψ k) (Y k))
    (N : ℕ) (hz : ∀ A, A.card > N → ψ A = 0) :
    X =ᵐ[P] fun η => ∑ k ∈ range (N+1), Y k η := by
  have hu := fin_exp (mono_mem hi h2) hy (range (N+1))
  refine (HasPolynomialChaos.ae_eq_iff P ξ hi h0 _ _ hx _ _ hu).mpr fun A _ => ?_
  by_cases ha : A.card ≤ N
  · simp [slice,sum_ite_eq,ha]
  simp [slice,hz A (by omega)]

theorem PC6_3 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ i, IdentDistrib (ω i) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let ξ := fun i η => (normalizedDisorderWeight ν β hExp (ω i η)).val - 1
  let σSq := (normalizedDisorderWeightVariance ν β hExp).toReal
  let Z := fun x η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun i => ω i η) m n hmn x
  let u := fun r => (referenceWalkCollisionProbability p r).toReal
  let b := fun (k t : ℕ) => ∑ r ∈ Finset.range (t + 1),
    renewalKernelConvolution (fun _ j => u (j : ℕ)) k 0 r (Nat.zero_le r)
  let ψ := referenceWalkVisitWeight p m n hmn x (fun _ => 1)
  let ψk := fun (k : ℕ) (A : Finset (ℕ+ × LatticeSite d)) =>
    if A.card = k then ψ A else 0
  ∃ Y : ℕ → Ω → ℝ,
    (∀ k, HasPolynomialChaos P ξ (ψk k) (Y k)) ∧
    ((fun η => (Z x η).toReal) =ᵐ[P] fun η => ∑ k ∈ Finset.range (n - m + 1), Y k η) ∧
    (∀ k, HasSum (fun A => (ψk k A) ^ 2) (b k (n - m)) ∧
      (∫ η, Y k η ^ 2 ∂P) = σSq ^ k * b k (n - m)) ∧
    ∀ K : ℕ, (∫ η, ((Z x η).toReal - ∑ k ∈ Finset.range (K + 1), Y k η) ^ 2 ∂P) =
      ∑ k ∈ Finset.Ioc K (n - m), σSq ^ k * b k (n - m)
) := by
  intro d Ω mΩ p ν hν β hExp hσ P hp ω hi hl m n hmn x ξ v Z u b ψ ψk
  obtain ⟨hi',h2,h0,hv⟩ := PC4_3 ν β hExp hσ P ω hi hl
  obtain ⟨_,hx,hz,_⟩ := PC4_4 p ν β hExp hσ P ω hi hl m n hmn x
  obtain ⟨Y,hy,_,_,_,h2Y,ht,_⟩ := HasPolynomialChaos.exists_homogeneous P ξ hi' h0 ψ _ hx
  have e (k) : (∫ η, Y k η ^ 2 ∂P) = v ^ k * b k (n-m) := by
    refine (h2Y k).unique (((free_sq p m n hmn x k).mul_left (v ^ k)).congr_fun fun A => ?_)
    change (if A.card = k then ψ A else 0)^2 * (∏ i ∈ A, ∫ η, ξ i η ^ 2 ∂P) =
      v ^ k * (if A.card = k then ψ A else 0)^2
    have hv' (i) : ∫ η, ξ i η ^ 2 ∂P = v := hv i
    by_cases ha : A.card = k <;> simp [ha,hv',prod_const,mul_comm]
  refine ⟨Y,hy,finite_orders hi' h2 h0 hx hy _ hz,fun k => ⟨free_sq p m n hmn x k,e k⟩,?_⟩
  intro K
  rw [← (ht K).tsum_eq,tsum_eq_sum (s := Ioc K (n-m))]
  · exact sum_congr rfl fun k hk => by rw [ite_eq_left (mem_Ioc.mp hk).1,e]
  · intro k hk
    split
    · rename_i h
      have hl : n-m < k := by simp only [mem_Ioc] at hk; omega
      rw [e]
      have hz' : gapSum p k (n-m) = 0 := by
        rw [gap_order,powersetCard_eq_empty.mpr (by simp; omega),sum_empty]
      exact mul_eq_zero_of_right _ hz'
    · rfl

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
