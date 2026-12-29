module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.Expansion
public import DirectedPolymer.PolymerChaos.Providers.Support.ResultPC4_2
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

theorem prob_visit (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    referenceWalkVisitWeight p m n hmn x (fun _ => 1) =
      fun A => ∑' a, if A ⊆ pathArrivalSites m n hmn x a then (walkPMF p (n-m) a).toReal else 0 := by
  funext A
  simp only [referenceWalkVisitWeight,mul_one]
  rfl

theorem visit_order (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (k : ℕ) (a : ℕ → ℕ+ × LatticeSite d) (t : ℕ → ℕ) (z : ℕ → LatticeSite d)
    (hm : t 0 = m) (hx : z 0 = x) (hta : ∀ j, t (j+1) = (a j).1.val)
    (hza : ∀ j, z (j+1) = (a j).2)
    (ht : ∀ j < k, t j < t (j+1)) (hn : t k ≤ n) :
    referenceWalkVisitWeight p m n hmn x (fun _ => 1) ((Finset.range k).image a) =
      ∏ j ∈ Finset.range k, q p (t (j+1)-t j) (z j) (z (j+1)) := by
  have hg : Summable (fun y => (referenceWalkTransitionProbability p m n hmn x y).toReal * |(1:ℝ)|) := by
    refine (row p (n-m) x).summable.congr fun y => ?_
    rw [trans_time p m n hmn x y, abs_one, mul_one]
  have hs := visit_push hg k a t z hm hx hta hza ht hn
  rw [← hs.tsum_eq]
  simp only [mul_one,tsum_mul_left,(row p _ _).tsum_eq]

theorem PC4_4 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ i, IdentDistrib (ω i) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let ξ := fun i η => (normalizedDisorderWeight ν β hExp (ω i η)).val - 1
  let Z := fun x η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun i => ω i η) m n hmn x
  let ψ := referenceWalkVisitWeight p m n hmn x (fun _ => 1)
  (∀ᵐ η ∂P, Z x η < ⊤) ∧
  HasPolynomialChaos P ξ ψ (fun η => (Z x η).toReal) ∧
  (∀ A : Finset (ℕ+ × LatticeSite d), A.card > n - m → ψ A = 0) ∧
  (∀ (k : ℕ) (a : ℕ → ℕ+ × LatticeSite d),
    let t := fun j : ℕ => if j = 0 then m else (a (j - 1)).1.val
    let z := fun j : ℕ => if j = 0 then x else (a (j - 1)).2
    (∀ j < k, t j < t (j + 1)) → t k ≤ n →
    ψ ((Finset.range k).image a) =
      ∏ j ∈ Finset.range k, (referenceWalkTransitionProbability p 0 (t (j + 1) - t j)
        (Nat.zero_le _) (z j) (z (j + 1))).toReal)
) := by
  intro d Ω mΩ p ν hν β hExp hσ P hp ω hi hl m n hmn x ξ Z ψ
  obtain ⟨h,h2,h0,hv⟩ := PC4_3 ν β hExp hσ P ω hi hl
  have ha := randomSet_partitionFunction_chaos P _ h h2 h0 _ hv (walkPMF p (n-m))
    (pathArrivalSites m n hmn x) (n-m) (fun a _ => (arr_card a).le)
  refine ⟨plane_finite p ν β hExp hσ P ω hi hl m n hmn x,?_,?_,?_⟩
  · dsimp only [Z,ψ]
    simp_rw [plane_real,prob_visit]
    exact ha.2.1
  · intro A hA
    have hn (a) : ¬ A ⊆ pathArrivalSites m n hmn x a := fun h =>
      hA.not_ge (arr_card a ▸ Finset.card_le_card h)
    simp [ψ,referenceWalkVisitWeight,hn]
  · intro k a t z ht hn
    exact visit_order p m n hmn x k a t z rfl rfl (fun j => by simp [t]) (fun j => by simp [z]) ht hn

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
