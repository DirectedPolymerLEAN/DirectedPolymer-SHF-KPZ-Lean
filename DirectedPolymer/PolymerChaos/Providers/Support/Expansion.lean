module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.Visits
public import DirectedPolymer.PolymerChaos.Providers.Support.ResultPC4_3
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

variable (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hi : iIndepFun ω P) (hl : ∀ i, IdentDistrib (ω i) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d)

noncomputable abbrev noise (i : ℕ+ × LatticeSite d) (η : Ω) :=
  (normalizedDisorderWeight ν β hExp (ω i η)).val - 1

noncomputable abbrev walkPMF (l : ℕ) : PMF (PathIncrements d l) :=
  ⟨referencePathProbability p, ENNReal.summable.hasSum_iff.mpr (referencePathProbability_total p l)⟩

noncomputable abbrev W (a : PathIncrements d (n-m)) (η : Ω) :=
  unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp (fun i => ω i η)) m n hmn x a

omit [MeasurableSpace Ω] in
theorem W_real (a : PathIncrements d (n-m)) (η : Ω) :
    (W p ν β hExp ω m n hmn x a η).toReal =
      (referencePathProbability p a).toReal * ∏ i ∈ pathArrivalSites m n hmn x a, (1 + noise ν β hExp ω i η) := by
  unfold W unnormalizedPolymerWeight
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pathWeight (normalizedGibbsFactor ν β hExp (fun i => ω i η)) m n hmn x a).property.le]
  congr 1
  change _ = ∏ i ∈ Finset.univ.image (pathArrival m n hmn x a), _
  rw [Finset.prod_image (pathArrival_injective m n hmn x a).injOn]
  simp [pathWeight,noise,normalizedGibbsFactor,pathArrival]

omit [MeasurableSpace Ω] in
theorem W_fin (a : PathIncrements d (n-m)) (η : Ω) :
    W p ν β hExp ω m n hmn x a η ≠ ⊤ :=
  ENNReal.mul_ne_top (ref_ne p a) ENNReal.ofReal_ne_top

omit [MeasurableSpace Ω] in
theorem plane_real (η : Ω) :
    (normalizedPointToPlanePartitionFunction p ν β hExp (fun i => ω i η) m n hmn x).toReal =
    ∑' a : PathIncrements d (n-m), (referencePathProbability p a).toReal *
      ∏ i ∈ pathArrivalSites m n hmn x a, (1 + noise ν β hExp ω i η) := by
  rw [normalized_pointToPlane_eq,pointToPlanePartitionFunction_eq_tsum,
    ENNReal.tsum_toReal_eq (fun a => W_fin p ν β hExp ω m n hmn x a η)]
  exact tsum_congr fun a => W_real p ν β hExp ω m n hmn x a η

include hi hl hσ in
theorem plane_finite : ∀ᵐ η ∂P, normalizedPointToPlanePartitionFunction p ν β hExp
    (fun i => ω i η) m n hmn x < ⊤ := by
  obtain ⟨h,h2,h0,hv⟩ := PC4_3 ν β hExp hσ P ω hi hl
  have ha := randomSet_partitionFunction_chaos P _ h h2 h0 _ hv (walkPMF p (n-m))
    (pathArrivalSites m n hmn x) (n-m) (fun a _ => (arr_card a).le)
  filter_upwards [ha.1] with η hs
  have hs' : Summable (fun a => (W p ν β hExp ω m n hmn x a η).toReal) :=
    hs.congr fun a => (W_real p ν β hExp ω m n hmn x a η).symm
  have he := ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hs'
  simp_rw [ENNReal.ofReal_toReal (W_fin p ν β hExp ω m n hmn x _ η)] at he
  rw [normalized_pointToPlane_eq,pointToPlanePartitionFunction_eq_tsum]
  exact he ▸ ENNReal.ofReal_lt_top

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
