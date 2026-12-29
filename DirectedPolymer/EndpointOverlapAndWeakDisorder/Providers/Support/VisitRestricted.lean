module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitPartition
import Mathlib.Tactic
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Ratio

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



open PredictiveOverlapAndSecondMoments OverlapAndLayerRemoval.Proofs

variable {d : ℕ+} {Ω : Type u} [mΩ : MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (ω j))
  (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)

/-- The product of the normalized masses before and after the imposed visit. -/
noncomputable def visitMass (k : ℕ+) (N : ℕ) (h : (k : ℕ) ≤ N)
    (y : LatticeSite d) (η : Ω) : ℝ≥0∞ :=
  normalizedPointToPointPartitionFunction p ν β hExp (fun j => ω j η) 0 k (Nat.zero_le _) x y *
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) k N h y

theorem visitMass_measurable (k : ℕ+) (N : ℕ) (h : (k : ℕ) ≤ N) (y : LatticeSite d) :
    Measurable[(disorderFiltration ω hm) N] (visitMass p ν β hExp ω x k N h y) := by
  have hp := (partitionFunctions_measurable_past p ν β hExp ω hm 0 k (Nat.zero_le _) x).1 y
  exact (hp.mono ((disorderFiltration ω hm).mono h) le_rfl).mul
    (partitionFunctions_measurable_past p ν β hExp ω hm k N h y).2

omit mΩ in
theorem visitMass_le (k : ℕ+) (N : ℕ) (h : (k : ℕ) ≤ N) (y : LatticeSite d) (η : Ω) :
    visitMass p ν β hExp ω x k N h y η ≤
      normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) 0 N (Nat.zero_le _) x := by
  rw [normalized_concatenation p ν β hExp (fun j => ω j η) 0 k N (Nat.zero_le _) h x]
  exact ENNReal.le_tsum (f := fun z => visitMass p ν β hExp ω x k N h z η) y

omit mΩ in
theorem visitMass_sup (k : ℕ+) (N : ℕ) (h : (k : ℕ) ≤ N) (η : Ω)
    (hf : normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 N (Nat.zero_le _) x ≠ ∞) :
    (⨆ y, (visitMass p ν β hExp ω x k N h y η).toReal) =
      (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
        0 N (Nat.zero_le _) x).toReal * visitSup p β x k N h (fun j => ω j η) := by
  let f := fun j => ω j η
  have hp := WposFinite p ν β hExp f 0 N (Nat.zero_le _) x
  have hr := hp.2.mp hf
  have hn := hf
  rw [normalized_pointToPlane_eq] at hn
  have hw := ENNReal.toReal_pos hp.1.ne' hf
  unfold visitSup
  dsimp only
  rw [dite_eq_left hr,Real.mul_iSup_of_nonneg hw.le]
  apply iSup_congr
  intro y
  rw [visit_normalization p ν β hExp f 0 N (Nat.zero_le _) x hr hn]
  rw [polymerVisitProbability_eq_partition_function_ratio p _ 0 N (Nat.zero_le _) x hn
    k (Nat.zero_le _) h y, ← normalized_pointToPlane_eq, ← normalized_pointToPoint_eq,
    ← normalized_pointToPlane_eq, ENNReal.toReal_div, mul_div_cancel₀ _ hw.ne']
  rfl

include hi hl in
set_option maxHeartbeats 850000 in
/-- Adapt the library's point-to-plane martingale argument. Concatenate
only the segment after the visit, keeping the initial point-to-point
factor throughout the integration over the future. -/
theorem visitMass_cond (k : ℕ+) (i n : ℕ) (hki : (k : ℕ) ≤ i) (hin : i ≤ n)
    (y : LatticeSite d) :
    condLExp ((disorderFiltration ω hm) i) P
      (visitMass p ν β hExp ω x k n (hki.trans hin) y) =ᵐ[P]
      visitMass p ν β hExp ω x k i hki y := by
  let F := (disorderFiltration ω hm) i
  let G : MeasurableSpace Ω := ⨆ (q : ℕ+ × LatticeSite d) (_ : i < q.1.val),
    MeasurableSpace.comap (ω q) (borel ℝ)
  let : MeasurableSpace Ω := mΩ
  have hF : F ≤ mΩ := (disorderFiltration ω hm).le i
  have hG : G ≤ mΩ := iSup_le fun q => iSup_le fun _ => (hm q).comap_le
  have hFG : Indep F G P := by
    exact indep_iSup_of_disjoint (fun q : ℕ+ × LatticeSite d => (hm q).comap_le) hi.iIndep
      (S := {q : ℕ+ × LatticeSite d | q.1.val ≤ i}) (T := {q | i < q.1.val})
      (Set.disjoint_left.mpr (fun _ hle hlt => (Nat.not_lt_of_ge hle) hlt))
  let A (η : Ω) := normalizedPointToPointPartitionFunction p ν β hExp
    (fun j => ω j η) 0 k (Nat.zero_le _) x y
  let X (z : LatticeSite d) (η : Ω) := A η * normalizedPointToPointPartitionFunction p ν β hExp
    (fun j => ω j η) k i hki y z
  let Y (z : LatticeSite d) (η : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) i n hin z
  have hA : Measurable[F] A :=
    ((partitionFunctions_measurable_past p ν β hExp ω hm 0 k (Nat.zero_le _) x).1 y).mono
      ((disorderFiltration ω hm).mono hki) le_rfl
  have hX (z) : Measurable[F] (X z) :=
    hA.mul ((partitionFunctions_measurable_past p ν β hExp ω hm k i hki y).1 z)
  have hY (z) : Measurable[G] (Y z) := by
    apply (@normalized_partitionFunctions_measurable d Ω G p ν _ β hExp ω i n hin ?_ z).2
    intro q hiq _
    exact Measurable.of_comap_le (le_iSup_of_le q (le_iSup_of_le hiq le_rfl))
  refine (ae_eq_condLExp hF P _ (visitMass_measurable p ν β hExp ω hm x k i hki y) ?_).symm
  intro s hs
  have hs0 : MeasurableSet s := hF s hs
  have hprod (z : LatticeSite d) : (∫⁻ η in s, X z η * Y z η ∂P) = ∫⁻ η in s, X z η ∂P := by
    rw [← lintegral_indicator hs0, ← lintegral_indicator hs0]
    simp_rw [Set.indicator_mul_left]
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      hF hG hFG ((hX z).indicator hs) (hY z)]
    rw [(pointToPlane_first_moment p ν β hExp P ω hm hi hl i n hin z).2.1, mul_one,
      lintegral_indicator hs0]
  symm
  calc
    _ = ∫⁻ η in s, ∑' z, X z η * Y z η ∂P := by
      apply lintegral_congr
      intro η
      unfold visitMass
      rw [normalized_concatenation p ν β hExp (fun j => ω j η) k i n hki hin y,
        ← ENNReal.tsum_mul_left]
      exact tsum_congr fun z => (mul_assoc (A η) _ (Y z η)).symm
    _ = ∑' z, ∫⁻ η in s, X z η * Y z η ∂P :=
      lintegral_tsum (μ := P.restrict s) (fun z => (((hX z).mono hF le_rfl).mul
        ((hY z).mono hG le_rfl)).aemeasurable.restrict)
    _ = ∑' z, ∫⁻ η in s, X z η ∂P := tsum_congr hprod
    _ = ∫⁻ η in s, ∑' z, X z η ∂P :=
      (lintegral_tsum (μ := P.restrict s) (fun z => ((hX z).mono hF le_rfl).aemeasurable.restrict)).symm
    _ = _ := by
      apply lintegral_congr
      intro η
      unfold X
      rw [ENNReal.tsum_mul_left]
      rfl

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
