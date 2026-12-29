module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.FreeEnergy.Proofs.Expected.FinitePrefix
public import DirectedPolymer.RandomEnvironment.Proofs.RealMartingale
import Mathlib.Tactic
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.Compression
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.VisitNormalization

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



open OverlapAndLayerRemoval.Proofs FreeEnergy

variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))

/-- The single-horizon supremum in B1 and B2 with the prescribed null-set convention. -/
noncomputable def visitSup (β : ℝ) (x : LatticeSite d) (k : ℕ+) (N : ℕ)
    (h : (k : ℕ) ≤ N) (f : ℕ+ × LatticeSite d → ℝ) : ℝ :=
  let w := gibbsFactor β f
  if h' : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
    ⨆ y, polymerVisitProbability p w 0 N (Nat.zero_le _) x h'
        ⟨(k : ℕ),Nat.zero_le _,h⟩ y
  else 0

theorem visitSup_bounds (β : ℝ) (x : LatticeSite d) (k : ℕ+) (N : ℕ)
    (h : (k : ℕ) ≤ N) (f : ℕ+ × LatticeSite d → ℝ) :
    visitSup p β x k N h f ∈ Set.Icc (0:ℝ) 1 := by
  unfold visitSup
  dsimp only
  split_ifs with h'
  · have hb := (polymerVisitProbability_normalization_and_bounds p (gibbsFactor β f)
      0 N (Nat.zero_le _) x h' ⟨k,Nat.zero_le _,h⟩).2.2
    exact ⟨(hb x).1.trans (le_ciSup (f := polymerVisitProbability p (gibbsFactor β f)
      0 N (Nat.zero_le _) x h' ⟨k,Nat.zero_le _,h⟩)
      ⟨1,Set.forall_mem_range.mpr fun i => (hb i).2⟩ x), ciSup_le fun i => (hb i).2⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem visitSup_measurable (β : ℝ) (x : LatticeSite d) (k : ℕ+) (N : ℕ)
    (h : (k : ℕ) ≤ N) : Measurable (visitSup p β x k N h) := by
  let w := gibbsFactor (d := d) β
  have hw (j) : Measurable (fun f => (w f j).val) :=
    ((show Measurable (fun f : ℕ+ × LatticeSite d → ℝ => f j) from measurable_pi_apply j).const_mul β).exp
  have hpt (s t : ℕ) (hst : s ≤ t) (y z : LatticeSite d) :
      Measurable (fun f => pointToPointPartitionFunction p (w f) s t hst y z) := by
    unfold pointToPointPartitionFunction
    refine Measurable.tsum fun u => ?_
    split_ifs
    · unfold unnormalizedPolymerWeight
      refine measurable_const.mul (Measurable.ennreal_ofReal ?_)
      dsimp only [pathWeight]
      exact Finset.measurable_prod _ fun _ _ => hw _
    · exact measurable_const
  have hpl (s t : ℕ) (hst : s ≤ t) (y : LatticeSite d) :
      Measurable (fun f => pointToPlanePartitionFunction p (w f) s t hst y) :=
    Measurable.tsum (hpt s t hst y)
  let r := fun y f => ((pointToPointPartitionFunction p (w f) 0 k (Nat.zero_le _) x y *
    pointToPlanePartitionFunction p (w f) k N h y) /
      pointToPlanePartitionFunction p (w f) 0 N (Nat.zero_le _) x).toReal
  have hr (y) : Measurable (r y) :=
    (((hpt 0 k (Nat.zero_le _) x y).mul (hpl k N h y)).div (hpl 0 N (Nat.zero_le _) x)).ennreal_toReal
  have he : visitSup p β x k N h = (fun f =>
      if pointToPlanePartitionFunction p (w f) 0 N (Nat.zero_le _) x ≠ ∞ then
        ⨆ y, r y f else 0) := by
    funext f
    unfold visitSup
    dsimp only [w]
    split_ifs with hf
    · exact iSup_congr fun y => polymerVisitProbability_eq_partition_function_ratio
        p (w f) 0 N (Nat.zero_le _) x hf k (Nat.zero_le _) h y
    · rfl
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun (hpl 0 N (Nat.zero_le _) x) measurable_const).compl
    (Measurable.iSup hr) measurable_const

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)

include hm hi hl in
/-- Removing one normalized layer gives a mixture of shorter partition
functions, with mean one under the original single exponential moment. -/
theorem visit_deleted_mean (x : LatticeSite d) (k : ℕ+) (N : ℕ) (h : (k : ℕ) ≤ N) :
    let U := fun η => pointToPlanePartitionFunction p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp (fun j => ω j η)) k)
      0 N (Nat.zero_le _) x
    (∀ᵐ η ∂P, U η ≠ ∞) ∧ Integrable (fun η => (U η).toReal) P ∧
      (∫ η, (U η).toReal ∂P) = 1 := by
  rcases k with ⟨_|l,hk⟩
  · exact (Nat.not_lt_zero _ hk).elim
  intro U
  let X := fun (e : LatticeSite d) η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω (skipArrival l e j) η) 0 (N-1) (Nat.zero_le _) x
  have hx (e : LatticeSite d) : Measurable (X e) ∧ (∫⁻ η, X e η ∂P) = 1 := by
    have h' := pointToPlane_first_moment p ν β hExp P (fun j => ω (skipArrival l e j))
      (fun j => hm _) (iIndepFun.precomp (skipArrival_injective l e) hi) (fun j => hl _)
      0 (N-1) (Nat.zero_le _) x
    exact ⟨h'.1,h'.2.1⟩
  have hu : U = fun η => ∑' e, p e * X e η := by
    funext η
    unfold U X
    simp_rw [normalized_pointToPlane_eq]
    exact deleted_partition_mixture p _ 0 l N (Nat.zero_le _) h x
  have hUm : Measurable U := hu.symm ▸
    (show Measurable (fun η => ∑' e, p e * X e η) from
      Measurable.tsum fun e => measurable_const.mul (hx e).1)
  have hUe : (∫⁻ η, U η ∂P) = 1 := by
    rw [hu]
    dsimp only
    rw [lintegral_tsum (fun e => (show Measurable (fun η => p e * X e η) from
      measurable_const.mul (hx e).1).aemeasurable)]
    refine Eq.trans (tsum_congr ?_) p.tsum_coe
    intro e
    change (∫⁻ η, p e * X e η ∂P) = p e
    rw [lintegral_const_mul _ (hx e).1,(hx e).2,mul_one]
  have hf := ae_lt_top hUm (hUe ▸ ENNReal.one_ne_top)
  refine ⟨hf.mono fun _ h' => h'.ne, integrable_toReal_of_lintegral_ne_top
    hUm.aemeasurable (by rw [hUe]; exact ENNReal.one_ne_top),?_⟩
  rw [integral_toReal hUm.aemeasurable hf,hUe,ENNReal.toReal_one]

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
