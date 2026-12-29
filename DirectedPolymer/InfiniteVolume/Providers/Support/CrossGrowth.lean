module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.CrossStep
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.PairPast
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open OverlapAndDowncrossing.Proofs

/- Adapt PairPast to the count after the cutoff, retaining the same one-step drift. -/
variable {d : ℕ+} {Ω : Type u} [m : MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun r : ℝ => Real.exp (β*r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (r : ℕ)

theorem weightedLateMeetings_past (n : ℕ) :
    Measurable[(disorderFiltration ω hm) n] (fun z =>
      weightedLateMeetings p (normalizedGibbsFactor ν β e (fun q => ω q z)) x r n) := by
  have h := past_weight p ν β e ω hm x n
  let := (disorderFiltration ω hm) n
  unfold weightedLateMeetings
  apply Measurable.tsum
  intro s
  apply Measurable.tsum
  intro t
  exact ((h s).mul (h t)).mul measurable_const

include hi hl in
theorem weightedLateMeetings_growth (n : ℕ) (A : Set Ω)
    (ha : MeasurableSet[(disorderFiltration ω hm) n] A) :
    let H := fun k z => weightedLateMeetings p (normalizedGibbsFactor ν β e (fun q => ω q z)) x r k
    (∫⁻ z in A, H n z ∂P) ≤ ∫⁻ z in A, H (n+1) z ∂P := by
  intro H
  let F := (disorderFiltration ω hm) n
  let G : MeasurableSpace Ω := ⨆ (j : ℕ+ × LatticeSite d) (_ : n < j.1.val),
    MeasurableSpace.comap (ω j) (borel ℝ)
  let : MeasurableSpace Ω := m
  have hF : F ≤ m := (disorderFiltration ω hm).le n
  have hG : G ≤ m := iSup_le fun j => iSup_le fun _ => (hm j).comap_le
  have hFG : Indep F G P := by
    exact indep_iSup_of_disjoint (fun j : ℕ+ × LatticeSite d => (hm j).comap_le) hi.iIndep
      (S := {j : ℕ+ × LatticeSite d | j.1.val ≤ n})
      (T := {j : ℕ+ × LatticeSite d | n < j.1.val})
      (Set.disjoint_left.mpr fun _ hle hlt => (Nat.not_lt_of_ge hle) hlt)
  let w := fun z => normalizedGibbsFactor ν β e (fun j => ω j z)
  let U := PathIncrements d n
  let Z (s : U) (z : Ω) := incrementPolymerWeight p (w z) 0 x s
  let endPos (s : U) := x + ∑ i, s i
  let V (s : U) (z : Ω) := normalizedPointToPlanePartitionFunction p ν β e
    (fun j => ω j z) n (n+1) (Nat.le_succ _) (endPos s)
  have hv (s : U) : Measurable[G] (V s) := by
    refine (@normalized_partitionFunctions_measurable d Ω G p ν _ β e ω n (n+1)
      (Nat.le_succ _) ?_ (endPos s)).2
    intro j hj _
    exact Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  let X (b : U × U) (z : Ω) := Z b.1 z * Z b.2 z * lateMeetings r n b.1 b.2
  let Y (b : U × U) (z : Ω) := V b.1 z * V b.2 z
  have hx (b) : Measurable[F] (X b) :=
    ((past_weight p ν β e ω hm x n b.1).mul (past_weight p ν β e ω hm x n b.2)).mul measurable_const
  have hy (b) : Measurable[G] (Y b) := (hv b.1).mul (hv b.2)
  have hprod (b) : (∫⁻ z in A, X b z ∂P) ≤ ∫⁻ z in A, X b z * Y b z ∂P := by
    have h1 : 1 ≤ ∫⁻ z, Y b z ∂P := by
      unfold Y V
      rw [normalizedPointToPlane_mixed_second_moment p ν β e P ω hi hl n (endPos b.1) (endPos b.2) 1 1]
      exact le_add_right le_rfl
    rw [← lintegral_indicator (hF A ha), ← lintegral_indicator (hF A ha)]
    simp_rw [Set.indicator_mul_left]
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      hF hG hFG ((hx b).indicator ha) (hy b)]
    exact le_mul_of_one_le_right' h1
  have hn (z) : H n z = ∑' b, X b z := by
    rw [ENNReal.tsum_prod']
    rfl
  simp_rw [hn]
  rw [lintegral_tsum fun b => ((hx b).mono hF le_rfl).aemeasurable.restrict]
  refine (ENNReal.tsum_le_tsum hprod).trans ?_
  rw [← lintegral_tsum (μ := P.restrict A) (f := fun b z => X b z * Y b z)
    (fun b => (((hx b).mono hF le_rfl).mul ((hy b).mono hG le_rfl)).aemeasurable.restrict)]
  apply lintegral_mono
  intro z
  change (∑' i, X i z * Y i z) ≤ H (n+1) z
  rw [ENNReal.tsum_prod']
  simp only [Y,V,normalized_pointToPlane_eq]
  exact weightedLateMeetings_step p (w z) x r n

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
