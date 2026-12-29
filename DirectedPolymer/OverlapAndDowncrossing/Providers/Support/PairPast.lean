module
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.PairStep
import Mathlib.Tactic
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
public section

variable {d : ℕ+} {Ω : Type u} [m : MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun r : ℝ => Real.exp (β*r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (f : ℕ → ℝ≥0∞)

theorem past_weight (n : ℕ) (s : PathIncrements d n) :
    Measurable[(disorderFiltration ω hm) n] (fun z =>
      incrementPolymerWeight p (normalizedGibbsFactor ν β e (fun q => ω q z)) 0 x s) := by
  let F := (disorderFiltration ω hm) n
  simp_rw [← unnormalizedPolymerWeight_eq_incrementPolymerWeight p _ 0 n (Nat.zero_le n)]
  exact measurable_const.mul (@normalized_pathWeight_measurable d Ω F ν _ β e ω 0 n
    (Nat.zero_le _) (fun j _ hj => @coordinate_measurable_past d Ω m ω hm n j hj) x s)

theorem pair_past (n : ℕ) :
    Measurable[(disorderFiltration ω hm) n] (fun z =>
      pairSum p (normalizedGibbsFactor ν β e (fun q => ω q z)) x f n) := by
  have h := past_weight p ν β e ω hm x n
  let := (disorderFiltration ω hm) n
  unfold pairSum
  apply Measurable.tsum
  intro s
  apply Measurable.tsum
  intro t
  exact ((h s).mul (h t)).mul measurable_const

include hi hl in
theorem pair_growth (hf : Monotone f) (n : ℕ) (A : Set Ω)
    (ha : MeasurableSet[(disorderFiltration ω hm) n] A) :
    let H := fun k z => pairSum p (normalizedGibbsFactor ν β e (fun q => ω q z)) x f k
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
  let X (b : U × U) (z : Ω) := Z b.1 z * Z b.2 z * f (pathCollisionLocalTime n b.1 b.2)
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
  exact pair_step p (w z) x f hf n

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
