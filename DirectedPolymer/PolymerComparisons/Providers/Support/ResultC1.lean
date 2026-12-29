module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.RatioJensen
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultB1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem C1 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hMeas : ∀ j, Measurable (ω j)) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
  (hint : Integrable f (normalizedPointToPlanePartitionFunctionLaw p ν β hExp (N - m))),
  let W := fun n : ℕ => fun ζ => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x).toReal
  let R := fun ζ => W N ζ / W m ζ
  Integrable (f ∘ R) P ∧
    ∀ᵐ ζ ∂P, (P[f ∘ R | disorderFiltration ω hMeas m]) ζ ≤
      ∫ w, f w ∂normalizedPointToPlanePartitionFunctionLaw p ν β hExp (N - m)
) := by
  intro d p ν hν β e Ω mΩ P hP ω hi hl hm x m N hmN f hf hint W R
  let F := (disorderFiltration ω hm) m
  let G := ⨆ (j : ℕ+ × LatticeSite d) (_ : m < j.1.val),
    MeasurableSpace.comap (ω j) (borel ℝ)
  let : MeasurableSpace Ω := mΩ
  have hF : F ≤ mΩ := (disorderFiltration ω hm).le m
  have hG : G ≤ mΩ := iSup_le fun j => iSup_le fun _ => (hm j).comap_le
  have hFG : Indep F G P := DisorderPhases.past_future_independent P ω hm hi m
  let A (n : ℕ) (η : Ω) := normalizedPointToPlanePartitionFunction p ν β e
    (fun j => ω j η) 0 n (Nat.zero_le n) x
  let X (z : LatticeSite d) (η : Ω) := normalizedPointToPointPartitionFunction p ν β e
    (fun j => ω j η) 0 m (Nat.zero_le m) x z
  let Z (z : LatticeSite d) (η : Ω) := normalizedPointToPlanePartitionFunction p ν β e
    (fun j => ω j η) m N hmN z
  let q := fun z η => X z η / A m η
  let Y := fun z η => (Z z η).toReal
  have hfin (n : ℕ) : ∀ᵐ η ∂P, A n η ≠ ∞ :=
    (pointToPlane_first_moment p ν β e P ω hm hi hl 0 n (Nat.zero_le n) x).2.2
  have hp (n : ℕ) (η : Ω) : A n η ≠ 0 := by
    dsimp only [A]
    rw [normalized_pointToPlane_eq]
    exact (pointToPlanePartitionFunction_pos _ _ _ _ _ _).ne'
  have hq (z : LatticeSite d) : Measurable[F] (q z) := by
    have h := partitionFunctions_measurable_past p ν β e ω hm 0 m (Nat.zero_le m) x
    simp only [q, div_eq_mul_inv]
    exact (h.1 z).mul h.2.inv
  have h1 : ∀ᵐ η ∂P, (∑' z, q z η) = 1 := by
    filter_upwards [hfin m] with η hη
    simp only [q, div_eq_mul_inv, ENNReal.tsum_mul_right]
    exact ENNReal.div_self (hp m η) hη
  have hY (z : LatticeSite d) : Measurable[G] (Y z) := by
    have hz : Measurable[G] (Z z) := by
      apply (@normalized_partitionFunctions_measurable d Ω G p ν _ β e ω m N hmN ?_ z).2
      intro j hj _
      exact Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
    exact hz.ennreal_toReal
  have hlaw (z : LatticeSite d) := B1 p ν β e P ω hi hl m N hmN z
  have hr : ∀ᵐ η ∂P, 0 < R η := by
    filter_upwards [hfin m,hfin N] with η hm' hN'
    exact div_pos (ENNReal.toReal_pos (hp N η) hN') (ENNReal.toReal_pos (hp m η) hm')
  have hR : ∀ᵐ η ∂P, HasSum (fun z => (q z η).toReal * Y z η) (R η) := by
    filter_upwards [hfin N] with η hη
    have he : A N η = ∑' z, X z η * Z z η :=
      normalized_concatenation p ν β e (fun j => ω j η) 0 m N (Nat.zero_le m) hmN x
    change HasSum _ ((A N η).toReal / (A m η).toReal)
    rw [he]
    have hs := ratio_sum_toReal (q := fun z => X z η * Z z η) (he.symm.trans_ne hη)
    refine (hs.div_const (A m η).toReal).congr_fun fun z => ?_
    simp only [q, Y, ENNReal.toReal_div, ENNReal.toReal_mul, div_mul_eq_mul_div]
  exact ratio_conditional_jensen hF hG hFG hq h1 hY (fun z => (hlaw z).1)
    (hlaw x).2.2.1 (hlaw x).2.2.2.1 hr hR hf hint

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
