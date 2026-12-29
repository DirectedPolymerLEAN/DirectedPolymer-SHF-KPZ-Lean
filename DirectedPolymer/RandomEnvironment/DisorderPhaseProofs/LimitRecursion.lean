module

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.LimitLaw
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Independence.ZeroOne

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

/-- Only finite subsums are passed through the limit. -/
theorem tsum_mul_limit_le {ι : Type*} (A l : ι → ℝ≥0∞)
    (U : ℕ → ι → ℝ≥0∞) (V : ℕ → ℝ≥0∞) (L : ℝ≥0∞)
    (hA : ∀ i, A i ≠ ∞) (hU : ∀ i, Tendsto (fun k => U k i) atTop (𝓝 (l i)))
    (hV : Tendsto V atTop (𝓝 L)) (hEq : ∀ k, (∑' i, A i * U k i) = V k) :
    (∑' i, A i * l i) ≤ L := by
  apply ENNReal.summable.tsum_le_of_sum_le
  intro s
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum s (fun i _ => ENNReal.Tendsto.const_mul (hU i) (Or.inr (hA i)))) hV
  exact Eventually.of_forall (fun k => (ENNReal.sum_le_tsum s).trans_eq (hEq k))

variable {d : ℕ+} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)

omit mΩ in
theorem lowerLimit_measurable_future (n : ℕ) (y : LatticeSite d) :
    Measurable[⨆ (q : ℕ+ × LatticeSite d) (_ : n < q.1.val),
      MeasurableSpace.comap (ω q) (borel ℝ)]
    (fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift n 0 (fun j => ω j η)) y) := by
  let : MeasurableSpace Ω := ⨆ (q : ℕ+ × LatticeSite d) (_ : n < q.1.val),
    MeasurableSpace.comap (ω q) (borel ℝ)
  apply (lowerLimit_measurable_field p ν β hExp y).comp
  apply Measurable.of_eval
  intro j
  change Measurable (ω (⟨n + j.1.val, lt_of_lt_of_le j.1.property (Nat.le_add_left _ _)⟩, 0 + j.2))
  apply Measurable.of_comap_le
  exact le_iSup_of_le (⟨n + j.1.val, lt_of_lt_of_le j.1.property (Nat.le_add_left _ _)⟩, 0 + j.2)
    (le_iSup_of_le (show n < n + j.1.val from Nat.lt_add_of_pos_right j.1.property) le_rfl)

omit [IsProbabilityMeasure P] in
include hIndep in
theorem past_future_independent (n : ℕ) :
    Indep ((disorderFiltration ω hMeas) n)
      (⨆ (q : ℕ+ × LatticeSite d) (_ : n < q.1.val),
        MeasurableSpace.comap (ω q) (borel ℝ)) P := by
  exact indep_iSup_of_disjoint (fun q => (hMeas q).comap_le) hIndep.iIndep
    (S := {q : ℕ+ × LatticeSite d | q.1.val ≤ n})
    (T := {q : ℕ+ × LatticeSite d | n < q.1.val})
    (Set.disjoint_left.mpr (by intro q hle hlt; exact (Nat.not_lt_of_ge hle) hlt))

include hMeas hIndep hLaw

/-- Fatou inequality obtained without interchanging an infinite sum and a limit. -/
theorem lowerLimit_recursion_le (n : ℕ) (x : LatticeSite d) :
    ∀ᵐ η ∂P, (∑' y : LatticeSite d,
      normalizedPointToPointPartitionFunction p ν β hExp (fun j => ω j η)
        0 n (Nat.zero_le n) x y *
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
        (environmentShift n 0 (fun j => ω j η)) y) ≤
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x := by
  have hs := environmentShift_preserves_iid_law_proof ν P ω hMeas hIndep hLaw n 0
  have hfuture (y : LatticeSite d) :=
    (normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β hExp P
      (fun j η => environmentShift n 0 (fun k => ω k η) j)
      hs.1 hs.2.1 hs.2.2.1 y).2.2.2
  have hcoeff (y : LatticeSite d) :=
    (pointToPoint_first_moment p ν β hExp P ω hMeas hIndep hLaw 0 n (Nat.zero_le n) x y).2.2
  have horig := (normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
    p ν β hExp P ω hMeas hIndep hLaw x).2.2.2
  filter_upwards [ae_all_iff.mpr hfuture, ae_all_iff.mpr hcoeff, horig] with η hU hA hV
  apply tsum_mul_limit_le _ _ _
    (fun k => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (n + k) (Nat.zero_le _) x) _ hA
    (fun y => (hU y).2) (hV.2.comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat n))
  intro k
  have heq (y : LatticeSite d) :=
    (normalizedPartitionFunctions_environmentShift_proof p ν β hExp (fun j => ω j η)
      n 0 0 k (Nat.zero_le k) y 0).2
  simp only [Nat.add_zero, zero_add] at heq
  simp_rw [heq]
  exact (normalized_concatenation p ν β hExp (fun j => ω j η)
    0 n (n+k) (Nat.zero_le _) (Nat.le_add_right n k) x).symm

/-- The mean of the future-limit sum equals the mean of the original limit. -/
theorem lowerLimit_future_sum_setIntegral (n : ℕ) (x : LatticeSite d)
    (s : Set Ω) (hs : MeasurableSet[(disorderFiltration ω hMeas) n] s) :
    (∫⁻ η in s, ∑' y : LatticeSite d,
      normalizedPointToPointPartitionFunction p ν β hExp (fun j => ω j η)
        0 n (Nat.zero_le n) x y *
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
        (environmentShift n 0 (fun j => ω j η)) y ∂P) =
    (∫⁻ η, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x ∂P) *
      ∫⁻ η in s, normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x ∂P := by
  let F := (disorderFiltration ω hMeas) n
  let G : MeasurableSpace Ω := ⨆ (q : ℕ+ × LatticeSite d) (_ : n < q.1.val),
    MeasurableSpace.comap (ω q) (borel ℝ)
  let : MeasurableSpace Ω := mΩ
  have hF : F ≤ mΩ := (disorderFiltration ω hMeas).le n
  have hG : G ≤ mΩ := iSup_le fun q => iSup_le fun _ => (hMeas q).comap_le
  have hFG : Indep F G P := past_future_independent P ω hMeas hIndep n
  let X (y : LatticeSite d) (η : Ω) := normalizedPointToPointPartitionFunction p ν β hExp
    (fun q => ω q η) 0 n (Nat.zero_le n) x y
  let Y (y : LatticeSite d) (η : Ω) := normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (environmentShift n 0 (fun q => ω q η)) y
  let c := ∫⁻ η, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x ∂P
  have hX (y : LatticeSite d) : Measurable[F] (X y) :=
    (partitionFunctions_measurable_past p ν β hExp ω hMeas 0 n (Nat.zero_le n) x).1 y
  have hY (y : LatticeSite d) : Measurable[G] (Y y) :=
    lowerLimit_measurable_future p ν β hExp ω n y
  have hmean (y : LatticeSite d) : (∫⁻ η, Y y η ∂P) = c :=
    ((lowerLimit_identDistrib_shift p ν β hExp P ω hMeas hIndep hLaw n 0 y).trans
      (lowerLimit_identDistrib_sites p ν β hExp P ω hMeas hIndep hLaw y x)).lintegral_eq
  have hs0 := hF s hs
  have hprod (y : LatticeSite d) : (∫⁻ η in s, X y η * Y y η ∂P) =
      c * ∫⁻ η in s, X y η ∂P := by
    rw [← lintegral_indicator hs0]
    simp_rw [Set.indicator_mul_left]
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      hF hG hFG ((hX y).indicator hs) (hY y), hmean y, mul_comm,
      lintegral_indicator hs0]
  calc
    _ = ∑' y, ∫⁻ η in s, X y η * Y y η ∂P :=
      lintegral_tsum (fun y => (((hX y).mono hF le_rfl).mul
        ((hY y).mono hG le_rfl)).aemeasurable.restrict)
    _ = ∑' y, c * ∫⁻ η in s, X y η ∂P := tsum_congr hprod
    _ = c * ∫⁻ η in s, ∑' y, X y η ∂P := by
      rw [ENNReal.tsum_mul_left, lintegral_tsum
        (fun y => ((hX y).mono hF le_rfl).aemeasurable.restrict)]
    _ = _ := rfl

/-- Equality follows from the Fatou inequality and equality of finite expectations. -/
theorem lowerLimit_recursion (n : ℕ) (x : LatticeSite d) :
    (fun η => ∑' y : LatticeSite d,
      normalizedPointToPointPartitionFunction p ν β hExp (fun j => ω j η)
        0 n (Nat.zero_le n) x y *
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
        (environmentShift n 0 (fun j => ω j η)) y) =ᵐ[P]
      (fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) := by
  have hL := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β hExp
    P ω hMeas hIndep hLaw x
  have he := lowerLimit_future_sum_setIntegral p ν β hExp P ω hMeas hIndep hLaw
    n x Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at he
  rw [(pointToPlane_first_moment p ν β hExp P ω hMeas hIndep hLaw
    0 n (Nat.zero_le n) x).2.1, mul_one] at he
  exact ae_eq_of_ae_le_of_lintegral_le
    (lowerLimit_recursion_le p ν β hExp P ω hMeas hIndep hLaw n x)
    ((he.trans_le hL.2.2.1).trans_lt ENNReal.one_lt_top).ne
    hL.1.aemeasurable he.ge

end
end DirectedPolymer.Internal.DisorderPhases
