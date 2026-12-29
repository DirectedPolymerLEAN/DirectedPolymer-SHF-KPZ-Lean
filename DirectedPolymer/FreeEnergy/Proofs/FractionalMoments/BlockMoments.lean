module

public import DirectedPolymer.FreeEnergy.Proofs.FractionalMoments.PowerSums
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FreeEnergy.NormalizedPointToPointPartitionFunctionMomentSum
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.LimitRecursion
public import DirectedPolymer.FiniteVolume.Identities.ZeroDuration

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology

namespace DirectedPolymer.Internal.FreeEnergy
public section

variable {d : ℕ+} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)

include hMeas hIndep hLaw

/-- A future partition function at any site has the original plane moment law. -/
theorem plane_moment_shift (m n : ℕ) (z x : LatticeSite d) (q : ℝ) :
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) z) ^ q ∂P) =
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x) ^ q ∂P := by
  have hs := DisorderPhases.environmentShift_preserves_iid_law_proof
    ν P ω hMeas hIndep hLaw m (z - x)
  have hm : Measurable (fun v : (ℕ+ × LatticeSite d) → ℝ =>
      (normalizedPointToPlanePartitionFunction p ν β hExp v 0 n (Nat.zero_le n) x) ^ q) :=
    ((normalized_partitionFunctions_measurable p ν β hExp
      (fun j (v : (ℕ+ × LatticeSite d) → ℝ) => v j) 0 n (Nat.zero_le n)
      (fun j _ _ => measurable_pi_apply j) x).2).pow_const q
  have hid := (hs.2.2.2.comp hm).lintegral_eq
  change (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (environmentShift m (z - x) (fun j => ω j η)) 0 n (Nat.zero_le n) x) ^ q ∂P) = _ at hid
  have heq (η : Ω) := (DisorderPhases.normalizedPartitionFunctions_environmentShift_proof
    p ν β hExp (fun j => ω j η) m (z - x) 0 n (Nat.zero_le n) x 0).2
  simp only [Nat.add_zero, sub_add_cancel] at heq
  simpa only [heq, Function.comp_apply] using hid

/-- One countable concatenation step for the plane fractional moment.
The endpoint sum is allowed to be infinite. -/
theorem plane_block_moment_le (m n : ℕ) (x : LatticeSite d)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (m + n) (Nat.zero_le _) x) ^ q ∂P) ≤
      normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw x m q hq *
        (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j η) 0 n (Nat.zero_le _) x) ^ q ∂P) := by
  let F := (disorderFiltration ω hMeas) m
  let G : MeasurableSpace Ω := ⨆ (j : ℕ+ × LatticeSite d) (_ : m < j.1.val),
    MeasurableSpace.comap (ω j) (borel ℝ)
  let : MeasurableSpace Ω := mΩ
  have hF : F ≤ mΩ := (disorderFiltration ω hMeas).le m
  have hG : G ≤ mΩ := iSup_le fun j => iSup_le fun _ => (hMeas j).comap_le
  have hFG : Indep F G P := DisorderPhases.past_future_independent P ω hMeas hIndep m
  let X (y : LatticeSite d) (η : Ω) := normalizedPointToPointPartitionFunction p ν β hExp
    (fun j => ω j η) 0 m (Nat.zero_le _) x y
  let Y (y : LatticeSite d) (η : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m (m + n) (Nat.le_add_right m n) y
  have hX (y : LatticeSite d) : Measurable[F] (fun η => (X y η) ^ q) :=
    ((partitionFunctions_measurable_past p ν β hExp ω hMeas 0 m (Nat.zero_le _) x).1 y).pow_const q
  have hY (y : LatticeSite d) : Measurable[G] (fun η => (Y y η) ^ q) := by
    apply Measurable.pow_const
    apply (@normalized_partitionFunctions_measurable d Ω G p ν _ β hExp ω
      m (m + n) (Nat.le_add_right m n) ?_ y).2
    intro j hmj _
    exact Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le hmj le_rfl))
  calc
    _ ≤ ∫⁻ η, ∑' y : LatticeSite d, (X y η) ^ q * (Y y η) ^ q ∂P := by
      apply lintegral_mono
      intro η
      change (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 (m + n) (Nat.zero_le _) x) ^ q ≤ _
      rw [normalized_concatenation p ν β hExp (fun j => ω j η)
        0 m (m + n) (Nat.zero_le _) (Nat.le_add_right m n) x]
      simpa only [ENNReal.mul_rpow_of_nonneg _ _ hq.le] using
        rpow_tsum_le (fun y => X y η * Y y η) q hq hq1
    _ = ∑' y : LatticeSite d, ∫⁻ η, (X y η) ^ q * (Y y η) ^ q ∂P :=
      lintegral_tsum (fun y => (((hX y).mono hF le_rfl).mul
        ((hY y).mono hG le_rfl)).aemeasurable)
    _ = ∑' y : LatticeSite d,
        (∫⁻ η, (X y η) ^ q ∂P) * (∫⁻ η, (Y y η) ^ q ∂P) := by
      apply tsum_congr
      intro y
      exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        hF hG hFG (hX y) (hY y)
    _ = ∑' y : LatticeSite d, (∫⁻ η, (X y η) ^ q ∂P) *
        (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j η) 0 n (Nat.zero_le _) x) ^ q ∂P) := by
      apply tsum_congr
      intro y
      rw [show (∫⁻ η, (Y y η) ^ q ∂P) = _ from
        plane_moment_shift p ν β hExp P ω hMeas hIndep hLaw m n y x q]
    _ = _ := ENNReal.tsum_mul_right

/-- Repeated blocks control the plane fractional moment at every block multiple. -/
theorem plane_block_multiples_moment_le (N k : ℕ) (x : LatticeSite d)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (k * N) (Nat.zero_le _) x) ^ q ∂P) ≤
      (normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw x N q hq) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    have hz (η : Ω) : normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 0 (Nat.zero_le _) x = 1 := by
      rw [normalized_pointToPlane_eq]
      exact zero_duration_pointToPlane p _ 0 x
    simp only [hz, ENNReal.one_rpow, lintegral_one, measure_univ, le_refl]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * N) N, pow_succ']
    exact (plane_block_moment_le p ν β hExp P ω hMeas hIndep hLaw N (k * N) x q hq hq1).trans
      (mul_le_mul' le_rfl ih)

omit hIndep in
/-- The original plane fractional moment is bounded by the endpoint sum. -/
theorem plane_moment_le_endpoint_sum (n : ℕ) (x : LatticeSite d)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le _) x) ^ q ∂P) ≤
      normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw x n q hq := by
  calc
    _ ≤ ∫⁻ η, ∑' y : LatticeSite d, (normalizedPointToPointPartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le _) x y) ^ q ∂P :=
      lintegral_mono (fun η => rpow_tsum_le _ q hq hq1)
    _ = _ := lintegral_tsum (fun y =>
      (((normalized_partitionFunctions_measurable p ν β hExp ω 0 n (Nat.zero_le _)
        (fun j _ _ => hMeas j) x).1 y).pow_const q).aemeasurable)

omit hMeas in
/-- The block bound depends only on the almost-everywhere IID field. -/
theorem plane_block_multiples_moment_le_ae (N k : ℕ) (x : LatticeSite d)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (k * N) (Nat.zero_le _) x) ^ q ∂P) ≤
      (normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw x N q hq) ^ k := by
  obtain ⟨f, hf, hI, hL, heq⟩ := exists_measurable_iid_version P ν ω hLaw hIndep
  have hPlane : (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (k * N) (Nat.zero_le _) x) ^ q ∂P) =
      ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => f j η) 0 (k * N) (Nat.zero_le _) x) ^ q ∂P := by
    apply lintegral_congr_ae
    filter_upwards [heq] with η hη
    rw [funext hη]
  have hA : normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw x N q hq =
      normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P f hL x N q hq := by
    unfold normalizedPointToPointPartitionFunctionMomentSum
    apply tsum_congr
    intro y
    apply lintegral_congr_ae
    filter_upwards [heq] with η hη
    rw [funext hη]
  rw [hPlane, hA]
  exact plane_block_multiples_moment_le p ν β hExp P f hf hI hL N k x q hq hq1

end
end DirectedPolymer.Internal.FreeEnergy
