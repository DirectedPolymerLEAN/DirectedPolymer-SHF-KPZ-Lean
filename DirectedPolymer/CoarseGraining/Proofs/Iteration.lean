module

public import DirectedPolymer.CoarseGraining.Proofs.FreshBlock
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CoarseGraining.Proofs
public section

theorem fractional_moment_bound_of_coarse_graining : (
∀ {d : ℕ+} {ι : Type u} [Countable ι]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (n : ℕ+) (θ q : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
  (hq : 0 < q)
  (cell : LatticeSite d → ι)
  (g : ι → ((ℕ+ × LatticeSite d) → ℝ) → ℝ)
  (hMeas : ∀ i, Measurable (g i))
  (hPos : ∀ i η, 0 < g i η)
  (C : ι → ℝ) (hC : ∀ i, 0 < C i)
  (a : ι → ι → ℝ≥0∞),
  let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  (∀ i, (∫⁻ η, (ENNReal.ofReal (g i η)) ^ (-θ / (1 - θ)) ∂P) ≤
    ENNReal.ofReal (C i)) →
  (∀ x : LatticeSite d, ∀ j : ι,
    (∫⁻ η, ENNReal.ofReal (g (cell x) η) *
      (∑' y : {y : LatticeSite d // cell y = j},
        normalizedPointToPointPartitionFunction p ν β hExp η
          0 n.val (Nat.zero_le _) x y.val) ∂P) ≤ a (cell x) j) →
  (∀ i, (ENNReal.ofReal (C i)) ^ (1 - θ) *
    (∑' j, (a i j) ^ θ) ≤ ENNReal.ofReal q) →
  ∀ (x : LatticeSite d) (k : ℕ+),
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp η
      0 (k.val * n.val) (Nat.zero_le _) x) ^ θ ∂P) ≤ (ENNReal.ofReal q) ^ k.val
) := by
  intro d ι _ p ν _ β hExp n θ q hθ hθ1 hq cell g hMeas hPos C hC a P hc ha hr x k
  let S := LatticeSite d
  let Ω := (ℕ+ × LatticeSite d) → ℝ
  let W (z y : S) (η : Ω) := normalizedPointToPointPartitionFunction p ν β hExp η
    0 n.val (Nat.zero_le _) z y
  let X (m : ℕ) (η : Ω) (z : S) := normalizedPointToPointPartitionFunction p ν β hExp η
    0 m (Nat.zero_le _) x z
  let F (b : S → ℝ≥0∞) : ℝ≥0∞ := ∑' i, (∑' z : {z // cell z = i}, b z.val) ^ θ
  let f (v : (S → ℝ≥0∞) × Ω) := F (fun y => ∑' z, v.1 z * W z y v.2)
  have hW (z y : S) : Measurable (W z y) :=
    (normalized_partitionFunctions_measurable p ν β hExp
      (fun j (η : Ω) => η j) 0 n.val (Nat.zero_le _) (fun j _ _ => measurable_pi_apply j) z).1 y
  have hF : Measurable F :=
    Measurable.tsum fun i => (Measurable.tsum fun z : {z // cell z = i} =>
      measurable_pi_apply z.val).pow_const θ
  have hf : Measurable f := by
    change Measurable (F ∘ (fun v : (S → ℝ≥0∞) × Ω => fun y => ∑' z, v.1 z * W z y v.2))
    apply hF.comp
    apply measurable_pi_iff.mpr
    intro y
    exact Measurable.tsum fun z =>
      ((measurable_pi_apply z).comp measurable_fst).mul ((hW z y).comp measurable_snd)
  have hb (b : S → ℝ≥0∞) : (∫⁻ η, f (b, η) ∂P) ≤ F b * ENNReal.ofReal q :=
    cell_sum_step P θ hθ hθ1 cell b W hW g hMeas hPos
      (fun i => ENNReal.ofReal (C i)) a (ENNReal.ofReal q) hc ha hr
  have step (m : ℕ) : (∫⁻ η, F (X (m + n.val) η) ∂P) ≤
      (∫⁻ η, F (X m η) ∂P) * ENNReal.ofReal q := by
    obtain ⟨hX, hT, hi, ht⟩ := past_endpoints_future_field p ν β hExp m x
    have he (η : Ω) : X (m + n.val) η =
        fun y => ∑' z, X m η z * W z y (environmentShift m 0 η) :=
      funext fun y => split_at_block p ν β hExp m n.val x y η
    simp_rw [he]
    exact fresh_block P (X m) (environmentShift m 0) hX hT hi ht f hf F hF
      (ENNReal.ofReal q) hb
  have base (η : Ω) : F (X 0 η) ≤ 1 := by
    calc
      _ ≤ ∑' i, ∑' z : {z // cell z = i}, X 0 η z.val ^ θ :=
        ENNReal.tsum_le_tsum fun i => FreeEnergy.rpow_tsum_le
          (fun z : {z // cell z = i} => X 0 η z.val) θ hθ hθ1.le
      _ = ∑' z, X 0 η z ^ θ := ENNReal.tsum_fiberwise (fun z => X 0 η z ^ θ) cell
      _ = 1 := by
        rw [tsum_eq_single x]
        · simp only [X, normalized_pointToPoint_eq, zero_duration_pointToPoint,
            ite_true, ENNReal.one_rpow]
        · intro z hz
          simp only [X, normalized_pointToPoint_eq, zero_duration_pointToPoint,
            ite_eq_right (Ne.symm hz), ENNReal.zero_rpow_of_pos hθ]
  have bound (r : ℕ) : (∫⁻ η, F (X (r * n.val) η) ∂P) ≤ (ENNReal.ofReal q) ^ r := by
    induction r with
    | zero =>
      rw [zero_mul, pow_zero]
      exact (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) base).trans_eq
        (lintegral_one.trans measure_univ)
    | succ r ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (step _).trans (mul_le_mul' ih le_rfl)
  refine le_trans ?_ (bound k.val)
  apply lintegral_mono
  intro η
  change (∑' z, X (k.val * n.val) η z) ^ θ ≤ F _
  rw [← ENNReal.tsum_fiberwise (X (k.val * n.val) η) cell]
  exact FreeEnergy.rpow_tsum_le _ θ hθ hθ1.le

end
end DirectedPolymer.Internal.CoarseGraining.Proofs
