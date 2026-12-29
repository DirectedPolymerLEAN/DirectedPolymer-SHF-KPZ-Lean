module

public import DirectedPolymer.FreeEnergy.Proofs.Expected.FinitePrefix
public import DirectedPolymer.FreeEnergy.Proofs.Expected.IndependentMixture

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- The expected logarithm is superadditive, with an explicitly measurable IID field. -/
theorem expected_log_superadditive_measurable {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j))
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    (x : LatticeSite d) (m n : ℕ) :
    (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 m (Nat.zero_le _) x).toReal) ∂P) +
      (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le _) x).toReal) ∂P) ≤
      ∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 (m + n) (Nat.zero_le _) x).toReal) ∂P := by
  let S : Set (ℕ+ × LatticeSite d) := {j | m < j.1.val}
  let U (a : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j a) 0 m (Nat.zero_le _) x
  let r (a : Ω) (y : LatticeSite d) := normalizedPointToPointPartitionFunction p ν β hExp
    (fun j => ω j a) 0 m (Nat.zero_le _) x y
  let X (y : LatticeSite d) (b : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j b) m (m + n) (Nat.le_add_right m n) y
  let V (w : Ω × Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => resample S ω j w) 0 (m + n) (Nat.zero_le _) x
  have hT := ae_pos_finite_and_integrable_log p ν β hExp hAbs P ω hLaw hIndep
  have hF : Measurable (fun ξ : (ℕ+ × LatticeSite d) → ℝ =>
      normalizedPointToPlanePartitionFunction p ν β hExp ξ
        0 (m + n) (Nat.zero_le _) x) :=
    (normalized_partitionFunctions_measurable p ν β hExp (fun j (ξ : (ℕ+ × LatticeSite d) → ℝ) => ξ j)
      0 (m + n) (Nat.zero_le _) (fun j _ _ => measurable_pi_apply j) x).2
  have hdist := (identDistrib_resample S hMeas hIndep).comp hF
  have hlogdist := hdist.comp ENNReal.measurable_toReal.log
  have hVint : Integrable (fun w => Real.log (V w).toReal) (P.prod P) :=
    hlogdist.integrable_iff.mp (hT.2 x (m + n))
  have hV : ∀ᵐ w ∂P.prod P, 0 < V w ∧ V w ≠ ⊤ := by
    apply hdist.ae_mem_snd (t := {t : ℝ≥0∞ | 0 < t ∧ t ≠ ⊤})
      ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_eq_fun measurable_id measurable_const).compl)
    exact hT.1.mono (fun η hη => ⟨(hη x (m+n)).1, (hη x (m+n)).2.ne⟩)
  have hU : ∀ᵐ a ∂P, 0 < U a ∧ U a ≠ ⊤ :=
    hT.1.mono (fun a ha => ⟨(ha x m).1, (ha x m).2.ne⟩)
  have hX : ∀ᵐ b ∂P, ∀ y, 0 < X y b ∧ X y b ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro y
    have hM := pointToPlane_first_moment p ν β hExp P ω hMeas hIndep hLaw
      m (m + n) (Nat.le_add_right m n) y
    filter_upwards [hM.2.2] with b hb
    refine ⟨?_, hb⟩
    dsimp only [X]
    rw [normalized_pointToPlane_eq]
    exact pointToPlanePartitionFunction_pos _ _ _ _ _ _
  have hXdist (y : LatticeSite d) :=
    expected_log_shift_eq p ν β hExp P ω hMeas hIndep hLaw m n y
  have hXint (y : LatticeSite d) : Integrable (fun b => Real.log (X y b).toReal) P :=
    (hXdist y).integrable_iff.mpr (hT.2 0 n)
  have hXmean (y : LatticeSite d) :
      (∫ b, Real.log (X y b).toReal ∂P) =
        ∫ b, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j b) 0 n (Nat.zero_le _) x).toReal) ∂P := by
    simpa only [Nat.zero_add] using (hXdist y).integral_eq.trans
      (expected_log_shift_eq p ν β hExp P ω hMeas hIndep hLaw 0 n x).integral_eq.symm
  have h := expected_log_independent_mixture_ge P P r U X V
    (fun _ => rfl) hU hX hV
    (Eventually.of_forall (fun w => normalized_resample_concatenation p ν β hExp ω m n x w))
    (hT.2 x m) hVint hXint _ hXmean
  exact h.trans_eq hlogdist.integral_eq.symm

/-- Superadditivity for the approved AE-measurable IID model. -/
theorem expected_log_superadditive {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    (x : LatticeSite d) (m n : ℕ) :
    (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 m (Nat.zero_le _) x).toReal) ∂P) +
      (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le _) x).toReal) ∂P) ≤
      ∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 (m + n) (Nat.zero_le _) x).toReal) ∂P := by
  obtain ⟨f, hm, hi, hl, heq⟩ := exists_measurable_iid_version P ν ω hLaw hIndep
  have hE (k : ℕ) :
      (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 k (Nat.zero_le _) x).toReal) ∂P) =
      (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => f j η) 0 k (Nat.zero_le _) x).toReal) ∂P) := by
    apply integral_congr_ae
    filter_upwards [heq] with η hη
    rw [show (fun j => ω j η) = (fun j => f j η) from funext hη]
  rw [hE m, hE n, hE (m+n)]
  exact expected_log_superadditive_measurable p ν β hExp hAbs P f hm hl hi x m n

/-- The exact approved superadditivity assertion, including its original model domain. -/
theorem finite_free_energy_superadditive : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  ∀ (x : LatticeSite d) (m n : ℕ+),
    (m : ℝ) * normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x m +
      (n : ℝ) * normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x n ≤
      ((m + n : ℕ+) : ℝ) * normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x (m + n)
) := by
  intro d Ω instΩ p ν instν β hExp hAbs P instP ω hLaw hIndep x m n
  unfold normalizedFiniteFreeEnergy
  have hm : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr m.pos).ne'
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr n.pos).ne'
  have hmn : ((m+n : ℕ+) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (m+n).pos).ne'
  rw [mul_div_cancel₀ _ hm, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hmn]
  exact expected_log_superadditive p ν β hExp hAbs P ω hLaw hIndep x m n

end
end DirectedPolymer.Internal.FreeEnergy
