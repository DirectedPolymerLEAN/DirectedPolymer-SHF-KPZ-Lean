module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartAtoms
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartLaw
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Ordered crossing from Appendix A of Li, Sun, Wei and Zhang. Adapted from
StrongDisorderThreshold/EndpointRestartCrossing and EndpointRestartMeasurable
in the private Path Overlap Lean project. Here we use the library's disorder
filtration and the arbitrary-walk normalized Gibbs factor. -/
open Set

lemma restart_atom_measurable {α : Type*} {F : MeasurableSpace α}
    (C : ℕ → ℕ → Set α) (n i : ℕ)
    (hm : ∀ j ≤ n, ∀ k, MeasurableSet[F] (C j k)) :
    MeasurableSet[F] (endpointRestartAtom C n i) := by
  apply MeasurableSet.inter _ (MeasurableSet.disjointed (hm n le_rfl) i)
  rw [disjointed_eq_inter_compl]
  exact (MeasurableSet.iUnion (hm n le_rfl)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      (MeasurableSet.iUnion (hm j (Nat.le_of_lt hj))).compl)

variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (h : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)

lemma restart_crossing_iff (η : ℕ+ × LatticeSite d → ℝ) (m L : ℕ)
    (x : LatticeSite d) (a : ℝ≥0∞) :
    a < normalizedPointToPointPartitionFunctionSupremum p ν β h η m L x ↔
      ∃ n ≤ L, ∃ y, a < normalizedPointToPointPartitionFunction
        p ν β h η m (m+n) (Nat.le_add_right _ _) x y := by
  simp only [normalizedPointToPointPartitionFunctionSupremum, lt_iSup_iff]
  exact ⟨fun ⟨j, hj⟩ => ⟨j.val, Nat.le_of_lt_succ j.isLt, hj⟩,
    fun ⟨j, hj, h'⟩ => ⟨⟨j, Nat.lt_succ_of_le hj⟩, h'⟩⟩

lemma restart_product (η : ℕ+ × LatticeSite d → ℝ) (m n t : ℕ)
    (x y z : LatticeSite d) :
    normalizedPointToPointPartitionFunction p ν β h η m (m+n) (Nat.le_add_right _ _) x y *
      normalizedPointToPointPartitionFunction p ν β h η (m+n) (m+n+t)
        (Nat.le_add_right _ _) y z ≤
      normalizedPointToPointPartitionFunction p ν β h η m (m+(n+t))
        (Nat.le_add_right _ _) x z := by
  simp only [normalized_pointToPoint_eq, ← Nat.add_assoc]
  rw [pointToPointPartitionFunction_concatenation p _ m (m+n) (m+n+t)
    (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
  exact ENNReal.le_tsum (f := fun u =>
    pointToPointPartitionFunction p (normalizedGibbsFactor ν β h η)
      m (m+n) (Nat.le_add_right _ _) x u *
    pointToPointPartitionFunction p (normalizedGibbsFactor ν β h η)
      (m+n) (m+n+t) (Nat.le_add_right _ _) u z) y

include hi hl in
lemma restart_step_measurable (hm : ∀ i, Measurable (ω i))
    (m : ℕ) (x : LatticeSite d) (L₁ L₂ : ℕ) (a b : ℝ≥0∞) :
    let R := fun (L : ℕ) (r : ℝ≥0∞) =>
      P {η | r < normalizedPointToPointPartitionFunctionSupremum p ν β h (fun j => ω j η) m L x}
    R L₁ a * R L₂ b ≤ R (L₁+L₂) (a*b) := by
  intro R
  let : Encodable (LatticeSite d) := Encodable.ofCountable (LatticeSite d)
  let e : ℕ → LatticeSite d := fun i => (Encodable.decode i).getD 0
  have he : Function.Surjective e := Encodable.surjective_decode_getD (LatticeSite d) 0
  let C (n i : ℕ) : Set Ω := {η | n ≤ L₁ ∧ a <
    normalizedPointToPointPartitionFunction p ν β h (fun j => ω j η)
      m (m+n) (Nat.le_add_right _ _) x (e i)}
  let A (q : ℕ × ℕ) := endpointRestartAtom C q.1 q.2
  let B (q : ℕ × ℕ) : Set Ω := {η | b < normalizedPointToPointPartitionFunctionSupremum
    p ν β h (fun j => ω j η) (m+q.1) L₂ (e q.2)}
  let F := disorderFiltration ω hm
  let G (n : ℕ) := ⨆ (j : ℕ+ × LatticeSite d) (_ : m+n < j.1.val),
    MeasurableSpace.comap (ω j) (borel ℝ)
  have hA (q : ℕ × ℕ) : MeasurableSet[F (m+q.1)] (A q) := by
    apply restart_atom_measurable C q.1 q.2
    intro n hn i
    by_cases hL : n ≤ L₁
    · apply F.mono (Nat.add_le_add_left hn m)
      simp only [C, hL, true_and]
      exact measurableSet_lt measurable_const
        ((partitionFunctions_measurable_past p ν β h ω hm m (m+n) (Nat.le_add_right _ _) x).1 (e i))
    · simp only [C, hL, false_and, ofPred_false, MeasurableSet.empty]
  have hB (q : ℕ × ℕ) : MeasurableSet[G q.1] (B q) := by
    apply measurableSet_lt measurable_const
    apply Measurable.iSup
    intro t
    apply Measurable.iSup
    intro y
    apply (@normalized_partitionFunctions_measurable d Ω (G q.1) p ν _ β h ω (m+q.1)
      (m+q.1+t.val) (Nat.le_add_right _ _) ?_ (e q.2)).1 y
    intro j hj _
    exact Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  have hU : R L₁ a = P (⋃ q, A q) := by
    apply congrArg P
    change _ = ⋃ q : ℕ × ℕ, endpointRestartAtom C q.1 q.2
    rw [iUnion_prod', iUnion_endpointRestartAtom]
    ext η
    simp only [C, mem_iUnion, mem_ofPred_eq, restart_crossing_iff]
    exact ⟨fun ⟨n, hn, y, hy⟩ => by
      obtain ⟨i, rfl⟩ := he y
      exact ⟨n, i, hn, hy⟩,
      fun ⟨n, i, hn, hy⟩ => ⟨n, hn, e i, hy⟩⟩
  have hI (q : ℕ × ℕ) : P (A q ∩ B q) = P (A q) * R L₂ b := by
    have hind := DisorderPhases.past_future_independent P ω hm hi (m+q.1)
    have hb : P (B q) = R L₂ b :=
      ((restart_endpoint_law p ν β h P ω hi hl (m+q.1) L₂ (e q.2)).trans
        (restart_endpoint_law p ν β h P ω hi hl m L₂ x).symm).measure_mem_eq
        (s := Ioi b) measurableSet_Ioi
    rw [(hind.indepSet_of_measurableSet (hA q) (hB q)).measure_inter_eq_mul, hb]
  have hd : Pairwise fun q r => Disjoint (A q) (A r) := pairwise_disjoint_endpointRestartAtom C
  have hD : Pairwise fun q r => Disjoint (A q ∩ B q) (A r ∩ B r) :=
    fun _ _ hne => (hd hne).mono inter_subset_left inter_subset_left
  have ha (q : ℕ × ℕ) : MeasurableSet (A q) := F.le _ _ (hA q)
  have hb (q : ℕ × ℕ) : MeasurableSet (B q) := by
    have hG : G q.1 ≤ ‹MeasurableSpace Ω› := iSup_le fun j => iSup_le fun _ => (hm j).comap_le
    exact hG _ (hB q)
  calc
    _ = (∑' q, P (A q)) * R L₂ b := by rw [hU, measure_iUnion hd ha]
    _ = ∑' q, P (A q ∩ B q) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun q => (hI q).symm
    _ = P (⋃ q, A q ∩ B q) :=
      (measure_iUnion hD fun q => (ha q).inter (hb q)).symm
    _ ≤ _ := by
      apply measure_mono
      intro η hη
      obtain ⟨⟨n,i⟩, hz⟩ := mem_iUnion.1 hη
      have hfirst := endpointRestartAtom_subset C n i hz.1
      obtain ⟨t, ht, y, hy⟩ :=
        (restart_crossing_iff p ν β h _ (m+n) L₂ (e i) b).1 hz.2
      exact (restart_crossing_iff p ν β h _ m (L₁+L₂) x (a*b)).2
        ⟨n+t, Nat.add_le_add hfirst.1 ht, y,
          (ENNReal.mul_lt_mul hfirst.2 hy).trans_le (restart_product p ν β h _ m n t x (e i) y)⟩

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
