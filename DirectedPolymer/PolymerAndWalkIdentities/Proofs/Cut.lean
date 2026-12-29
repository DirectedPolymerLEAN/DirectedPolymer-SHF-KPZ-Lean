module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

theorem restrict_mass {α : Type} (F : α → ℝ≥0∞)
    (h0 : tsum F ≠ 0) (ht : tsum F ≠ ∞)
    (E : Set α) (h : ∃ a ∈ E, a ∈ (PMF.normalize F h0 ht).support) :
    (tsum (E.indicator F) ≠ 0 ∧ tsum (E.indicator F) ≠ ∞) ∧
    ∀ a, (PMF.normalize F h0 ht).filter E h a = E.indicator F a / tsum (E.indicator F) := by
  have hp : tsum (E.indicator F) ≠ 0 := by
    obtain ⟨a, ha, hmem⟩ := h
    rw [PMF.mem_support_iff, PMF.normalize_apply] at hmem
    intro hz
    apply hmem
    have he := ENNReal.tsum_eq_zero.mp hz a
    rw [Set.indicator_of_mem ha] at he
    rw [he, zero_mul]
  have hf : tsum (E.indicator F) ≠ ∞ :=
    ne_top_of_le_ne_top ht (ENNReal.tsum_le_tsum fun a => by
      by_cases ha : a ∈ E <;> simp [ha])
  refine ⟨⟨hp,hf⟩,fun a => ?_⟩
  have eq : E.indicator ⇑(PMF.normalize F h0 ht) =
      fun b => E.indicator F b * (tsum F)⁻¹ := by
    funext b
    by_cases hb : b ∈ E <;> simp [hb, PMF.normalize_apply]
  rw [PMF.filter_apply, eq, ENNReal.tsum_mul_right, ENNReal.mul_inv (Or.inl hp) (Or.inl hf),
    inv_inv, mul_comm (tsum (E.indicator F))⁻¹, ← mul_assoc, mul_assoc _ (tsum F)⁻¹,
    ENNReal.inv_mul_cancel h0 ht, mul_one, div_eq_mul_inv]

theorem mapped {α β : Type} [DecidableEq β] (F : α → ℝ≥0∞) (h0 : tsum F ≠ 0) (ht : tsum F ≠ ∞)
    (k : α → β) (b : β) :
    PMF.map k (PMF.normalize F h0 ht) b =
      (∑' a, if k a = b then F a else 0) / tsum F := by
  rw [PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  rw [PMF.normalize_apply, ite_mul, zero_mul, @eq_comm _ b (k a)]
  split <;> simp_all

theorem normal_factors {x y : ℝ≥0∞} (h : x*y ≠ 0 ∧ x*y ≠ ∞) :
    (x ≠ 0 ∧ x ≠ ∞) ∧ (y ≠ 0 ∧ y ≠ ∞) := by
  have hx : x ≠ 0 := fun e => h.1 (by rw [e,zero_mul])
  have hy : y ≠ 0 := fun e => h.1 (by rw [e,mul_zero])
  exact ⟨⟨hx, fun e => h.2 (ENNReal.mul_eq_top.mpr (.inr ⟨e,hy⟩))⟩,
    hy,fun e => h.2 (ENNReal.mul_eq_top.mpr (.inl ⟨hx,e⟩))⟩

variable {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})

def splitAtTime {A B L : ℕ} (h : A+B=L) :
    PathIncrements d L ≃ PathIncrements d A × PathIncrements d B := by
  subst L
  exact (Fin.appendEquiv A B).symm

theorem splitFacts {A B L : ℕ} (h : A+B=L)
    (m : ℕ) (x : LatticeSite d) (q : PathIncrements d L) :
    let a := (splitAtTime h q).1
    let b := (splitAtTime h q).2
    (∀ i : Fin A, a i = q ⟨i.val,by omega⟩) ∧
    (∀ i : Fin B, b i = q ⟨A + i.val,by omega⟩) ∧
    incrementPrefixSum q A = ∑ i, a i ∧
    (∀ j, incrementPrefixSum q (A+j) = ∑ i, a i + incrementPrefixSum b j) ∧
    incrementPolymerWeight p w m x q =
      incrementPolymerWeight p w m x a * incrementPolymerWeight p w (m+A) (x+∑ i, a i) b := by
  subst L
  obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv A B).surjective q
  simp only [splitAtTime, Equiv.symm_apply_apply]
  change (∀ i : Fin A, a i = Fin.append a b _) ∧
    (∀ i : Fin B, b i = Fin.append a b _) ∧ _ ∧ _ ∧ _
  exact ⟨fun i => (Fin.append_left a b i).symm, fun i => (Fin.append_right a b i).symm,
    (incrementPrefixSum_append_left a b le_rfl).trans (incrementPrefixSum_length a),
    incrementPrefixSum_append_right a b, incrementPolymerWeight_append p w m x a b⟩

def cut (d : ℕ+) (m s n : ℕ) (hms : m ≤ s) (hsn : s ≤ n) :
    PathIncrements d (n-m) ≃ PathIncrements d (s-m) × PathIncrements d (n-s) :=
  splitAtTime (by omega)

noncomputable def pin (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d)
    (a : PathIncrements d (n-m)) : ℝ≥0∞ :=
  if pathPosition m n x a ⟨n,hmn,le_rfl⟩ = y then
    unnormalizedPolymerWeight p w m n hmn x a else 0

theorem cutFacts (m s n : ℕ) (hms : m ≤ s) (hsn : s ≤ n)
    (x : LatticeSite d) (q : PathIncrements d (n-m)) :
    let a := (cut d m s n hms hsn q).1
    let b := (cut d m s n hms hsn q).2
    let y := pathPosition m n x q ⟨s,hms,hsn⟩
    (∀ i : Fin (s-m), a i = q ⟨i.val,by omega⟩) ∧
    (∀ i : Fin (n-s), b i = q ⟨s-m+i.val,by omega⟩) ∧
    pathPosition m s x a ⟨s,hms,le_rfl⟩ = y ∧
    (∀ u (hsu : s ≤ u) (hun : u ≤ n), pathPosition m n x q ⟨u,hms.trans hsu,hun⟩ =
      pathPosition s n y b ⟨u,hsu,hun⟩) ∧
    unnormalizedPolymerWeight p w m n (hms.trans hsn) x q =
      unnormalizedPolymerWeight p w m s hms x a * unnormalizedPolymerWeight p w s n hsn y b := by
  let a := (cut d m s n hms hsn q).1
  let b := (cut d m s n hms hsn q).2
  obtain ⟨ha,hb,he,hu,hw⟩ := splitFacts p w (A:=s-m) (B:=n-s) (by omega) m x q
  refine ⟨ha,hb,?_,?_,?_⟩
  · rw [pathPosition_endpoint m s hms, pathPosition_eq_incrementPrefixSum, he]
    rfl
  · intro u hsu hun
    rw [pathPosition_eq_incrementPrefixSum, pathPosition_eq_incrementPrefixSum s,
      pathPosition_eq_incrementPrefixSum m, he]
    have h := hu (u-s)
    rw [show s-m+(u-s)=u-m by omega] at h
    rw [h, add_assoc]
    rfl
  · simp only [unnormalizedPolymerWeight_eq_incrementPolymerWeight]
    rw [pathPosition_eq_incrementPrefixSum, he]
    rw [show m+(s-m)=s by omega] at hw
    exact hw

noncomputable def raw (v : Option (LatticeSite d)) (m n : ℕ)
    (hmn : m ≤ n) (x : LatticeSite d) : PathIncrements d (n-m) → ℝ≥0∞ :=
  match v with
  | none => unnormalizedPolymerWeight p w m n hmn x
  | some z => pin p w m n hmn x z

theorem rawCut (v : Option (LatticeSite d)) (m s n : ℕ)
    (hms : m ≤ s) (hsn : s ≤ n) (x y : LatticeSite d)
    (q : PathIncrements d (n-m)) :
    (if pathPosition m n x q ⟨s,hms,hsn⟩ = y then
         raw p w v m n (hms.trans hsn) x q else 0) =
    pin p w m s hms x y (cut d m s n hms hsn q).1 *
      raw p w v s n hsn y (cut d m s n hms hsn q).2 := by
  obtain ⟨_,_,ha,hb,hw⟩ := cutFacts p w m s n hms hsn x q
  unfold pin
  rw [ha]
  by_cases hy : pathPosition m n x q ⟨s,hms,hsn⟩ = y
  · subst y
    rw [ite_eq_left rfl,ite_eq_left rfl]
    cases v with
    | none => exact hw
    | some v =>
      simp only [raw,pin]
      rw [hb n hsn le_rfl, hw, mul_ite, mul_zero]
  · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]

theorem rawTotal (v : Option (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    tsum (raw p w v m n hmn x) = partitionFunctionWithTerminalCondition p w m n hmn x v := by
  cases v with
  | none => exact (pointToPlanePartitionFunction_eq_tsum p w m n hmn x).symm
  | some _ => rfl

theorem rawLaw (v : Option (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (hp : 0 < partitionFunctionWithTerminalCondition p w m n hmn x v)
    (hf : partitionFunctionWithTerminalCondition p w m n hmn x v ≠ ∞) :
    polymerMeasureWithTerminalCondition p w m n hmn x v hp hf =
      PMF.normalize (raw p w v m n hmn x)
        ((rawTotal p w v m n hmn x).trans_ne hp.ne')
        ((rawTotal p w v m n hmn x).trans_ne hf) := by
  cases v <;> rfl

theorem cutSum {α A B : Type} (e : α ≃ A × B) (F : α → ℝ≥0∞)
    (f : A → ℝ≥0∞) (g : B → ℝ≥0∞)
    (fac : ∀ q, F q = f (e q).1 * g (e q).2) :
    tsum F = tsum f * tsum g := by
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  simp_rw [fac, Equiv.apply_symm_apply, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem conditioningCut {α A B : Type} (e : α ≃ A × B)
    (F : α → ℝ≥0∞) {h0 : tsum F ≠ 0} {ht : tsum F ≠ ∞}
    (E : Set α) (h : ∃ q ∈ E, q ∈ (PMF.normalize F h0 ht).support)
    (f : A → ℝ≥0∞) (g : B → ℝ≥0∞)
    (fac : ∀ q, E.indicator F q = f (e q).1 * g (e q).2) :
    ∃ (hg : tsum g ≠ 0) (hh : tsum g ≠ ∞),
      PMF.map (fun q => (e q).2) ((PMF.normalize F h0 ht).filter E h) =
        PMF.normalize g hg hh := by
  obtain ⟨hE, hq⟩ := restrict_mass F h0 ht E h
  have hs := cutSum e _ f g fac
  rw [hs] at hE
  obtain ⟨hf,hg⟩ := normal_factors hE
  refine ⟨hg.1, hg.2, ?_⟩
  ext b
  have hc := cutSum e (fun a => if b = (e a).2 then E.indicator F a else 0)
    f (fun y => if b = y then g y else 0)
    (fun q => by simp only [fac, mul_ite, mul_zero])
  rw [PMF.map_apply, PMF.normalize_apply]
  have ht' : (∑' a, if b = (e a).2 then ((PMF.normalize F h0 ht).filter E h) a else 0) =
      (∑' a, if b = (e a).2 then E.indicator F a else 0) / tsum (E.indicator F) := by
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => by rw [hq, div_eq_mul_inv, ite_mul, zero_mul]
  rw [ht', hc, tsum_ite_eq', hs,
    ENNReal.mul_div_mul_left _ _ hf.1 hf.2, div_eq_mul_inv]

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
