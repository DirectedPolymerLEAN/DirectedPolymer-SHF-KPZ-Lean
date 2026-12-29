module
public import DirectedPolymer.Frozen.GibbsOverlap.MeanConditionalOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.OverlapBounds
public import DirectedPolymer.Frozen.GibbsOverlap.TwoPathOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.VisitPartitionRatio
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PolymerMeasureEndpointProbability
import Lean.Elab.Tactic.Omega
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.LocalizationAndBridges.D1
public import DirectedPolymer.LocalizationAndBridges.D2

set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer.Internal.LocalizationAndBridges.Proofs
public section

private theorem mass_pos {α : Type} (f : α → ℝ≥0∞) :
    0 < ∑' a, f a ↔ ∃ a, f a ≠ 0 := by
  rw [pos_iff_ne_zero, Ne, ENNReal.tsum_eq_zero, not_forall]

theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  0 < pointToPointPartitionFunction p w m n hmn x y ↔
    ∃ a : PathIncrements d (n - m), referencePathProbability p a ≠ 0 ∧
      pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y
) := by
  intro d p w m n hmn x y
  unfold pointToPointPartitionFunction
  rw [mass_pos]
  apply exists_congr
  intro a
  have ht := (ENNReal.ofReal_pos.mpr (pathWeight w m n hmn x a).property).ne'
  by_cases he : pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y <;>
    simp [he, unnormalizedPolymerWeight, ht]

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d)
    (hPos : 0 < pointToPointPartitionFunction p w m n hmn x y)
    (hFinite : pointToPointPartitionFunction p w m n hmn x y ≠ ∞)
    (a : PathIncrements d (n - m)),
  pointToPointPolymerMeasure p w m n hmn x y hPos hFinite a =
    if pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y then
      unnormalizedPolymerWeight p w m n hmn x a /
        pointToPointPartitionFunction p w m n hmn x y
    else 0
) := by
  intro d p w m n hmn x y hp hf a
  change (if pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y then
    unnormalizedPolymerWeight p w m n hmn x a else 0) *
    (pointToPointPartitionFunction p w m n hmn x y)⁻¹ = _
  rw [ite_mul, zero_mul, div_eq_mul_inv]

private theorem restrict_mass {α : Type} (F : α → ℝ≥0∞)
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

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d)
    (hPos : 0 < pointToPointPartitionFunction p w m n hmn x y)
    (hFinite : pointToPlanePartitionFunction p w m n hmn x ≠ ∞),
  let μ := polymerMeasure p w m n hmn x hFinite
  let E : Set (PathIncrements d (n - m)) :=
    {a | pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y}
  ∃ (hF : pointToPointPartitionFunction p w m n hmn x y ≠ ∞)
    (h : ∃ a ∈ E, a ∈ μ.support),
    μ.filter E h = pointToPointPolymerMeasure p w m n hmn x y hPos hF
) := by
  intro d p w m n hmn x y hp hf μ E
  let F := unnormalizedPolymerWeight p w m n hmn x
  have h0 : tsum F ≠ 0 := by
    exact ne_of_gt ((pointToPlanePartitionFunction_eq_tsum p w m n hmn x) ▸
      (pointToPlanePartitionFunction_pos p w m n hmn x))
  have ht : tsum F ≠ ∞ := by
    rw [pointToPlanePartitionFunction_eq_tsum] at hf
    exact hf
  have h : ∃ a ∈ E, a ∈ μ.support := by
    obtain ⟨a, ha, he⟩ := (B1 p w m n hmn x y).mp hp
    refine ⟨a, he, ?_⟩
    change a ∈ (PMF.normalize F h0 ht).support
    rw [PMF.mem_support_iff, PMF.normalize_apply, ← div_eq_mul_inv, ENNReal.div_ne_zero]
    exact ⟨mul_ne_zero ha (ENNReal.ofReal_pos.mpr (pathWeight w m n hmn x a).property).ne',ht⟩
  have e := restrict_mass F h0 ht E h
  have hu : E.indicator F = fun a =>
      if pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y then F a else 0 := by
    funext a
    simp [Set.indicator, E]
  have hh := e.1.2
  rw [hu] at hh
  refine ⟨hh,h,?_⟩
  ext a
  have he := e.2 a
  rw [hu, div_eq_mul_inv] at he
  exact he

private theorem mapped {α β : Type} [DecidableEq β] (F : α → ℝ≥0∞) (h0 : tsum F ≠ 0) (ht : tsum F ≠ ∞)
    (k : α → β) (b : β) :
    PMF.map k (PMF.normalize F h0 ht) b =
      (∑' a, if k a = b then F a else 0) / tsum F := by
  rw [PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  rw [PMF.normalize_apply, ite_mul, zero_mul, @eq_comm _ b (k a)]
  split <;> simp_all

private theorem normal_factors {x y : ℝ≥0∞} (h : x*y ≠ 0 ∧ x*y ≠ ∞) :
    (x ≠ 0 ∧ x ≠ ∞) ∧ (y ≠ 0 ∧ y ≠ ∞) := by
  have hx : x ≠ 0 := fun e => h.1 (by rw [e,zero_mul])
  have hy : y ≠ 0 := fun e => h.1 (by rw [e,mul_zero])
  exact ⟨⟨hx, fun e => h.2 (ENNReal.mul_eq_top.mpr (.inr ⟨e,hy⟩))⟩,
    hy,fun e => h.2 (ENNReal.mul_eq_top.mpr (.inl ⟨hx,e⟩))⟩

private theorem triple_sum {α A B C : Type} (e : α ≃ A × B × C)
    (F : α → ℝ≥0∞) (f : A → ℝ≥0∞) (g : B → ℝ≥0∞) (r : C → ℝ≥0∞)
    (fac : ∀ q, F q = f (e q).1 * g (e q).2.1 * r (e q).2.2) :
    tsum F = tsum f * tsum g * tsum r := by
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod', fac, Equiv.apply_symm_apply, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem conditional {α A B C : Type} (e : α ≃ A × B × C)
    (F : α → ℝ≥0∞) {h0 : tsum F ≠ 0} {ht : tsum F ≠ ∞}
    (E : Set α) (h : ∃ q ∈ E, q ∈ (PMF.normalize F h0 ht).support)
    (f : A → ℝ≥0∞) (g : B → ℝ≥0∞) (r : C → ℝ≥0∞)
    (fac : ∀ q, E.indicator F q = f (e q).1 * g (e q).2.1 * r (e q).2.2) :
    (tsum f ≠ 0 ∧ tsum f ≠ ∞) ∧ (tsum g ≠ 0 ∧ tsum g ≠ ∞) ∧
    (tsum r ≠ 0 ∧ tsum r ≠ ∞) ∧ ∀ a b c,
    PMF.map e ((PMF.normalize F h0 ht).filter E h) (a,b,c) =
      f a / tsum f * (g b / tsum g) * (r c / tsum r) := by
  obtain ⟨hE, hq⟩ := restrict_mass F h0 ht E h
  have hs := triple_sum e _ f g r fac
  rw [hs] at hE
  obtain ⟨hfg,hr⟩ := normal_factors hE
  obtain ⟨hf,hg⟩ := normal_factors hfg
  refine ⟨hf,hg,hr,fun a b c => ?_⟩
  rw [PMF.map_apply, tsum_eq_single (e.symm (a,b,c))]
  · rw [e.apply_symm_apply,ite_eq_left rfl,hq,fac,e.apply_symm_apply,hs,
      ENNReal.mul_div_mul_comm (Or.inl hfg.1) (Or.inl hfg.2),
      ENNReal.mul_div_mul_comm (Or.inl hf.1) (Or.inl hf.2)]
  · intro q hn
    exact ite_eq_right (fun h' => hn (e.eq_symm_apply.mpr h'.symm))

variable {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})

private def splitAtTime {A B L : ℕ} (h : A+B=L) :
    PathIncrements d L ≃ PathIncrements d A × PathIncrements d B := by
  subst L
  exact (Fin.appendEquiv A B).symm

private theorem splitFacts {A B L : ℕ} (h : A+B=L)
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

private def cut (d : ℕ+) (m s n : ℕ) (hms : m ≤ s) (hsn : s ≤ n) :
    PathIncrements d (n-m) ≃ PathIncrements d (s-m) × PathIncrements d (n-s) :=
  splitAtTime (by omega)

private noncomputable def pin (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d)
    (a : PathIncrements d (n-m)) : ℝ≥0∞ :=
  if pathPosition m n x a ⟨n,hmn,le_rfl⟩ = y then
    unnormalizedPolymerWeight p w m n hmn x a else 0

private theorem cutFacts (m s n : ℕ) (hms : m ≤ s) (hsn : s ≤ n)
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

private noncomputable def raw (v : Option (LatticeSite d)) (m n : ℕ)
    (hmn : m ≤ n) (x : LatticeSite d) : PathIncrements d (n-m) → ℝ≥0∞ :=
  match v with
  | none => unnormalizedPolymerWeight p w m n hmn x
  | some z => pin p w m n hmn x z

private theorem rawCut (v : Option (LatticeSite d)) (m s n : ℕ)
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

theorem B4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d)
    (hPos : 0 < pointToPointPartitionFunction p w m n hmn x y)
    (hFinite : pointToPointPartitionFunction p w m n hmn x y ≠ ∞)
    (s : ℕ) (hms : m ≤ s) (hsn : s ≤ n) (z : LatticeSite d),
  PMF.map (fun a => pathPosition m n x a ⟨s, hms, hsn⟩)
    (pointToPointPolymerMeasure p w m n hmn x y hPos hFinite) z =
    pointToPointPartitionFunction p w m s hms x z *
      pointToPointPartitionFunction p w s n hsn z y /
      pointToPointPartitionFunction p w m n hmn x y
) := by
  intro d p w m n hmn x y hp hf s hms hsn z
  let F := pin p w m n hmn x y
  let f := pin p w m s hms x z
  let g := pin p w s n hsn z y
  let k := fun q => pathPosition m n x q ⟨s,hms,hsn⟩
  have h := mapped F hp.ne' hf k z
  have hfg : (∑' q, if k q = z then F q else 0) = tsum f * tsum g := by
    let e := cut d m s n hms hsn
    have fac : ∀ q, (if k q = z then F q else 0) = f (e q).1 * g (e q).2 :=
      rawCut p w (some y) m s n hms hsn x z
    simp_rw [fac]
    rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
    simp_rw [Equiv.apply_symm_apply, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [hfg] at h
  exact h

section
variable (m s u n : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (hun : u ≤ n)

private def three (d : ℕ+) (q : PathIncrements d (n-m)) :=
  (pathSegmentIncrements m n m s le_rfl hms (hsu.trans hun) q,
   pathSegmentIncrements m n s u hms hsu hun q,
   pathSegmentIncrements m n u n (hms.trans hsu) hun le_rfl q)

include p w in
private theorem three_eq (q : PathIncrements d (n-m)) :
    three m s u n hms hsu hun d q =
    ((cut d m s n hms (hsu.trans hun) q).1,
     cut d s u n hsu hun (cut d m s n hms (hsu.trans hun) q).2) := by
  let x : LatticeSite d := 0
  obtain ⟨ha,hb,_⟩ := cutFacts p w m s n hms (hsu.trans hun) x q
  obtain ⟨hc,hd,_⟩ := cutFacts p w s u n hsu hun x (cut d m s n hms (hsu.trans hun) q).2
  apply Prod.ext
  · funext i
    refine Eq.trans ?_ (ha i).symm
    unfold three pathSegmentIncrements
    dsimp
    congr 1
    apply Fin.ext
    simp
  · apply Prod.ext
    · funext i
      exact ((hc i).trans (hb _)).symm
    · funext i
      refine Eq.trans ?_ ((hd i).trans (hb _)).symm
      unfold three pathSegmentIncrements
      dsimp
      congr 1
      apply Fin.ext
      simp only
      omega

private noncomputable def cuts (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) :
    PathIncrements d (n-m) ≃ PathIncrements d (s-m) ×
      PathIncrements d (u-s) × PathIncrements d (n-u) :=
  Equiv.ofBijective (three m s u n hms hsu hun d) (by
    let e := (cut d m s n hms (hsu.trans hun)).trans
      (Equiv.prodCongr (Equiv.refl _) (cut d s u n hsu hun))
    have h : three m s u n hms hsu hun d = e := funext (three_eq p w m s u n hms hsu hun)
    rw [h]
    exact e.bijective)

private def positionEvent (x y z : LatticeSite d) : Set (PathIncrements d (n-m)) :=
  {q | pathPosition m n x q ⟨s,hms,hsu.trans hun⟩ = y ∧
    pathPosition m n x q ⟨u,hms.trans hsu,hun⟩ = z}

private theorem factor (x y z : LatticeSite d) (v : Option (LatticeSite d))
    (q : PathIncrements d (n-m)) :
    (positionEvent m s u n hms hsu hun x y z).indicator
        (raw p w v m n (hms.trans (hsu.trans hun)) x) q =
    pin p w m s hms x y (cuts m s u n hms hsu hun p w q).1 *
      pin p w s u hsu y z (cuts m s u n hms hsu hun p w q).2.1 *
      raw p w v u n hun z (cuts m s u n hms hsu hun p w q).2.2 := by
  let b := (cut d m s n hms (hsu.trans hun) q).2
  have ha := rawCut p w v m s n hms (hsu.trans hun) x y q
  have hb := rawCut p w v s u n hsu hun y z b
  obtain ⟨_,_,hx,hu,_⟩ := cutFacts p w m s n hms (hsu.trans hun) x q
  have he := hu u hsu hun
  have hq : cuts m s u n hms hsu hun p w q = _ := three_eq p w m s u n hms hsu hun q
  rw [hq, mul_assoc]
  dsimp only
  by_cases hy : pathPosition m n x q ⟨s,hms,hsu.trans hun⟩ = y
  · rw [hy] at he
    rw [ite_eq_left hy] at ha
    rw [← hb]
    by_cases hz : pathPosition s n y b ⟨u,hsu,hun⟩ = z
    · rw [ite_eq_left hz,Set.indicator_of_mem (show q ∈ positionEvent m s u n hms hsu hun x y z from
        ⟨hy, he.trans hz⟩)]
      exact ha
    · rw [ite_eq_right hz,mul_zero,Set.indicator_of_notMem (show q ∉ positionEvent m s u n hms hsu hun x y z from
        fun h => hz (he.symm.trans h.2))]
  · rw [Set.indicator_of_notMem (show q ∉ positionEvent m s u n hms hsu hun x y z from
      fun h => hy h.1)]
    unfold pin
    rw [ite_eq_right (hx.trans_ne hy),zero_mul]
end

private theorem plane_total (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    tsum (raw p w none m n hmn x) = pointToPlanePartitionFunction p w m n hmn x :=
  (pointToPlanePartitionFunction_eq_tsum p w m n hmn x).symm

theorem B5 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (huN : u ≤ N)
    (y z : LatticeSite d),
  PMF.map (fun a =>
      (pathPosition m N x a ⟨s, hms, hsu.trans huN⟩,
       pathPosition m N x a ⟨u, hms.trans hsu, huN⟩))
    (polymerMeasure p w m N hmN x hFinite) (y,z) =
    pointToPointPartitionFunction p w m s hms x y *
      pointToPointPartitionFunction p w s u hsu y z *
      pointToPlanePartitionFunction p w u N huN z /
      pointToPlanePartitionFunction p w m N hmN x
) := by
  intro d p w m n hmn x hf s u hms hsu hun y z
  let F := raw p w none m n hmn x
  have h0 : tsum F ≠ 0 := (plane_total p w m n hmn x).trans_ne
    (pointToPlanePartitionFunction_pos p w m n hmn x).ne'
  have ht : tsum F ≠ ∞ := (plane_total p w m n hmn x).trans_ne hf
  let k := fun q => (pathPosition m n x q ⟨s,hms,hsu.trans hun⟩,
                    pathPosition m n x q ⟨u,hms.trans hsu,hun⟩)
  have h := mapped F h0 ht k (y,z)
  let E := positionEvent m s u n hms hsu hun x y z
  have he : (∑' q, if k q = (y,z) then F q else 0) = tsum (E.indicator F) := by
    apply tsum_congr
    intro q
    simp [k, E, positionEvent, Set.indicator]
  have heq := triple_sum _ _ _ _ _ (factor p w m s u n hms hsu hun x y z none)
  rw [he,show tsum (E.indicator F) = _ from heq, plane_total,
    show tsum F = _ from plane_total p w m n hmn x] at h
  exact h

theorem B6 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (huN : u ≤ N)
    (y z : LatticeSite d),
  let μ := polymerMeasure p w m N hmN x hFinite
  let E : Set (PathIncrements d (N - m)) := {a |
    pathPosition m N x a ⟨s, hms, hsu.trans huN⟩ = y ∧
    pathPosition m N x a ⟨u, hms.trans hsu, huN⟩ = z}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hp₁ : 0 < pointToPointPartitionFunction p w m s hms x y)
      (hf₁ : pointToPointPartitionFunction p w m s hms x y ≠ ∞)
      (hp₂ : 0 < pointToPointPartitionFunction p w s u hsu y z)
      (hf₂ : pointToPointPartitionFunction p w s u hsu y z ≠ ∞)
      (hf₃ : pointToPlanePartitionFunction p w u N huN z ≠ ∞),
      ∀ (a : PathIncrements d (s - m)) (b : PathIncrements d (u - s))
        (c : PathIncrements d (N - u)),
        PMF.map (fun q =>
          (pathSegmentIncrements m N m s le_rfl hms (hsu.trans huN) q,
           pathSegmentIncrements m N s u hms hsu huN q,
           pathSegmentIncrements m N u N (hms.trans hsu) huN le_rfl q))
          (μ.filter E h) (a,b,c) =
          pointToPointPolymerMeasure p w m s hms x y hp₁ hf₁ a *
          pointToPointPolymerMeasure p w s u hsu y z hp₂ hf₂ b *
          polymerMeasure p w u N huN z hf₃ c
) := by
  intro d p w m n hmn x hf s u hms hsu hun y z μ E h
  let F := raw p w none m n hmn x
  have h0 : tsum F ≠ 0 := (plane_total p w m n hmn x).trans_ne
    (pointToPlanePartitionFunction_pos p w m n hmn x).ne'
  have ht : tsum F ≠ ∞ := (plane_total p w m n hmn x).trans_ne hf
  obtain ⟨ha,hb,hc,he⟩ := conditional (cuts m s u n hms hsu hun p w)
    F (h0:=h0) (ht:=ht) E h _ _ _ (factor p w m s u n hms hsu hun x y z none)
  refine ⟨pos_iff_ne_zero.mpr ha.1,ha.2,pos_iff_ne_zero.mpr hb.1,hb.2,
    (plane_total p w u n hun z).symm.trans_ne hc.2,?_⟩
  intro a b c
  exact he a b c

theorem B7 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x v : LatticeSite d)
    (hPos : 0 < pointToPointPartitionFunction p w m n hmn x v)
    (hFinite : pointToPointPartitionFunction p w m n hmn x v ≠ ∞)
    (s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (hun : u ≤ n)
    (y z : LatticeSite d),
  let μ := pointToPointPolymerMeasure p w m n hmn x v hPos hFinite
  let E : Set (PathIncrements d (n - m)) := {a |
    pathPosition m n x a ⟨s, hms, hsu.trans hun⟩ = y ∧
    pathPosition m n x a ⟨u, hms.trans hsu, hun⟩ = z}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hp₁ : 0 < pointToPointPartitionFunction p w m s hms x y)
      (hf₁ : pointToPointPartitionFunction p w m s hms x y ≠ ∞)
      (hp₂ : 0 < pointToPointPartitionFunction p w s u hsu y z)
      (hf₂ : pointToPointPartitionFunction p w s u hsu y z ≠ ∞)
      (hp₃ : 0 < pointToPointPartitionFunction p w u n hun z v)
      (hf₃ : pointToPointPartitionFunction p w u n hun z v ≠ ∞),
      ∀ (a : PathIncrements d (s - m)) (b : PathIncrements d (u - s))
        (c : PathIncrements d (n - u)),
        PMF.map (fun q =>
          (pathSegmentIncrements m n m s le_rfl hms (hsu.trans hun) q,
           pathSegmentIncrements m n s u hms hsu hun q,
           pathSegmentIncrements m n u n (hms.trans hsu) hun le_rfl q))
          (μ.filter E h) (a,b,c) =
          pointToPointPolymerMeasure p w m s hms x y hp₁ hf₁ a *
          pointToPointPolymerMeasure p w s u hsu y z hp₂ hf₂ b *
          pointToPointPolymerMeasure p w u n hun z v hp₃ hf₃ c
) := by
  intro d p w m n hmn x v hp hf s u hms hsu hun y z μ E h
  obtain ⟨ha,hb,hc,he⟩ := conditional (cuts m s u n hms hsu hun p w)
    (raw p w (some v) m n hmn x) (h0:=hp.ne') (ht:=hf) E h _ _ _
    (factor p w m s u n hms hsu hun x y z (some v))
  refine ⟨pos_iff_ne_zero.mpr ha.1,ha.2,pos_iff_ne_zero.mpr hb.1,hb.2,
    pos_iff_ne_zero.mpr hc.1,hc.2,?_⟩
  intro a b c
  exact he a b c

private theorem middle {α A B C : Type} (e : α ≃ A × B × C)
    (μ : PMF α) (f : PMF A) (g : PMF B) (r : PMF C)
    (h : ∀ a b c, PMF.map e μ (a,b,c) = f a * g b * r c) :
    PMF.map (fun q => (e q).2.1) μ = g := by
  let k := fun t : A × B × C => t.2.1
  change PMF.map (k ∘ e) μ = g
  rw [← PMF.map_comp]
  ext b
  rw [PMF.map_apply, ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod',h]
  have he (a : A) :
      (∑' b' : B, ∑' c : C, if b = k (a,b',c) then f a * g b' * r c else 0) =
      f a * g b := by
    rw [tsum_eq_single b]
    · simp only [k,ite_true,ENNReal.tsum_mul_left,PMF.tsum_coe,mul_one]
    · intro b' hb'
      simp [k,hb'.symm]
  simp_rw [he,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem B8 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (μ : PMF (PathIncrements d (n - m)))
    (_hμ : (∃ hf : pointToPlanePartitionFunction p w m n hmn x ≠ ∞,
              μ = polymerMeasure p w m n hmn x hf) ∨
          (∃ (v : LatticeSite d) (hp : 0 < pointToPointPartitionFunction p w m n hmn x v)
             (hf : pointToPointPartitionFunction p w m n hmn x v ≠ ∞),
              μ = pointToPointPolymerMeasure p w m n hmn x v hp hf))
    (s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (hun : u ≤ n)
    (y z : LatticeSite d)
    (left : PathIncrements d (s - m)) (right : PathIncrements d (n - u)),
  let E : Set (PathIncrements d (n - m)) := {a |
    pathPosition m n x a ⟨s, hms, hsu.trans hun⟩ = y ∧
    pathPosition m n x a ⟨u, hms.trans hsu, hun⟩ = z ∧
    pathSegmentIncrements m n m s le_rfl hms (hsu.trans hun) a = left ∧
    pathSegmentIncrements m n u n (hms.trans hsu) hun le_rfl a = right}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hp : 0 < pointToPointPartitionFunction p w s u hsu y z)
      (hf : pointToPointPartitionFunction p w s u hsu y z ≠ ∞),
      PMF.map (pathSegmentIncrements m n s u hms hsu hun) (μ.filter E h) =
        pointToPointPolymerMeasure p w s u hsu y z hp hf
) := by
  intro d p w m n hmn x μ hμ s u hms hsu hun y z left right E h
  have hex : ∃ (v : Option (LatticeSite d)) (h0 : tsum (raw p w v m n hmn x) ≠ 0)
      (ht : tsum (raw p w v m n hmn x) ≠ ∞), μ = PMF.normalize (raw p w v m n hmn x) h0 ht := by
    rcases hμ with ⟨hf,rfl⟩ | ⟨v,hp,hf,rfl⟩
    · exact ⟨none,(plane_total p w m n hmn x).trans_ne
        (pointToPlanePartitionFunction_pos p w m n hmn x).ne',
        (plane_total p w m n hmn x).trans_ne hf,rfl⟩
    · exact ⟨some v,hp.ne',hf,rfl⟩
  obtain ⟨v,h0,ht,rfl⟩ := hex
  let e := cuts m s u n hms hsu hun p w
  let F := raw p w v m n hmn x
  let f := fun a => if a = left then pin p w m s hms x y a else 0
  let g := pin p w s u hsu y z
  let r := fun c => if c = right then raw p w v u n hun z c else 0
  have fac : ∀ q, E.indicator F q = f (e q).1 * g (e q).2.1 * r (e q).2.2 := by
    intro q
    have he : q ∈ E ↔ q ∈ positionEvent m s u n hms hsu hun x y z ∧
        (e q).1 = left ∧ (e q).2.2 = right := by
      change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _ ∧ _
      rw [and_assoc]
      rfl
    have hfac : (positionEvent m s u n hms hsu hun x y z).indicator F q =
        pin p w m s hms x y (e q).1 * g (e q).2.1 *
        raw p w v u n hun z (e q).2.2 := factor p w m s u n hms hsu hun x y z v q
    by_cases hl : (e q).1 = left
    · by_cases hr : (e q).2.2 = right
      · simp only [f,r,ite_eq_left hl,ite_eq_left hr,← hfac]
        simp [Set.indicator, he, hl, hr]
      · rw [Set.indicator_of_notMem (fun hq => hr (he.mp hq).2.2)]
        simp [r,hr]
    · rw [Set.indicator_of_notMem (fun hq => hl (he.mp hq).2.1)]
      simp [f,hl]
  obtain ⟨ha,hb,hc,eq⟩ := conditional e F (h0:=h0) (ht:=ht) E h f g r fac
  refine ⟨pos_iff_ne_zero.mpr hb.1,hb.2,?_⟩
  exact middle e ((PMF.normalize F h0 ht).filter E h) (PMF.normalize f ha.1 ha.2)
    (PMF.normalize g hb.1 hb.2) (PMF.normalize r hc.1 hc.2) eq

end
end DirectedPolymer.Internal.LocalizationAndBridges.Proofs
