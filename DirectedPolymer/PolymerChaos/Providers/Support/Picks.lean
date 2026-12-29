module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.Gaps
import Mathlib.Tactic
public import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι u uα uγ
namespace DirectedPolymer.Internal.PolymerChaos.Proofs
public section

open DirectedPolymer.Internal.SpatialMoments
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {p : PMF (LatticeSite d)} {m n : ℕ} {hmn : m ≤ n} {x y : LatticeSite d}
  {g : LatticeSite d → ℝ} {A : Finset (ℕ+ × LatticeSite d)}

open Finset

theorem pick_sum (m n k : ℕ) (F : Finset ℕ → ℝ) :
    ∑ A ∈ (Icc (m+1) n).powersetCard (k+1), F A =
    ∑ r ∈ Icc (m+1) n, ∑ B ∈ (Icc (r+1) n).powersetCard k, F (insert r B) := by
  rw [sum_sigma']
  symm
  have prop {r : ℕ} {B : Finset ℕ} (h : B ∈ (Icc (r+1) n).powersetCard k) :
      ∀ b ∈ B, r < b ∧ b ≤ n := fun b hb => mem_Icc.mp ((mem_powersetCard.mp h).1 hb)
  refine sum_bij (fun z _ => insert z.1 z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r,B⟩ hz
    obtain ⟨hr,hB⟩ := mem_sigma.mp hz
    obtain ⟨hm,hn⟩ := mem_Icc.mp hr
    have h := prop hB
    refine mem_powersetCard.mpr ⟨insert_subset hr (fun b hb => mem_Icc.mpr ?_),?_⟩
    · exact ⟨hm.trans (h b hb).1.le,(h b hb).2⟩
    · rw [card_insert_of_notMem (fun hh => (h _ hh).1.false), (mem_powersetCard.mp hB).2]
  · rintro ⟨r,B⟩ hz ⟨s,C⟩ hw he
    have h := prop (mem_sigma.mp hz).2
    have u := prop (mem_sigma.mp hw).2
    change insert r B = insert s C at he
    have le (r s : ℕ) (C : Finset ℕ) (hh : ∀ b ∈ C, s < b ∧ b ≤ n)
        (h : r ∈ insert s C) : s ≤ r := (mem_insert.mp h).elim (fun e => e.ge) (fun h => (hh r h).1.le)
    have heq := le_antisymm (le s r B h (he.symm ▸ mem_insert_self _ _)) (le r s C u (he ▸ mem_insert_self _ _))
    subst s
    have he' := congrArg (fun A => A.erase r) he
    simp only [erase_insert (show r ∉ B from fun v => (h _ v).1.false),
      erase_insert (show r ∉ C from fun v => (u _ v).1.false)] at he'
    rw [he']
  · intro A ha
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp ha
    have hn := card_pos.mp (show 0 < A.card by omega)
    let r := A.min' hn
    have hr := A.min'_mem hn
    refine ⟨⟨r,A.erase r⟩,mem_sigma.mpr ⟨sub hr,mem_powersetCard.mpr ⟨?_,?_⟩⟩,insert_erase hr⟩
    · intro b hb
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      exact mem_Icc.mpr ⟨lt_of_le_of_ne (A.min'_le b hb) (Ne.symm hne),(mem_Icc.mp (sub hb)).2⟩
    · rw [card_erase_of_mem hr,hc,Nat.add_sub_cancel]

noncomputable abbrev links (K : ℕ → ℕ → ℝ) (m : ℕ) (A : Finset ℕ) :=
  ∏ t ∈ A, K (max m ((A.filter fun s => s < t).sup id)) t

theorem links_insert (K : ℕ → ℕ → ℝ) {m r : ℕ} (hm : m ≤ r) {B : Finset ℕ}
    (hb : ∀ b ∈ B, r < b) :
    links K m (insert r B) = K m r * links K r B := by
  have he : (B.filter fun s => s < r) = ∅ := by
    exact filter_eq_empty_iff.mpr fun b h => (hb b h).not_gt
  unfold links
  rw [prod_insert (fun h => (hb _ h).false)]
  congr 1
  · rw [filter_insert,ite_eq_right (lt_irrefl r),he]; simp
  · refine prod_congr rfl fun b h => ?_
    simp only [filter_insert, hb b h,ite_true,sup_insert,id_eq]
    change K (max m (max r _)) b = _
    rw [← max_assoc,max_eq_right hm]

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
