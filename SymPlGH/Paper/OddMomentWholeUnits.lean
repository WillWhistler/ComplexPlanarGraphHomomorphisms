module

public import SymPlGH.Decision.Spaces.Pair.CentralUnits
public import SymPlGH.Decision.Spaces.Pair.CornerSum

/-!
# The central unit components of the scalars

Section 43 (the scalars of a family split along their central components). The unit of a family whose maps
between strings are finite dimensional is the orthogonal sum of finitely many central unit components
(`exists_centralComponents`): the simple units of the unit fall into classes, the class of a simple unit being the
intersection of all sets of simple units with a central sum that contain it; the sums over the classes are central
unit components, pairwise orthogonal, with sum `1`. The components are separated (`centralComponents_sep`): no
object has a nonzero part between two of them.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

theorem isCentralUnit_sub {f g : 𝟙_ C ⟶ 𝟙_ C} (hf : IsCentralUnit f) (hg : IsCentralUnit g) :
    IsCentralUnit (f - g) := fun Y => by
  have e : f - g = f + (-1 : ℂ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e, unitLeftAct_add, unitRightAct_add, unitLeftAct_smul, unitRightAct_smul, hf Y, hg Y]

variable (rows : ∀ A : C, d.RowState A) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

include rows fin in
/-- **The unit is the orthogonal sum of finitely many central unit components.** -/
theorem exists_centralComponents :
    ∃ (n : ℕ) (c : Fin n → (𝟙_ C ⟶ 𝟙_ C)), (∀ κ, CentralUnit d (c κ)) ∧
      (∀ κ κ', κ ≠ κ' → c κ ≫ c κ' = 0) ∧ ∑ κ, c κ = 𝟙 (𝟙_ C) := by
  classical
  obtain ⟨k, o, hs, horth, hsum, -⟩ := exists_simpleUnits rows fin
  have hoo : ∀ i j, o i ≫ o j = if i = j then o i else 0 := fun i j => by
    split_ifs with h
    · subst h; exact (hs i).proj.idem
    · exact horth i j h
  have hprod : ∀ (A B : Finset (Fin k)), (∑ i ∈ A, o i) ≫ (∑ j ∈ B, o j) = ∑ i ∈ A ∩ B, o i := by
    intro A B
    rw [Preadditive.sum_comp]
    rw [← Finset.sum_filter_add_sum_filter_not A (fun i => i ∈ B)]
    have h1 : ∀ i ∈ A.filter (fun i => i ∈ B), o i ≫ ∑ j ∈ B, o j = o i := fun i hi => by
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · rw [hoo, ite_eq_left rfl]
      · intro j _ hj; rw [hoo, ite_eq_right (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_filter.mp hi).2 h
    have h2 : ∀ i ∈ A.filter (fun i => i ∉ B), o i ≫ ∑ j ∈ B, o j = 0 := fun i hi => by
      rw [Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j hj => by
        rw [hoo, ite_eq_right]; rintro rfl; exact (Finset.mem_filter.mp hi).2 hj
    rw [Finset.sum_congr rfl h1, Finset.sum_eq_zero h2, add_zero, Finset.filter_mem_eq_inter]
  -- the sets with a central sum
  let good : Finset (Finset (Fin k)) := Finset.univ.filter fun S => IsCentralUnit (∑ i ∈ S, o i)
  have hgood : ∀ S, S ∈ good ↔ IsCentralUnit (∑ i ∈ S, o i) := fun S => by simp [good]
  -- the class of a simple unit
  let cls : Fin k → Finset (Fin k) := fun i => (good.filter (fun S => i ∈ S)).inf id
  have hinf : ∀ (T : Finset (Finset (Fin k))), (∀ S ∈ T, S ∈ good) → T.inf id ∈ good := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.inf_empty, hgood, show (⊤ : Finset (Fin k)) = Finset.univ from rfl, hsum]
      exact isCentralUnit_id
    | insert a T ha ih =>
      intro hT
      rw [Finset.inf_insert, id, hgood, ← hprod]
      exact ((hgood a).1 (hT a (Finset.mem_insert_self a T))).comp
        ((hgood _).1 (ih fun S hS => hT S (Finset.mem_insert_of_mem hS)))
  have hcls_good : ∀ i, cls i ∈ good := fun i => hinf _ fun S hS => (Finset.mem_filter.mp hS).1
  have hcls_le : ∀ i S, S ∈ good → i ∈ S → cls i ⊆ S := fun i S hS hi =>
    Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hS, hi⟩)
  have hself : ∀ i, i ∈ cls i := fun i => by
    have : ∀ S ∈ good.filter (fun S => i ∈ S), i ∈ id S := fun S hS => (Finset.mem_filter.mp hS).2
    exact Finset.mem_inf.mpr this
  -- the complement of a set with a central sum has a central sum
  have hcompl : ∀ S, S ∈ good → Sᶜ ∈ good := fun S hS => by
    rw [hgood] at hS ⊢
    have e : ∑ i ∈ Sᶜ, o i = 𝟙 (𝟙_ C) - ∑ i ∈ S, o i := by
      rw [← hsum, ← Finset.sum_compl_add_sum S, add_sub_cancel_right]
    rw [e]; exact isCentralUnit_sub isCentralUnit_id hS
  have hsame : ∀ i j, j ∈ cls i → cls j = cls i := by
    intro i j hj
    have hij : cls j ⊆ cls i := Finset.le_inf fun S hS => by
      obtain ⟨hSg, hiS⟩ := Finset.mem_filter.mp hS
      exact hcls_le j S hSg (hcls_le i S hSg hiS hj)
    have hi : i ∈ cls j := by
      refine Finset.mem_inf.mpr fun S hS => ?_
      obtain ⟨hSg, hjS⟩ := Finset.mem_filter.mp hS
      by_contra hiS
      have := hcls_le i Sᶜ (hcompl S hSg) (Finset.mem_compl.mpr hiS) hj
      exact (Finset.mem_compl.mp this) hjS
    have hji : cls i ⊆ cls j := Finset.le_inf fun S hS => by
      obtain ⟨hSg, hjS⟩ := Finset.mem_filter.mp hS
      exact hcls_le i S hSg (hcls_le j S hSg hjS hi)
    exact Finset.Subset.antisymm hij hji
  -- the components
  let I : Finset (Finset (Fin k)) := Finset.univ.image cls
  let c0 : I → (𝟙_ C ⟶ 𝟙_ C) := fun κ => ∑ i ∈ κ.1, o i
  have hmemI : ∀ κ : I, ∃ i, κ.1 = cls i := fun κ => by
    obtain ⟨i, -, h⟩ := Finset.mem_image.mp κ.2; exact ⟨i, h.symm⟩
  have hdisj : ∀ κ κ' : I, κ ≠ κ' → Disjoint κ.1 κ'.1 := by
    intro κ κ' hne
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨i, hi⟩ := hmemI κ
    obtain ⟨i', hi'⟩ := hmemI κ'
    rw [hi] at hj; rw [hi'] at hj'
    exact hne (Subtype.ext (by rw [hi, hi', ← hsame i j hj, hsame i' j hj']))
  have hcen : ∀ κ : I, CentralUnit d (c0 κ) := by
    intro κ
    obtain ⟨i, hi⟩ := hmemI κ
    have hc : c0 κ = ∑ j ∈ cls i, o j := by simp only [c0, hi]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hc, hprod, Finset.inter_self]
    · rw [hc, map_sum]; exact Finset.sum_congr rfl fun j _ => (hs j).proj.sa
    · intro h0
      apply (hs i).ne_zero
      have e : o i ≫ c0 κ = o i := by
        rw [hc, Preadditive.comp_sum, Finset.sum_eq_single i]
        · rw [hoo, ite_eq_left rfl]
        · intro j _ hj; rw [hoo, ite_eq_right (Ne.symm hj)]
        · intro h; exact absurd (hself i) h
      rw [← e, h0, Limits.comp_zero]
    · rw [hc]; exact (hgood _).1 (hcls_good i)
    · intro f hf
      obtain ⟨a, rfl⟩ := eq_sum_simpleUnits hs hsum f
      refine ⟨a i, ?_⟩
      have hall : ∀ j ∈ cls i, a j = a i := by
        intro j hj
        have hE := isCentralUnit_eigen hs horth hsum a hf (a i)
        have hsub := hcls_le i _ ((hgood _).2 hE) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        exact (Finset.mem_filter.mp (hsub hj)).2
      have hcf : c0 κ ≫ (∑ j, a j • o j) = ∑ j ∈ cls i, a j • o j := by
        rw [hc, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Preadditive.comp_sum, Finset.sum_eq_single j]
        · rw [Linear.comp_smul, hoo, ite_eq_left rfl]
        · intro l _ hl; rw [Linear.comp_smul, hoo, ite_eq_right (Ne.symm hl), smul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [← Category.assoc, hcf, Preadditive.sum_comp, hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Linear.smul_comp, Preadditive.comp_sum, Finset.sum_eq_single j, hoo, ite_eq_left rfl, hall j hj]
      · intro l _ hl; rw [hoo, ite_eq_right (Ne.symm hl)]
      · intro h; exact absurd hj h
  have horth' : ∀ κ κ' : I, κ ≠ κ' → c0 κ ≫ c0 κ' = 0 := fun κ κ' hne => by
    simp only [c0]
    rw [hprod, Finset.disjoint_iff_inter_eq_empty.mp (hdisj κ κ' hne), Finset.sum_empty]
  have hsum' : ∑ κ, c0 κ = 𝟙 (𝟙_ C) := by
    rw [← hsum]
    have hcover : I.biUnion id = Finset.univ := by
      refine Finset.eq_univ_of_forall fun j => Finset.mem_biUnion.mpr ⟨cls j, ?_, hself j⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    rw [← hcover, Finset.sum_biUnion]
    · exact (Finset.sum_coe_sort I (fun S => ∑ i ∈ id S, o i))
    · intro S hS S' hS' hne
      exact hdisj ⟨S, hS⟩ ⟨S', hS'⟩ (fun h => hne (congrArg Subtype.val h))
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun κ => c0 (e.symm κ), fun κ => hcen _, fun κ κ' hne => horth' _ _
    (fun h => hne (e.symm.injective h)), ?_⟩
  rw [← hsum']
  exact Equiv.sum_comp e.symm c0

/-- **Central unit components are separated**: no object has a nonzero part between two orthogonal central
units. -/
theorem centralComponents_sep {n : ℕ} {c : Fin n → (𝟙_ C ⟶ 𝟙_ C)} (hc : ∀ κ, CentralUnit d (c κ))
    (horth : ∀ κ κ', κ ≠ κ' → c κ ≫ c κ' = 0) : CornerSep c := by
  intro κ κ' hne X
  have e : ract (c κ') X = lact (c κ') X := ((hc κ').central X).symm
  rw [e]
  change unitLeftAct (c κ) X ≫ unitLeftAct (c κ') X = 0
  rw [← unitLeftAct_comp, horth κ κ' hne, unitLeftAct_zero]

end SymPlGH.Paper.OddMoment
