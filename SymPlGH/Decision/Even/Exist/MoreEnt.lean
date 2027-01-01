module

public import SymPlGH.Decision.Even.Exist.MoreIds3

@[expose] public section

attribute [local simp] Function.swap

/-!
# The identities of the entrance from its laws

Theorem 42.1, test 1 read in the converse direction: at matrices of the augmented shape with its
literals and well-formed entrance roles, the laws of the entrance (`EntLaws`) together with the transposes of the
class vectors make every identity of the entrance hold (`entIds_of_laws`), the converse of `entLaws_of`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {L : List ℝ} {R : EvenRoles} {E : EntRoles}

/-- **The identities of the entrance from its laws** (the converse of `entLaws_of`). -/
theorem entIds_of_laws (hl : (evenAug s lay).Lits L A) (hok : entOK s lay R E = true) {t n : ℕ}
    {cExp : List (List ℕ)} (hlaw : EntLaws s lay R E A t n cExp)
    (htrans : ∀ sh, ∀ S ∈ E.strings sh, ∀ a < strDim R S, ∀ i < lay.P,
      (evenAug s lay).mat A S.2.2 i a = (evenAug s lay).mat A S.2.1 a i) :
    ∀ e ∈ entIds s lay R E t n cExp, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  have hok' := hok
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hN⟩, hZ⟩, hgL⟩, hgR⟩, hsL⟩, hsR⟩, hE⟩, hC⟩, hCi⟩ := hok'
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨hP, -⟩, hH⟩, -⟩, -⟩, -⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hstr : ∀ sh, strOK s lay R E sh = true → (E.strings sh).length = lay.N ∧ ∀ S ∈ E.strings sh,
      (∀ a ∈ S.1, a.1 < R.letters.length) ∧
      ((evenAug s lay).rows S.2.1 = strDim R S ∧ (evenAug s lay).cols S.2.1 = lay.P) ∧
      ((evenAug s lay).rows S.2.2 = lay.P ∧ (evenAug s lay).cols S.2.2 = strDim R S) ∧
      ∀ a < strDim R S, (evenAug s lay).rows (R.unitSlots (strDim R S) a) = strDim R S ∧
        (evenAug s lay).cols (R.unitSlots (strDim R S) a) = 1 ∧
        (evenAug s lay).mat A (R.unitSlots (strDim R S) a) = unitCol (strDim R S) a := by
    intro sh hs
    simp only [strOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
    refine ⟨hs.1, fun S hS => ?_⟩
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs.2 S hS
    exact ⟨h1, slotSize_aug h2, slotSize_aug h3, fun a ha => unitSlot_aug hl (h4 a (List.mem_range.2 ha))⟩
  have hsh : ∀ sh, strOK s lay R E sh = true := fun sh => by cases sh <;> assumption
  have strIds_ok : ∀ sh, ∀ S ∈ E.strings sh, ∀ e ∈ strIds s lay R sh S,
      PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
    intro sh S hS e he
    obtain ⟨hW, hV, hVT, hw⟩ := (hstr sh (hsh sh)).2 S hS
    rcases List.mem_append.1 he with he | he
    · obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
      have hi' := List.mem_range.1 hi
      exact (Costate.costate_iff hP hu R.dim (R.slot sh) S.1 (slotSizes_of_rolesOK hR hW sh) hi' hVT
        (V := S.2.1) (fun a ha => htrans sh S hS a ha i hi')).mpr
        (hlaw.matched sh S hS i hi') e he
    · exact transIds_of_laws hu hw hV hVT (htrans sh S hS) e he
  have hlenL := (hstr false hsL).1
  have hlenR := (hstr true hsR).1
  have mR := str_mem hlenR hN
  have mL := str_mem hlenL hN
  obtain ⟨-, -, hVTR, -⟩ := (hstr true hsR).2 _ mR
  obtain ⟨-, -, hVTL, -⟩ := (hstr false hsL).2 _ mL
  intro e he
  simp only [entIds, List.mem_append] at he
  rcases he with (((((he | he) | he) | he) | he) | he)
  · exact zetaIds_of_laws hu (slotSize_aug hH) (slotSize_aug hZ) hlaw.zeta e he
  · exact gaugeIds_of_laws hu (slotSize_aug hgL) (hlaw.gauge false) e he
  · exact gaugeIds_of_laws hu (slotSize_aug hgR) (hlaw.gauge true) e he
  · obtain ⟨S, hS, he⟩ := List.mem_flatMap.1 he
    exact strIds_ok false S hS e he
  · obtain ⟨S, hS, he⟩ := List.mem_flatMap.1 he
    exact strIds_ok true S hS e he
  · refine edgeIds_of_laws hu (slotSize_aug hgL) (slotSize_aug hgR) hVTR hVTL (slotSize_aug hE) (slotSize_aug hC)
      (slotSize_aug hCi) (slotSize_aug hH) hlaw.einv (fun x hx y hy => ?_) e he
    rw [← hlaw.edge x hx y hy]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [htrans true _ mR a (Finset.mem_range.1 ha) y hy, htrans false _ mL b (Finset.mem_range.1 hb) x hx]

end SymPlGH.Decision.Even.Exist
