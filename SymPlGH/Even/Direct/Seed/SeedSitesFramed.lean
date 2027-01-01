module

public import SymPlGH.Even.Direct.Seed.SeedSiteDegree
public import SymPlGH.Even.Direct.Seed.SeedNormalStates
public import SymPlGH.Even.Direct.Seed.SeedDesign

/-!
# Every site of a framed input is a legal placement

Section 14: a site of half-degree `m` carries marks whose grades
sum to `2m` modulo the order of its shore, and whose fields have a nonzero product at some colour. For an input of the
even evaluator (`Input D`): the half-degree is the number of black darts, at least one (`seed_live`); twice it is the
degree (`two_mul_siteBlacks`), which the residue law of the input matches with the grades of the marks; and the
zero-state test leaves a colour where the product of the fields is nonzero. So every site is a legal placement for
the fields, grades and orders of the framed datum (`sitesLegal_framed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.TwoSorted SymPlGH.Record

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- The framed grade on the left is the left grade of the palette. -/
theorem framedGrade_left_val (m : Fin D.presentation.leftFields.length) :
    framedGrade D false m.val = D.residuePalette.left_grade m := by
  simp [framedGrade, m.isLt]

/-- The framed grade on the right is the right grade of the palette. -/
theorem framedGrade_right_val (m : Fin D.presentation.rightFields.length) :
    framedGrade D true m.val = D.residuePalette.right_grade m := by
  simp [framedGrade, m.isLt]

/-- **Every site is a legal placement** for the framed datum (Section 14). -/
theorem sitesLegal_framed : SitesLegal (D := D) (framedLegal D) := by
  intro x v
  have live : 1 ≤ (siteBlacks x v).length := List.length_pos_iff.mpr (seed_live x v)
  rcases v with i | i
  · refine ⟨live, ?_, ?_⟩
    · change ((((x.val.val.val.val.leftMarks i).map Fin.val).map (framedGrade D false)).sum) % D.residuePalette.leftOrder =
        (2 * (siteBlacks x (Sum.inl i)).length) % D.residuePalette.leftOrder
      rw [List.map_map]
      have e : (framedGrade D false ∘ Fin.val : Fin D.presentation.leftFields.length → ℕ) = D.residuePalette.left_grade :=
        funext framedGrade_left_val
      rw [e]
      exact siteGrade_left x i
    · obtain ⟨a, ha⟩ := siteMarks_nonzero_left x i
      refine ⟨a.val, a.isLt, ?_⟩
      change (((x.val.val.val.val.leftMarks i).map Fin.val).map fun k =>
        ((framedFieldsOf D false).getD k fun _ => 0) a.val).prod ≠ 0
      rw [List.map_map]
      convert ha using 2
      refine List.map_congr_left fun m _ => ?_
      exact colourFields_getD D.presentation.leftFields m a.val a.isLt
  · refine ⟨live, ?_, ?_⟩
    · change ((((x.val.val.val.val.rightMarks i).map Fin.val).map (framedGrade D true)).sum) % D.residuePalette.rightOrder =
        (2 * (siteBlacks x (Sum.inr i)).length) % D.residuePalette.rightOrder
      rw [List.map_map]
      have e : (framedGrade D true ∘ Fin.val : Fin D.presentation.rightFields.length → ℕ) =
          D.residuePalette.right_grade :=
        funext framedGrade_right_val
      rw [e]
      exact siteGrade_right x i
    · obtain ⟨a, ha⟩ := siteMarks_nonzero_right x i
      refine ⟨a.val, a.isLt, ?_⟩
      change (((x.val.val.val.val.rightMarks i).map Fin.val).map fun k =>
        ((framedFieldsOf D true).getD k fun _ => 0) a.val).prod ≠ 0
      rw [List.map_map]
      convert ha using 2
      refine List.map_congr_left fun m _ => ?_
      exact colourFields_getD D.presentation.rightFields m a.val a.isLt

end SymPlGH.Record.Direct
