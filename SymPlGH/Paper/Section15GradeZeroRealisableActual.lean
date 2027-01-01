module

public import SymPlGH.Paper.Section15GradeZeroRealisable
public import SymPlGH.Paper.Section15GradeZeroProjectionStrings

/-!
# Lemma 15.30: the part of grade zero of a string is realisable

`gradeZeroProj_actual`: **the projection `P_X` onto the part of grade zero of a string of fine classes of both
sides and their duals is realisable on the string** (the `actual` field of `GradeZeroString`): it is
realisable up to a nonzero scalar (`gradeZeroProj_scaled`) and idempotent (`gradeZeroProj_idem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- **Lemma 15.30, realisability**: `P_X` is realisable on every string of fine classes of both sides and
their duals. -/
theorem gradeZeroProj_actual (L : List FineLetter) :
    gradeZeroProj d L ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L)
      (stringChart d L) :=
  gradeZeroProj_actual_of_idem d L (gradeZeroProj_idem d L)

end SymPlGH.Paper.Section15Steps
