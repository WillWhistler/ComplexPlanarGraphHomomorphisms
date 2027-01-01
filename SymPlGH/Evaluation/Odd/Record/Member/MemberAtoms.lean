module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceSelectorAtom
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceDiagSupport
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellAtomCover

/-!
# The members: atoms of the scalars of the whole lifts (Lemma 15.17)

Lemma 15.17 (the members: atoms of the whole-lift unit scalars), Lemma 15.17
(each piece typed at a member; the block index transported), Lemma 15.16.

A member `e` (an atom of the scalars of the whole lifts, `WholeLifts.IsAtom`) cuts every self-adjoint idempotent scalar
to zero or to itself (`WholeLifts.IsAtom.prod_zero_or_self`); in particular every self-adjoint idempotent of the scalars
passing the letters of a set is a scalar on it (`WholeLifts.IsAtom.exists_smul_of_mem`). So, at a member, a selected
piece fixed by the cut unit of a block has the support of the block above the member
(`RecordVacua.prod_s_of_diag_left_of_dichotomy`, `_right_`), and a member below an incidence lies below the incidence of
a diagonal type when the supports of a position sum to a nonzero multiple of the unit
(`RecordVacua.exists_type_below_member_of_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace WholeLifts

variable {W : R.WholeLifts laws}

end WholeLifts

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **A selected piece fixed by the cut unit of a block through a left action has the support of the block above a
central `c` which cuts the support to zero or to itself** (Lemma 15.17). -/
theorem prod_s_of_diag_left_of_dichotomy {c : R.Reg → L.K} (hcc : R.IsCentral c) (v : X.V) (k : X.ι v)
    (hd : R.prod c (X.s v k) = 0 ∨ R.prod c (X.s v k) = c) {u w : List (Fin R.letters)}
    {φ : R.OMap u w} (hφ : R.OBimod laws φ) (hφi : ocomp laws (oadj laws φ) φ = oid laws u) {rd : R.OMap u u}
    (hrd : R.OBimod laws rd) (hne : ocut R c rd ≠ 0) (F : X.rH v ⊗ (⟨w⟩ : WordCat laws) ⟶ ⟨w⟩)
    (hdiag : (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) ≫ (λ_ _).inv ≫
        ((X.rU v ≫ X.rQ v k) ▷ _) ≫ F = wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) :
    R.prod c (X.s v k) = c := by
  have hsc := X.s_central v k
  have habs : Chains.unitLeft (X.sW v k) (⟨w⟩ : WordCat laws) ≫ wordRd laws (oadj laws φ) ≫
      wordRd laws (ocut R c rd) ≫ wordRd laws φ =
      wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ := by
    conv_lhs => rw [← hdiag]
    rw [← Category.assoc (Chains.unitLeft _ _), Chains.unitLeft_natural, Category.assoc,
      X.unitLeft_sW_unitQ_left v k F, hdiag]
  have he := ocut_eq_of_unitLeft_conj hφ hφi hrd hcc hsc habs
  rw [prod_comm_of_central hsc] at he
  rcases hd with h0 | h1
  · rw [h0, ocut_zero_left] at he
    exact absurd he hne
  · exact h1

/-- **A selected piece fixed by the cut unit of a block through a right action has the support of the block above a
central `c` which cuts the support to zero or to itself** (Lemma 15.17). -/
theorem prod_s_of_diag_right_of_dichotomy {c : R.Reg → L.K} (hcc : R.IsCentral c) (v : X.V) (k : X.ι v)
    (hd : R.prod c (X.s v k) = 0 ∨ R.prod c (X.s v k) = c) {u w : List (Fin R.letters)}
    {φ : R.OMap u w} (hφ : R.OBimod laws φ) (hφi : ocomp laws (oadj laws φ) φ = oid laws u) {rd : R.OMap u u}
    (hrd : R.OBimod laws rd) (hne : ocut R c rd ≠ 0) (F : (⟨w⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨w⟩)
    (hdiag : (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) ≫ (ρ_ _).inv ≫
        (_ ◁ (X.rU v ≫ X.rQ v k)) ≫ F = wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) :
    R.prod c (X.s v k) = c := by
  have hsc := X.s_central v k
  have habs : Chains.unitLeft (X.sW v k) (⟨w⟩ : WordCat laws) ≫ wordRd laws (oadj laws φ) ≫
      wordRd laws (ocut R c rd) ≫ wordRd laws φ =
      wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ := by
    conv_lhs => rw [← hdiag]
    rw [← Category.assoc (Chains.unitLeft _ _), Chains.unitLeft_natural, Category.assoc,
      X.unitLeft_sW_unitQ_right v k F, hdiag]
  have he := ocut_eq_of_unitLeft_conj hφ hφi hrd hcc hsc habs
  rw [prod_comm_of_central hsc] at he
  rcases hd with h0 | h1
  · rw [h0, ocut_zero_left] at he
    exact absurd he hne
  · exact h1

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
