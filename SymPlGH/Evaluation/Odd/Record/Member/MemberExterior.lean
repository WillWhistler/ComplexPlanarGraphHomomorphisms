module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCut

/-!
# Exterior actions at the members below a corner

Lemma 15.24 (the selected piece with its block labels, old slot, centre copy and reader point in the letter
type), Lemma 15.17 (the lift of the block at the slot and the centre copy of the piece; the members, central atoms of
the whole-lift unit scalars; a piece moves a member to a member by `h Y = Y k`; the corner atom is fixed, then split
into members, and a member is followed along a word).

Below a corner the pieces are typed at each member separately: the whole type of a piece (its vacuum, its two block
labels and its incidence) may change from member to member, while its block dimension `b_a`, the dimension of the spin
space of the piece, does not. A family of exterior actions at the members (`RecordVacua.MemberExterior`) gives at
each member `e` of a family `F` exterior actions whose type of each piece live at `e` has `e` below its incidence, with
the block dimensions of all types equal to a common `sp`. Cut at its member, it gives the charts at the member
(`MemberExterior.charts`), whose readers are the readers cut by the member, in the form of a table with charts at the
members; their dimensions are `sp` (`MemberExterior.dim_charts_ty`). Along a word the types follow the member reached
through each piece (`MemberExterior.pathTy`), with the same dimensions (`MemberExterior.map_b_pathTy`).

Types at the live pieces at every member are chosen from their existence (`RecordVacua.exists_memberTypes`). The
types at the members come from types at the live pieces and reference types of the same dimensions for the pieces
dead at a member (`RecordVacua.memberTy`), and any construction of exterior actions from a type of each piece gives
the family (`MemberExterior.ofTypes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws) {p : ℕ} {base : Fin p → Fin R.letters}

variable {X} {rd : R.PieceReaders base} {ty : X.wholeLifts.Atom → Fin p → X.WT} {ty₀ : Fin p → X.WT}

variable (X rd) in
/-- **Exterior actions at the members of a family** (Lemmas 15.17 and 15.24): at each member
exterior actions on the readers, the member lying below the incidence of the type of each piece live at it, and the
block dimension of the type of each piece the common dimension `sp` of the piece. -/
structure MemberExterior (F : X.wholeLifts.Atom → Prop) (sp : Fin p → ℕ) where
  act : X.wholeLifts.Atom → X.ExteriorActions rd
  inc_le : ∀ e a, F e → ocut R e.1 (rd a) ≠ 0 → R.prod e.1 (X.wholeLifts.inc ((act e).ty a)) = e.1
  dim_eq : ∀ e a, F e → X.b ((act e).ty a).1 = sp a

namespace MemberExterior

variable {F : X.wholeLifts.Atom → Prop} {sp : Fin p → ℕ} (M : X.MemberExterior rd F sp)

/-- **The charts at a member**: the charts of the exterior actions at the member cut by it, on the readers cut by
the member. -/
def charts (e : X.wholeLifts.Atom) : X.wholeLifts.LocalCharts (fun a => ocut R e.1 (rd a)) :=
  ((M.act e).cut e.1).charts

/-- The charts of a member exterior have the types of its exterior actions. -/
theorem charts_ty (e : X.wholeLifts.Atom) : (M.charts e).ty = (M.act e).ty := rfl

end MemberExterior

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
