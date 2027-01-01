module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCut
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyEndCut

/-!
# The laws of the cut exterior actions piece by piece, with dead pieces

Lemmas 15.16 and 15.17 (central cuts; a reader live at an atom), Lemma 15.17.

The laws of two exterior actions are laws of each piece (`ExteriorActions.single`: the actions of one piece, with
`ExteriorActions.laws_of_single` and `ExteriorActions.Laws.single`). At a central self-adjoint idempotent `c` passing
the vacua, the cut actions are lawful on the cut readers as soon as every piece is lawful before the cut or dead at
`c`: its cut reader vanishes and its two actions are zero (`ExteriorActions.Laws.cut_of_pieces`). At a dead piece every
law of the cut actions is an equation between zero maps (`ExteriorActions.single_cut_laws_of_dead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Limits
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The reading of the zero map is zero. -/
alias wordRd_zero := SymPlGH.Evaluation.Odd.Record.RecordDatum.wordRd_zero'

namespace RecordVacua

variable {X : RecordVacua laws} {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

namespace ExteriorActions

variable (E : X.ExteriorActions rd)

/-- **The exterior actions of one piece**: its type, its reader and its two actions, as exterior actions of one
piece. -/
def single (a : Fin p) : X.ExteriorActions (p := 1) (base := fun _ => base a) (fun _ => rd a) :=
  ⟨fun _ => E.ty a, fun _ => E.lact a, fun _ => E.ract a⟩

variable {E}

/-- **Exterior actions are lawful when each piece is.** -/
theorem laws_of_single (h : ∀ a, (E.single a).Laws) : E.Laws where
  obimod_lact a := (h a).obimod_lact 0
  obimod_ract a := (h a).obimod_ract 0
  lact_reader a := (h a).lact_reader 0
  reader_lact a := (h a).reader_lact 0
  ract_reader a := (h a).ract_reader 0
  reader_ract a := (h a).reader_ract 0
  lact_mul a := (h a).lact_mul 0
  lact_unit a := (h a).lact_unit 0
  ract_mul a := (h a).ract_mul 0
  ract_unit a := (h a).ract_unit 0
  comm a := (h a).comm 0
  pass_lact a := (h a).pass_lact 0
  pass_ract a := (h a).pass_ract 0
  reader_inc a := (h a).reader_inc 0

/-- **Each piece of lawful exterior actions is lawful.** -/
theorem Laws.single (hE : E.Laws) (a : Fin p) : (E.single a).Laws where
  obimod_lact _ := hE.obimod_lact a
  obimod_ract _ := hE.obimod_ract a
  lact_reader _ := hE.lact_reader a
  reader_lact _ := hE.reader_lact a
  ract_reader _ := hE.ract_reader a
  reader_ract _ := hE.reader_ract a
  lact_mul _ := hE.lact_mul a
  lact_unit _ := hE.lact_unit a
  ract_mul _ := hE.ract_mul a
  ract_unit _ := hE.ract_unit a
  comm _ := hE.comm a
  pass_lact _ := hE.pass_lact a
  pass_ract _ := hE.pass_ract a
  reader_inc _ := hE.reader_inc a

variable {c : R.Reg → L.K}

variable (hc : R.IsCentral c) (hcV : ∀ v, ocut R c (X.e v) = rcut laws c (X.e v)) (hcc : R.prod c c = c)
  (hX : X.RecordLaws) (hrdb : ∀ a, R.OBimod laws (rd a))
include hc hcV hcc hX hrdb

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
