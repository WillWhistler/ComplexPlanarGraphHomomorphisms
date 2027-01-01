module

public import SymPlGH.Even.Direct.Route.RouteCapReads
public import SymPlGH.Even.Direct.Route.RouteTypedOracle
public import SymPlGH.Even.Direct.Replay.ReplayOracleReading
public import SymPlGH.Even.Direct.Route.RouteTDBase
public import SymPlGH.Even.Direct.CupDiagDatum
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The dual letters of the readings of the route keep the sorts and the starts of their letters

The diagonal rule (moving a selection through the bend gives
the dual selection at the same slot), Lemmas 14.34 and 14.37, at the typed datum (Lemmas 14.24 and 14.37).

A start reading reads the start of a label at a letter as the residue of one number modulo the reader count of the
letter, so it reads one value at a letter and at a dual letter of the same sort (`startReading_start_dualAt`). The
reading at the typed datum reads the start of a label at a typed letter at its untyped letter, so its dual letters
keep the sorts and the starts of their letters when the untyped letter of a dual typed letter is the dual of the
untyped letter and the untyped reading has one start at a letter and its dual (`dualStarts_tdReading`): the
hypothesis `DualStarts` of the diagonal of the read caps and of the strips. At the route both readings are those of
the typed datum over a start reading of the datum of the route (`dualStarts_routeTD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-- **The dual letters of the reading at the typed datum keep the sorts and the starts of their letters** when the
datum letter of a dual typed letter is a dual of its datum letter of one sort, the untyped letter of a dual is the
dual of the untyped letter, and the untyped reading has one start at a letter and at its dual. -/
theorem dualStarts_tdReading {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] (D₀ : DecoReading R₀)
    (loT : Letter → Fin RT.letters) (untyped : Fin RT.letters → Fin R₀.letters)
    (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (Pd : DecoProgram)
    (act : H → RT.Perms → RT.Perms) (κ : ℕ → H) (dualT : Fin RT.letters → Fin RT.letters)
    (dual₀ : Fin R₀.letters → Fin R₀.letters) (hlo : ∀ y, loT (dualLetter y) = dualT (loT y))
    (hsort : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hun : ∀ a, untyped (dualT a) = dual₀ (untyped a))
    (hD₀ : ∀ lab a, (D₀.start lab (dual₀ a) : ℕ) = D₀.start lab a) :
    DualStarts (tdReading D₀ loT untyped hcount vals Pd act κ) :=
  dualStarts_of_dualAt dualT hlo hsort fun lab a => by
    simp only [tdReading, Fin.val_cast]
    have h := hD₀ lab (untyped a)
    rw [← hun a] at h
    exact h

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

end Route

end SymPlGH.Record.Direct
