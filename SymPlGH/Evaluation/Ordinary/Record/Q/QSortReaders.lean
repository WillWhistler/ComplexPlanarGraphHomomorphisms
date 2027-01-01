module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QStepCodes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLaw

/-!
# Codes whose readers are on the sort letters

See Lemma 17.27.

The readers of a compiled expression sit on the sort letters. A code atom has its readers on the sort letters
(`SortReaders`) when, at the atom of a reader, the letter of the reader is a sort letter: every code atom of a coupon
(`sortReaders_coupon`) and every code atom of a cup (`sortReaders_cup`) does.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)

/-- **A code atom has its readers on the sort letters**: at the atom of a reader the letter of the reader is a sort
letter. -/
def SortReaders (o : QCodeAtom (withReaders T.signature).coupons T.letters (1 + 2 * N)) : Prop :=
  ∀ x : Fin T.letters, o.1 = Fin.castAdd T.letters (Fin.natAdd T.signature.coupons x) → IsSortT ρ x

/-- The code atom of a cup has its readers on the sort letters. -/
theorem sortReaders_cup (o : QCodeAtom (withReaders T.signature).coupons T.letters (1 + 2 * N))
    (a : Fin T.letters) (h : o.1 = Fin.natAdd (withReaders T.signature).coupons a) : SortReaders ρ o := by
  intro x hx
  have := congrArg Fin.val (h.symm.trans hx)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  have := x.isLt
  omega

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
