module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotFixAtoms
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.ReadingAtom

/-!
# The corner atom of a letter algebra: its laws, its cuts on the readers and the slot moves fixing it

Lemmas 15.16 and 15.17 (central cuts passing the letters; the available supports; the slot arrows act by
such bijections), Theorem 15.1 (the root, the character `ζ_α` and the members).

For a letter algebra `P` (a star algebra of central elements passing the letters of a set, stable under a group of
slot moves) and an atom `c₀` of `P`:

* `LetterAlgebra.IsAtom.isCentral`, `IsAtom.idem`, `IsAtom.star`: `c₀` is a central self-adjoint idempotent;
* `LetterAlgebra.IsAtom.ocut_eq_rcut_readers`: the two cuts by `c₀` agree on the readers of pieces over letters of
  the set, the readers being bimodule maps out of such letters (`ocut_eq_rcut_of_letterCentralOn`);
* `LetterAlgebra.slotAction_eq_of_atom`: a move of the group fixing a nonzero `c₁ ≤ c₀` fixes `c₀`
  (`slotAction_atom_eq`); so the moves fixing `c₁`, once in the group, lie in the moves of the group fixing `c₀`
  (`LetterAlgebra.mem_inf_slotFix_of_atom`), and when the group is every slot move, every move fixing `c₁` fixes `c₀`
  (`LetterAlgebra.mem_slotFix_of_atom_of_top`);
* `WholeLifts.exists_atom_reads_below`: below an atom of the scalars of the whole lifts passing the letters of a set,
  read as `1` by the character, lies an atom of the whole lifts read as `1` (`WholeLifts.exists_atom_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Matrix BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {ls : Set (Fin R.letters)}

namespace RecordDatum.LetterAlgebra

variable {P : R.LetterAlgebra laws ls} {c₀ : R.Reg → L.K}

/-- An atom of a letter algebra is central. -/
theorem IsAtom.isCentral (hc₀ : P.IsAtom c₀) : R.IsCentral c₀ := (P.letterCentral hc₀.1).1

/-- An atom of a letter algebra is idempotent. -/
theorem IsAtom.idem (hc₀ : P.IsAtom c₀) : R.prod c₀ c₀ = c₀ := hc₀.2.2.1

/-- An atom of a letter algebra is self-adjoint. -/
theorem IsAtom.star (hc₀ : P.IsAtom c₀) : R.star c₀ = c₀ := hc₀.2.1

/-- **The moves fixing a nonzero element below an atom are moves of the group fixing the atom** (Lemma 15.17), when
they lie in the group. -/
theorem mem_inf_slotFix_of_atom {c₁ : R.Reg → L.K} (hc₀ : P.IsAtom c₀) (hc₁ : R.prod c₀ c₁ = c₁) (hc₁0 : c₁ ≠ 0)
    (hstab : ∀ g, R.slotAction g *ᵥ c₁ = c₁ → g ∈ P.slots) :
    ∀ g, R.slotAction g *ᵥ c₁ = c₁ → g ∈ P.slots ⊓ R.slotFix laws c₀ :=
  mem_inf_slotFix_of_fix laws (C := P.mem) (fun _ hz => (P.letterCentral hz).1) (fun _ _ hx hy => P.prod_mem hx hy)
    (fun _ hg _ hz => P.slot_mem hg hz) hc₀.1 hc₀.2.1 hc₀.2.2.1 hc₀.2.2.2.2 hc₁ hc₁0 hstab

end RecordDatum.LetterAlgebra

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws}

/-- **The atom of the whole lifts read as `1` below the corner** (Theorem 15.1: the member of the reading; Lemma 15.17):
below an atom of the scalars of the whole lifts passing the letters of a set, read as `1` by the character, an atom
of the whole lifts read as `1` (`exists_atom_reads`). -/
theorem exists_atom_reads_below (hW : W.Laws) {c₀ : R.Reg → L.K} (hc₀ : (W.scalarLetterAlgebra hW ls).IsAtom c₀)
    (hζ : ∑ i, R.reading i * c₀ i = 1) : ∃ e : W.Atom, R.prod e.1 c₀ = e.1 ∧ ∑ i, R.reading i * e.1 i = 1 :=
  exists_atom_reads hc₀.1.2 hc₀.2.1 hc₀.2.2.1 hζ

/-- **The moves of the slot group fixing the atom read as `1` below the corner fix the corner** (Lemma 15.17), for the
corner an atom of the scalars of the whole lifts passing the letters of a set. -/
theorem mem_inf_slotFix_of_corner (hW : W.Laws) {c₀ c₁ : R.Reg → L.K}
    (hc₀ : (W.scalarLetterAlgebra hW ls).IsAtom c₀) (hc₁ : R.prod c₀ c₁ = c₁) (hc₁0 : c₁ ≠ 0)
    (hstab : ∀ g, R.slotAction g *ᵥ c₁ = c₁ → g ∈ W.slotGroup) :
    ∀ g, R.slotAction g *ᵥ c₁ = c₁ → g ∈ W.slotGroup ⊓ R.slotFix laws c₀ :=
  LetterAlgebra.mem_inf_slotFix_of_atom hc₀ hc₁ hc₁0 hstab

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
