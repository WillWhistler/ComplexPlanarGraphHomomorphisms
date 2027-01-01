module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLineTables
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwist

/-!
# The labels and the pieces moved by a slot permutation (Lemma 13.27)

Lemma 13.27 (the slot line `L_g` of a segment; a reader moved by the slot permutation,
`W_g (1 ⊗ Θ_i) = (Θ_{g(i)} ⊗ 1) W_g`), Lemma 15.17 (the spin spaces and parities of the pieces).

A relabelling of an expression moves its slot labels by a map `φ` and the reader slot of each reader by a map `ψ a`
of its letter (`Expr.Labels.mapL`). A slot permutation `g` moves the labels by conjugation and the reader slots of a
letter by `g` at its sort (`VerificationInput.movedLabels`); it keeps the letters of a word of pieces
(`VerificationInput.map_base_map_pieceTw`), and it keeps the spins and parities of the pieces when they are given by
the letter (`VerificationInput.slotKept_of_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The labels of an expression moved by a map of the slot labels and maps of the reader slots.** -/
def Labels.mapL (φ : G → G) (ψ : ∀ a, Fin (readers a) → Fin (readers a)) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Labels G readers e → Labels G readers e
  | _, _, .coupon _, g => φ g
  | _, _, .id _, g => φ g
  | _, _, .read a, ℓ => (φ ℓ.1, ψ a ℓ.2)
  | _, _, .comp f g, ℓ => (φ ℓ.1, Labels.mapL φ ψ f ℓ.2.1, Labels.mapL φ ψ g ℓ.2.2)
  | _, _, .tensor f g, ℓ => (φ ℓ.1, Labels.mapL φ ψ f ℓ.2.1, Labels.mapL φ ψ g ℓ.2.2)

end Expr

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

variable {I}

/-- The reader slots of a letter moved by a slot permutation. -/
def slotMove (g : R.Perms) (a : Fin R.letters) (i : Fin (R.readerCount a)) : Fin (R.readerCount a) :=
  R.readerAct g a i

/-- **The labels of an expression moved by a slot permutation**: the slot labels conjugated by `g`, the reader
slots moved by `g`. -/
abbrev movedLabels (g : R.Perms) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : Expr.Labels R.Perms R.readerCount e :=
  Expr.Labels.mapL (fun h => g * h * g⁻¹) (slotMove g) e ℓ

variable (I)

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
