module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QKeyedStrandData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedImpl

/-!
# The key sets of the gates through implementers, type Q

See Lemma 17.27.

Through the implementers of their gates the matrix parts of the gates are keyed at more than their carriers: an edge
and a line exchange at their reversal pairs or the row and column of their `X` (`cutEdgeKeys`, `cutExchKeys`), the
insertion of an even field at the row and the column of its `A` and its line (`CutEvenKeys`), that of an odd field at
the row and the column of its `X` and its multiplicity strand (`CutOddKeys`), an odd leaf at its multiplicity strand and
the letter it pairs (`CutLeafKeys`). The matrix parts read off at these keys are the key blocks of a family of matrix
parts at tag lists with these key sets (`qTagKeyBlocksW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

section Keys

variable {N : ℕ}

/-- **The keys of the insertion of an even field through its implementers**: the row and the column of its `A` and
the line. -/
def CutEvenKeys (_ : Fin N) (j : Fin 3) : Prop := j = 1 ∨ j = 0 ∨ j = 2

/-- **The keys of the insertion of an odd field through its implementers**: the row and the column of its `X` against
those of the `A` after the line, and the multiplicity strand of the `X`. -/
def CutOddKeys (_ : Fin N) (_ : Bool) (j : Fin 4) : Prop := j = 1 ∨ j = 3 ∨ j = 2

/-- **The keys of an odd leaf through its implementer**: its multiplicity strand and the letter pairing the column and
the row of its `X`. -/
def CutLeafKeys (_ : Fin N) (_ : Bool) (j : Fin 3) : Prop := j = 1 ∨ j = 2

/-- The even field keys at the cut hold at the carrier position `0`. -/
theorem cutEvenKeys_carrier (r : Fin N) : CutEvenKeys r 0 := Or.inr (Or.inl rfl)

/-- The odd field keys at the cut hold at the carrier position `3`. -/
theorem cutOddKeys_carrier (r : Fin N) (b : Bool) : CutOddKeys r b 3 := Or.inr (Or.inl rfl)

/-- The odd leaf keys at the cut hold at the carrier position `1`. -/
theorem cutLeafKeys_carrier (r : Fin N) (b : Bool) : CutLeafKeys r b 1 := Or.inl rfl

end Keys

section QTags

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G) {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) {dim₀ : Fin T.letters → ℕ}
  (Bl : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    Matrix (WordIdx dim₀ ((withReaders T.signature).output a.1)) (WordIdx dim₀ ((withReaders T.signature).input a.1)) ℂ)

/-- **The key blocks of a family of matrix parts at tag lists with the key sets of the implementers.** -/
abbrev qTagKeyBlocksW
    (swapU : ∀ ℓ ℓ' : LineLetter N, J₀ → G → QAtomBlock dim₀ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))
    (blockU : ∀ c : Fin T.signature.coupons, J₀ → G → QAtomBlock dim₀ (Fin.castAdd T.letters c))
    (lineIdx : LineLetter N → J₀ → Fin n × Fin n) : QKeyBlocks ρ dim₀ (G := G) (n := n) (d := d) (J₀ := J₀) :=
  QTagKeyBlocks ρ tagTr lineR Bl swapU blockU lineIdx cutEdgeKeys cutExchKeys CutEvenKeys CutOddKeys CutLeafKeys

end QTags

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
