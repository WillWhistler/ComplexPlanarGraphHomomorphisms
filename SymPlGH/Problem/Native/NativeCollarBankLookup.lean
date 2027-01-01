module

public import SymPlGH.Problem.Native.NativeSignedBankRoute
public import SymPlGH.Problem.Native.NativeReversedSignedCurrentBank
public import SymPlGH.Problem.Native.NativePassageLedgerFieldRead
/-!
# Fixed bank lookups for the collar transport

A letter numeral reads its fixed row. A collar mark looks up a
label in the already computed word row. The backward lookup
uses the reflected labels of the unchanged word handle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev Name_nativeCollarBankLookup := prodBitEncoding natBitEncoding boolBitEncoding

/-- The two sides of each fixed leaf row share its original
letter numeral. -/
def finiteSignedBankLetterProgram {c : ℕ} (rows : List (WordBlockRoute c)) (default : WordBlockRoute c) :
    Program (ℕ × Bool) (WordBlockRoute c) Name_nativeCollarBankLookup (wordBlockRouteBits c) := by
  let R := wordBlockRouteBits c
  let stored := (selectFramedListGetD R default).comp
    ((projectFirst natBitEncoding boolBitEncoding).fanout (constant Name_nativeCollarBankLookup (listBitEncoding R) rows))
  let turn := ofFiniteDomain (prodBitEncoding boolBitEncoding R) R
    (fun (p : Bool × WordBlockRoute c) => if p.1 then p.2.swap else p.2)
  exact turn.comp ((projectSecond natBitEncoding boolBitEncoding).fanout stored)

/-- Running `finiteSignedBankLetterProgram` on `(a,turn)` returns `if turn then (rows[a]?.getD
    default).swap else rows[a]?.getD default`. -/
@[simp] theorem finiteSignedBankLetterProgram_run {c : ℕ} (rows : List (WordBlockRoute c))
    (default : WordBlockRoute c) (a : ℕ) (turn : Bool) :
    (finiteSignedBankLetterProgram rows default).run (a,turn) =
      if turn then (rows[a]?.getD default).swap else rows[a]?.getD default := by
  simp [finiteSignedBankLetterProgram]

variable {l r c : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc emb} {one : U}
  {side : Bool} {C : NativeUniformCodeModel R side (if side then rc else lc) emb}
  (D : NativeBankShoreData C) (number : D.Label ≃ Fin c)
  (left : CheckerboardEncoderControl R false lc emb) (right : CheckerboardEncoderControl R true rc emb)
  (letter : ℕ → NativeSourceOneSegment source one) (occupied : ∀ a, Nonempty (letter a).val.Index)

abbrev LabelRequest := prodBitEncoding boolBitEncoding (finBitEncoding c)
abbrev Lookup_nativeCollarBankLookup := prodBitEncoding (wordBlockRouteBits c) (LabelRequest (c := c))

/-- Invert the label permutation using the stored mate map and
the same reflected-bank involution on both sides. -/
def signedBankReadLabelProgram :
    Program (WordBlockRoute c × (Bool × Fin c)) (Option (Fin c)) Lookup_nativeCollarBankLookup (optionBitEncoding (finBitEncoding c)) :=
  let reflect (i : Fin c) := number (D.adjointLabel (number.symm i))
  ofFiniteDomain Lookup_nativeCollarBankLookup (optionBitEncoding (finBitEncoding c))
    (fun (input : WordBlockRoute c × (Bool × Fin c)) =>
      if input.2.1 then (input.1.2 (reflect input.2.2)).map reflect else input.1.1 input.2.2)

end SymPlGH.TwoSorted.NativeSourceOneSegment
