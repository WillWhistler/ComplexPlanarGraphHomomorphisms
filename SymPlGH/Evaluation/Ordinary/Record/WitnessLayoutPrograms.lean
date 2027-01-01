module

public import SymPlGH.Evaluation.Ordinary.Record.WitnessPrograms

/-!
# Programs for the layout of the witness

Costed folds for `widthOutT`, `liftBlocksT` (additive envelopes) and for the product start and its caps
(`startBlocksT`, `capsT`, measured envelope).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open Strand

variable {m R : ℕ} [NeZero R] [NeZero m]

/-- Bits of a template. -/
abbrev tlBits (m R : ℕ) : BitEncoding (List (TemplateEntry m R)) := listBitEncoding (templateBits m R)

/-- Bits of an inserted template. -/
abbrev blockBitsT (m R : ℕ) : BitEncoding (ℕ × List (TemplateEntry m R)) := prodBitEncoding natBitEncoding (tlBits m R)

/-! ## Widths -/

/-- One step of the width fold. -/
def widthClient : Program ((Unit × ℕ) × TemplateEntry m R) (Unit × ℕ)
    (prodBitEncoding (prodBitEncoding unitBitEncoding natBitEncoding) (templateBits m R))
    (prodBitEncoding unitBitEncoding natBitEncoding) := by
  let I := prodBitEncoding (prodBitEncoding unitBitEncoding natBitEncoding) (templateBits m R)
  let n := (projectSecond unitBitEncoding natBitEncoding).comp (projectFirst _ (templateBits m R))
  let e := projectSecond (prodBitEncoding unitBitEncoding natBitEncoding) (templateBits m R)
  let kind := eKind.comp e
  let is := fun (j : Fin 4) => (ofFiniteDomain (finBitEncoding 4) boolBitEncoding fun k : Fin 4 => decide (k = j)).comp kind
  let up := add.comp (n.fanout (constant I natBitEncoding 2))
  let down := subtract.comp (n.fanout (constant I natBitEncoding 2))
  let n' := (selectByBool natBitEncoding).comp ((is 2).fanout (up.fanout
    ((selectByBool natBitEncoding).comp ((is 3).fanout (down.fanout n)))))
  exact (constant I unitBitEncoding ()).fanout n'

/-! ## Lifting inserted templates -/

/-- One step of `liftBlocksT`. -/
def liftStep (st : ℕ × (ℕ × List (ℕ × List (TemplateEntry m R)))) (b : ℕ × List (TemplateEntry m R)) :
    ℕ × (ℕ × List (ℕ × List (TemplateEntry m R))) :=
  (st.1, if b.1 ≤ st.2.1 then (st.2.1 + widthOutT b.2 0, st.2.2 ++ [b]) else (st.2.1, st.2.2 ++ [(b.1 + st.1, b.2)]))

private abbrev LX (m R : ℕ) := prodBitEncoding natBitEncoding (listBitEncoding (blockBitsT m R))

/-! ## The product start and its caps -/

section Layout

variable (idLetter : Fin m)

end Layout

/-! ## Sizes along the layout -/

section LayoutSizes

variable (idLetter : Fin m)

/-- The size of the encoding of `n` is at most `n`. -/
theorem natSize_le (n : ℕ) : natBitEncoding.size n ≤ n := by
  rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le.mpr Nat.lt_two_pow_self

end LayoutSizes

end SymPlGH.Evaluation.Ordinary.TypedRecord
