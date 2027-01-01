module

public import SymPlGH.Problem.Native.NativeFoldedDecoderMenu
public import SymPlGH.Problem.Folded.FoldedDecoderWordAppend
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Attach the selected folded decoder to the current word tape

The decoder handle and its original graph, ordered ports and field
factor are issued on the same tape. Every existing address is retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFoldedDecoder

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeBankShoreData SymPlGH.TwoSorted.NativeFringeEntry
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ}

abbrev W_nativeFoldedDecoderAttachment := prodBitEncoding addressedWordBits natBitEncoding
abbrev Name_nativeFoldedDecoderAttachment := optionBitEncoding natBitEncoding

/-- The updated word table and actual decoder handle, followed by
the physical coupon and exact multiplier for that decoder. -/
abbrev Attachment (P : Presentation l r) :=
  (AddressedWord × ℕ) × (LocalCoupon P × P.field.K)

abbrev NativeFoldedDecoderAttachment.Paid (P : Presentation l r) :=
  prodBitEncoding (localCouponBits P) (PlanarHom.Complexity.numberFieldEncoding P.field.planarHomBasis).toFinEncoding
open NativeFoldedDecoderAttachment

/-- The bit encoding of `Attachment P`. -/
abbrev attachmentBits (P : Presentation l r) : BitEncoding (Attachment P) :=
  prodBitEncoding W_nativeFoldedDecoderAttachment (Paid P)

/-- The bit encoding of `Key × (AddressedWord × ℕ)`, as pairs of `keyBits` and `W`. -/
abbrev attachmentInputBits : BitEncoding (Key × (AddressedWord × ℕ)) :=
  prodBitEncoding keyBits W_nativeFoldedDecoderAttachment

def appendReceipt {P : Presentation l r} :
    Program (Receipt P × (AddressedWord × ℕ)) (Attachment P) (prodBitEncoding (receiptBits P) W_nativeFoldedDecoderAttachment) (attachmentBits P) :=
  let result := projectFirst (receiptBits P) W_nativeFoldedDecoderAttachment
  let letter := (projectFirst Name_nativeFoldedDecoderAttachment (Paid P)).comp result
  let saved := projectSecond (receiptBits P) W_nativeFoldedDecoderAttachment
  let word := appendFoldedDecoderWordProgram.comp (letter.fanout saved)
  word.fanout ((projectSecond Name_nativeFoldedDecoderAttachment (Paid P)).comp result)

private theorem appendReceipt_run {P : Presentation l r} (rc : Receipt P) (words : AddressedWord) (empty : ℕ) :
    appendReceipt.run (rc,words,empty) =
      (appendFoldedDecoderWordProgram.run (rc.1,words,empty),rc.2) := rfl

variable {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)

local notation "Select" => menuProgram (sources := sources) (one := one) left right
local notation "LeftEmpty" => emptyLeft (sources := sources) (one := one) left right
local notation "RightEmpty" => emptyRight (sources := sources) (one := one) left right

/-- Resolve the finite bank choice and attach the exact decoder
it selects. An invalid bank address produces no attachment. -/
def attachProgram (offset : ℕ) :
    Program (Key × (AddressedWord × ℕ)) (Option (Attachment P)) attachmentInputBits
      (optionBitEncoding (attachmentBits P)) := by
  let key := projectFirst keyBits W_nativeFoldedDecoderAttachment
  let words := projectSecond keyBits W_nativeFoldedDecoderAttachment
  let selected := (Select offset).comp key
  let vacant := receipt none (LeftEmpty)
  let appended := (mapOptionWithRetained appendReceipt vacant).comp (selected.fanout words)
  exact (mapOptionProgram (projectSecond (receiptBits P) (attachmentBits P)) (vacant,(([],0),vacant.2))).comp appended

local notation "Attach" => attachProgram (sources := sources) (one := one) left right

/-- The attach program selects a record for the key and appends the folded decoder word to it,
    keeping the selected second component. -/
theorem attachProgram_run (offset : ℕ) (key : Key) (words : AddressedWord) (empty : ℕ) :
    (Attach offset).run (key,words,empty) =
      ((Select offset).run key).map (fun rc =>
        (appendFoldedDecoderWordProgram.run (rc.1,words,empty),rc.2)) := by
  simp only [attachProgram,Program.comp_run,mapOptionProgram_run,mapOptionWithRetained_run,
    Program.fanout_run,projectSecond_run,projectFirst_run,Option.map_map,appendReceipt_run]
  rfl

attribute [local irreducible] menuProgram attachProgram NativeSourceOneSegment.tape

end SymPlGH.TwoSorted.NativeFoldedDecoder
