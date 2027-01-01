module

public import SymPlGH.Problem.Native.NativeWordStripInstructions
public import SymPlGH.Problem.Native.NativeRailRosterProgram
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Write owner rows at the original decoder addresses

The fixed packet and block select a stencil and its local port
offsets. These offsets read the original occurrence bound to
that word address. The owner chart records the original labels
in physical order, including multiple occurrences of one label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeRailPiece

abbrev N_originalDecoderOwnerRows := natBitEncoding
abbrev B_originalDecoderOwnerRows := boolBitEncoding
abbrev Name_originalDecoderOwnerRows := prodBitEncoding N_originalDecoderOwnerRows B_originalDecoderOwnerRows
abbrev Keys_originalDecoderOwnerRows := listBitEncoding N_originalDecoderOwnerRows
abbrev OriginalDecoderOwnerRows.Occ := listBitEncoding labelOccurrenceBits
open OriginalDecoderOwnerRows

/-- The label occurrence rows of the original decoders. -/
abbrev OriginalDecoderOccurrences := List (List LabelOccurrence)
/-- The bit encoding of `OriginalDecoderOccurrences`, as lists encoded by `Occ`. -/
abbrev originalDecoderOccurrencesBits : BitEncoding OriginalDecoderOccurrences := listBitEncoding Occ

variable {l r : ℕ} {P : Presentation l r}

variable {Kind : Type} {a w cols count : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols)

/-- The local slot of a fixed stencil reads one original physical
port offset, or has no occurrence. -/
abbrev DecoderOwnerStencil (Kind : Type) (a cols : ℕ) :=
  Fin cols → Kind × (Fin a → Option ℕ)

abbrev offsetsBits (a : ℕ) := finitePiBitEncoding (fun _ : Fin a => optionBitEncoding N_originalDecoderOwnerRows)
abbrev stencilBits := finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits (offsetsBits a))
abbrev letterHeaderBits := prodBitEncoding kindBits
  (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits))
abbrev OriginalDecoderOwnerRows.letterBits := finitePiBitEncoding (fun _ : Fin cols => letterHeaderBits (a := a) kindBits)
abbrev letterInput := prodBitEncoding originalDecoderOccurrencesBits (prodBitEncoding N_originalDecoderOwnerRows Name_originalDecoderOwnerRows)

variable (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)

def signedDecoderPacketNumbers (count : ℕ) : List (ℕ × Bool) :=
  (List.range count).flatMap fun p => [(p,false),(p,true)]

def decoderStencilAt (p : ℕ × Bool) : DecoderOwnerStencil Kind a cols :=
  if inside : p.1 < count then stencil ⟨p.1,inside⟩ p.2 else fun col => (kinds.zero col,fun _ => none)

def originalDecoderStencilProgram :
    Program (ℕ × Bool) (DecoderOwnerStencil Kind a cols) Name_originalDecoderOwnerRows (stencilBits kindBits) :=
  fixedFiniteValueTableProgram Name_originalDecoderOwnerRows (stencilBits kindBits) (signedDecoderPacketNumbers count)
    (decoderStencilAt kinds stencil) (fun col => (kinds.zero col,fun _ => none))

variable (route : Fin count → Bool → WordBlockRoute cols)

/-- Read the fixed forward or reverse block route at the packet
number carried by a decoder word. -/
def originalDecoderRouteProgram : Program (ℕ × Bool) (WordBlockRoute cols) Name_originalDecoderOwnerRows (wordBlockRouteBits cols) :=
  fixedFiniteValueTableProgram Name_originalDecoderOwnerRows (wordBlockRouteBits cols) (signedDecoderPacketNumbers count)
    (fun p => if inside : p.1 < count then route ⟨p.1,inside⟩ p.2 else .missing) .missing

set_option backward.proofsInPublic true in
/-- Read a fixed stencil with the labels at its original word
address. A missing packet or a missing port has no live slot. -/
def originalDecoderOwnerLetterProgram :
    Program (OriginalDecoderOccurrences × ℕ × (ℕ × Bool))
      (Fin cols → Kind × (Fin a → Option CornerAddress)) letterInput (letterBits kindBits) := by
  let source := projectFirst originalDecoderOccurrencesBits (prodBitEncoding N_originalDecoderOwnerRows Name_originalDecoderOwnerRows)
  let node := projectSecond originalDecoderOccurrencesBits (prodBitEncoding N_originalDecoderOwnerRows Name_originalDecoderOwnerRows)
  let base := (selectFramedListGetD Occ []).comp (((projectFirst N_originalDecoderOwnerRows Name_originalDecoderOwnerRows).comp node).fanout source)
  let tag := (originalDecoderStencilProgram kindBits kinds stencil).comp ((projectSecond N_originalDecoderOwnerRows Name_originalDecoderOwnerRows).comp node)
  let column (col : Fin cols) := (finitePiGet (fun _ : Fin cols => prodBitEncoding kindBits (offsetsBits a)) col).comp tag
  let readSlot (col : Fin cols) (slot : Fin a) := by
    let Spec := optionBitEncoding N_originalDecoderOwnerRows
    let off := (finitePiGet (fun _ : Fin a => Spec) slot).comp
      ((projectSecond kindBits (offsetsBits a)).comp (column col))
    let indexed := (selectOptionalFramedList labelOccurrenceBits).comp (((optionGetD N_originalDecoderOwnerRows 0).comp off).fanout base)
    let found := (mapOptionProgram (projectFirst cornerAddressBits N_originalDecoderOwnerRows) ((0,0),0)).comp indexed
    exact (selectByBool (optionBitEncoding cornerAddressBits)).comp
      (((optionIsSome N_originalDecoderOwnerRows).comp off).fanout
        (found.fanout (constant letterInput (optionBitEncoding cornerAddressBits) none)))
  exact tableFixedPrograms letterInput (letterHeaderBits kindBits) fun col =>
    ((projectFirst kindBits (offsetsBits a)).comp (column col)).fanout
      (tableFixedPrograms letterInput (optionBitEncoding cornerAddressBits) (readSlot col))

/-- Read the literal keys in the same order as the compact
occurrence chart. Each repeated occurrence keeps its old key. -/
def originalOwnerChartNamesProgram : Program (List LabelOccurrence) (List ℕ) Occ Keys_originalDecoderOwnerRows := by
  let sweep := (projectSecond (listBitEncoding cornerAddressBits) nativeOccurrenceChartBits).comp occurrenceRosterProgram
  let indices := (projectSecond N_originalDecoderOwnerRows Keys_originalDecoderOwnerRows).comp sweep
  let key := projectSecond cornerAddressBits N_originalDecoderOwnerRows
  let reps := (mapFramedList key).comp (dedupFramedListByKey labelOccurrenceBits N_originalDecoderOwnerRows key)
  let fetch := (selectFramedListGetD N_originalDecoderOwnerRows 0).comp (swapProduct Keys_originalDecoderOwnerRows N_originalDecoderOwnerRows)
  exact (retainedWordRow fetch).comp (reps.fanout indices)

end SymPlGH.Record
