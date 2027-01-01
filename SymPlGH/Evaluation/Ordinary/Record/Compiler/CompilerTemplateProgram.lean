module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerTemplate
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# The program printing the compiled template

Lemma 17.27: from the codes of the groups (`GroupCode`: guarded or plain,
position, role index) the program `compiledTemplateProgram` prints `compiledTemplate`. The layers of
a group are a fixed finite expansion of its role shifted by its position (`layerCodes`); the reader
index of a reader layer is the number of reader layers before it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)
variable {m R M : ℕ} [NeZero m] [NeZero R] [NeZero M]
  (roleCode : CompiledRole N W ≃ Fin M)
  (couponT : Fin T.signature.coupons → List (MoveCode m)) (readerKind : Fin T.letters → Fin R)

/-! ## Codes of groups and layers -/

/-- The code of a group: guarded or plain, position, role index. -/
abbrev GroupCode (M : ℕ) := Bool × ℕ × Fin M

/-- Bits of a group code. -/
abbrev groupCodeBits (M : ℕ) : BitEncoding (GroupCode M) :=
  prodBitEncoding boolBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding M))

/-- The group of a code. -/
def decodeGroup (g : GroupCode M) : Group N W :=
  if g.1 then .guarded g.2.1 (roleCode.symm g.2.2) else .plain g.2.1 (roleCode.symm g.2.2)

/-- The code of a group. -/
def encodeGroup : Group N W → GroupCode M
  | .guarded pos k => (true, pos, roleCode k)
  | .plain pos k => (false, pos, roleCode k)

/-- Decoding an encoded group recovers it. -/
theorem decodeGroup_encodeGroup (g : Group N W) : decodeGroup roleCode (encodeGroup roleCode g) = g := by
  cases g <;> simp [decodeGroup, encodeGroup]

/-- The code of a layer: position, reader flag, reader kind, role index. -/
abbrev LayerCode (R M : ℕ) := ℕ × Bool × Fin R × Fin M

/-- Bits of a layer code. -/
abbrev layerCodeBits (R M : ℕ) : BitEncoding (LayerCode R M) :=
  prodBitEncoding natBitEncoding (prodBitEncoding boolBitEncoding
    (prodBitEncoding (finBitEncoding R) (finBitEncoding M)))

/-- The code of a layer. -/
def layerCode (ℓ : Layer N W) : LayerCode R M :=
  match ℓ.op with
  | .read a => (ℓ.pos, true, readerKind (ρ.letter a), 0)
  | .role k => (ℓ.pos, false, 0, roleCode k)

/-! ## The layers of a group -/

/-- The layers of a decoded group code, shifted to its position. -/
theorem layers_shift (g : GroupCode M) :
    ((decodeGroup (N := N) (W := W) roleCode g).layers ρ.words).map (layerCode ρ roleCode readerKind) =
      (((decodeGroup roleCode (g.1, 0, g.2.2)).layers ρ.words).map (layerCode ρ roleCode readerKind)).map
        (fun c => (g.2.1 + c.1, c.2)) := by
  obtain ⟨b, pos, r⟩ := g
  cases b <;> simp [decodeGroup, Group.layers, layerCode, List.map_map, Function.comp_def]

/-- The client adding a position to a layer code. -/
def shiftLayerClient : Program (ℕ × LayerCode R M) (LayerCode R M)
    (prodBitEncoding natBitEncoding (layerCodeBits R M)) (layerCodeBits R M) :=
  (add.comp ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _)))).fanout
    ((projectSecond _ _).comp (projectSecond natBitEncoding (layerCodeBits R M)))

/-- **The layer codes of a group.** -/
def groupLayersProgram : Program (GroupCode M) (List (LayerCode R M)) (groupCodeBits M)
    (listBitEncoding (layerCodeBits R M)) := by
  let shape : Program (GroupCode M) (List (LayerCode R M)) (groupCodeBits M)
      (listBitEncoding (layerCodeBits R M)) := (ofFiniteDomain (prodBitEncoding boolBitEncoding (finBitEncoding M))
    (listBitEncoding (layerCodeBits R M)) fun p : Bool × Fin M =>
      ((decodeGroup (N := N) (W := W) roleCode (p.1, 0, p.2)).layers ρ.words).map
        (layerCode ρ roleCode readerKind)).comp
    ((projectFirst boolBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding M))).fanout
      ((projectSecond natBitEncoding (finBitEncoding M)).comp
        (projectSecond boolBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding M)))))
  let pos := (projectFirst _ _).comp (projectSecond boolBitEncoding (prodBitEncoding natBitEncoding
    (finBitEncoding M)))
  exact (retainedWordRow shiftLayerClient).comp (pos.fanout shape)

/-- The group layer program computes the layers of a decoded group. -/
theorem groupLayersProgram_run (g : GroupCode M) :
    (groupLayersProgram ρ roleCode readerKind).run g =
      ((decodeGroup (N := N) (W := W) roleCode g).layers ρ.words).map (layerCode ρ roleCode readerKind) := by
  rw [layers_shift]
  simp [groupLayersProgram, shiftLayerClient]

/-! ## The entries of a layer -/

end SymPlGH.Evaluation.Ordinary.TypedRecord
