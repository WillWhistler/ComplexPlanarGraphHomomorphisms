module

public import SymPlGH.Problem.BlackFace.BlackFaceReaderForest
public import SymPlGH.Problem.BlackFace.BlackFacePreservedTours
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorContours
public import SymPlGH.Problem.Cyclic.CyclicTaggedEncoding
public import SymPlGH.Problem.BlackFace.BlackFaceSignedEdgeRank
public import SymPlGH.Problem.BlackFace.BlackFaceNativePrintedSlots
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# Literal names of the opened black-face leaf slots

A black dart addresses a leaf both in its original face tour and
among the printed outputs of its incident site. The two ends use the
same names for the selected positions of the opened word. The spare
stride separates visits to parallel edges and repeated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted

/-- The tail shore of the original numeric dart. -/
def openedLeafShore (dart : ℕ) : Bool := !(decide (dart % 2 = 1))

/-- The opened leaf at a public dart lies on the shore of the dart's host vertex. -/
theorem openedLeafShore_at_publicDart (input : PlaneInput) (dart : Fin (publicBlockFaceMap input).dartCount) :
    openedLeafShore dart.val = shoreSide (publicBlockFaceHost input dart) := by
  obtain ⟨⟨edge,direction⟩,rfl⟩ := (publicOldDartChart input).surjective dart
  rw [show (publicOldDartChart input) (edge,direction) = publicBlockEdgeDart input edge direction from rfl,
    publicBlockEdgeDart_host, publicBlockEdgeDart_val]
  cases direction <;> simp [openedLeafShore, shoreSide, Sum.elim] <;> rfl

variable (width : Bool → ℕ)

abbrev stride := max (width false) (width true) + 1

/-- The original dart address and local position number the leaf slot. -/
def openedLeafSlotName (dart slot : ℕ) : ℕ := stride width * dart + slot

/-- One local stencil label and its ordered names. -/
def openedLeafStencil (dart : ℕ) : AddressedFaceStencil Bool :=
  (openedLeafShore dart,(List.range (width (openedLeafShore dart))).map (openedLeafSlotName width dart))

abbrev N_cyclicOpenedLeafSlots := natBitEncoding
abbrev B_cyclicOpenedLeafSlots := boolBitEncoding
abbrev Word_cyclicOpenedLeafSlots := listBitEncoding N_cyclicOpenedLeafSlots

def openedLeafShoreProgram : Program ℕ Bool N_cyclicOpenedLeafSlots B_cyclicOpenedLeafSlots :=
  (ofFiniteDomain B_cyclicOpenedLeafSlots B_cyclicOpenedLeafSlots Bool.not).comp parity

private theorem openedLeafShoreProgram_run (dart : ℕ) : openedLeafShoreProgram.run dart = openedLeafShore dart := by
  simp [openedLeafShoreProgram, openedLeafShore]

/-- Print one addressed finite local stencil from the original dart. -/
def openedLeafStencilProgram : Program ℕ (AddressedFaceStencil Bool) N_cyclicOpenedLeafSlots (addressedFaceStencilBits B_cyclicOpenedLeafSlots) :=
  let start := multiplication.comp ((constant N_cyclicOpenedLeafSlots N_cyclicOpenedLeafSlots (stride width)).fanout (Program.identity N_cyclicOpenedLeafSlots))
  let positions := (ofFiniteDomain B_cyclicOpenedLeafSlots Word_cyclicOpenedLeafSlots (fun side => List.range (width side))).comp openedLeafShoreProgram
  openedLeafShoreProgram.fanout ((retainedWordRow add).comp (start.fanout positions))

/-- Running `openedLeafStencilProgram` on `dart` returns `openedLeafStencil width dart`. -/
@[simp] theorem openedLeafStencilProgram_run (dart : ℕ) :
    (openedLeafStencilProgram width).run dart = openedLeafStencil width dart := by
  simp only [openedLeafStencilProgram, Program.fanout_run, Program.comp_run, retainedWordRow_run,
    openedLeafShoreProgram_run, constant_run, Program.identity_run, multiplication_run, ofFiniteDomain_run]
  apply Prod.ext rfl
  apply List.map_congr_left
  intro slot _
  exact add_run _ _

variable {l r period : ℕ} {P : Presentation l r} (R : ResiduePalette P)

variable {Unary Binary : Type} (trace : Unary) (product : Binary)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

end SymPlGH.Record
