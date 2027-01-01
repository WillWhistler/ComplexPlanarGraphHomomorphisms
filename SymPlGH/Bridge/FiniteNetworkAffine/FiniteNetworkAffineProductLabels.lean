module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductRowSemantics
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FixedWidthFramedColumn

/-!
# Flattened labels for a fixed product of cyclic groups

A fixed palette basis has a finite table of common-modulus coordinate
rows. The source-paid writer reads one physical edge-label frame at a
time, selects its fixed row, and flattens the result in edge-major,
factor-minor order. An out-of-range label selects a zero row, keeping
the program total without creating output from a binary count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkAffineProductLabels := natBitEncoding
abbrev FiniteNetworkAffineProductLabels.LN := listBitEncoding N_finiteNetworkAffineProductLabels
open FiniteNetworkAffineProductLabels
abbrev FiniteNetworkAffineProductLabels.LLN := listBitEncoding LN

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- One canonical common-modulus row for a physical group state. -/
def stateRow (state : G) : List ℕ :=
  List.ofFn fun factor : Fin C.factorCount =>
    C.encodedCoordinate state factor

/-- The coordinate row of a group element has one entry per cyclic factor. -/
@[simp] theorem stateRow_length (state : G) :
    (C.stateRow state).length = C.factorCount := by
  simp [stateRow]

/-- Every entry of the coordinate row of a group element is below the common modulus. -/
theorem stateRow_canonical (state : G) :
    ∀ entry ∈ C.stateRow state,
      entry < C.commonModulus := by
  rw [stateRow, List.forall_mem_ofFn_iff]
  exact C.encodedCoordinate_lt state

/-- The order of a factor times the state row's entry at that factor vanishes modulo the common
    modulus. -/
theorem stateRow_kernel (state : G)
    (factor : Fin C.factorCount) :
    (C.order factor *
        (C.stateRow state)[factor.val]?.getD 0) %
      C.commonModulus = 0 := by
  simpa [stateRow] using C.encodedCoordinate_kernel state factor

/-- Scaled factor coordinates determine a group state uniquely. -/
theorem stateRow_injective : Function.Injective C.stateRow := by
  intro first second heq
  have hfunctions := List.ofFn_injective
    (show (List.ofFn fun factor : Fin C.factorCount =>
        C.encodedCoordinate first factor) =
      List.ofFn (fun factor : Fin C.factorCount =>
        C.encodedCoordinate second factor) from heq)
  apply C.coordinates.injective
  funext factor
  have hcoordinate := congrFun hfunctions factor
  have hscale := C.sourceScale_pos factor
  have hval : (C.coordinates first factor).val =
      (C.coordinates second factor).val := by
    exact Nat.mul_left_cancel hscale hcoordinate
  letI : NeZero (C.order factor) :=
    ⟨Nat.ne_of_gt (C.orderPositive factor)⟩
  exact ZMod.val_injective (C.order factor) hval

/-- The fixed table indexed by physical palette label. -/
def labelTable {d : ℕ} (basis : Fin d ≃ G) :
    List (List ℕ) :=
  List.ofFn fun label : Fin d => C.stateRow (basis label)

/-- Invalid physical labels receive a fixed-width zero row. -/
def labelRowAt {d : ℕ} (basis : Fin d ≃ G)
    (label : ℕ) : List ℕ :=
  (C.labelTable basis)[label]?.getD
    (List.replicate C.factorCount 0)

/-- The label row of a basis label is the coordinate row of its group element. -/
theorem labelRowAt_typed {d : ℕ} (basis : Fin d ≃ G)
    (label : Fin d) :
    C.labelRowAt basis label.val = C.stateRow (basis label) := by
  simp [labelRowAt, labelTable]

/-- Pure edge-major flattened encoding of a physical label word. -/
def encodeLabelWord {d : ℕ} (basis : Fin d ≃ G)
    (labels : List ℕ) : List ℕ :=
  (labels.map (C.labelRowAt basis)).flatten

/-- The label word of a typed assignment is the concatenation of the coordinate rows of its group
    elements. -/
theorem encodeLabelWord_typed {d edgeCount : ℕ}
    (basis : Fin d ≃ G)
    (assignment : Fin edgeCount → Fin d) :
    C.encodeLabelWord basis
        (List.ofFn fun edge => (assignment edge).val) =
      (List.ofFn fun edge : Fin edgeCount =>
        C.stateRow (basis (assignment edge))).flatten := by
  simp only [encodeLabelWord, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext edge
  dsimp only [Function.comp_apply]
  exact C.labelRowAt_typed basis (assignment edge)

/-- The label word of a typed assignment has one coordinate row per edge. -/
theorem encodeLabelWord_typed_length {d edgeCount : ℕ}
    (basis : Fin d ≃ G)
    (assignment : Fin edgeCount → Fin d) :
    (C.encodeLabelWord basis
      (List.ofFn fun edge => (assignment edge).val)).length =
        edgeCount * C.factorCount := by
  rw [C.encodeLabelWord_typed]
  simp only [List.length_flatten, List.map_ofFn,
    List.sum_ofFn]
  simp

/-- The encoder uses only framed source labels and a compiled finite
table. The fallback row preserves fixed width on malformed labels. -/
noncomputable def labelRowAtProgram {d : ℕ}
    (basis : Fin d ≃ G) : Program ℕ (List ℕ) N_finiteNetworkAffineProductLabels LN :=
  (selectFramedListGetD LN
    (List.replicate C.factorCount 0)).comp
      ((Program.identity N_finiteNetworkAffineProductLabels).fanout
        (constant N_finiteNetworkAffineProductLabels LLN (C.labelTable basis)))

/-- The label row program computes the row of a label. -/
@[simp] theorem labelRowAtProgram_run {d : ℕ}
    (basis : Fin d ≃ G) (label : ℕ) :
    (C.labelRowAtProgram basis).run label =
      C.labelRowAt basis label := by
  rfl

/-- The polynomial-time program sending `labels` to `C.encodeLabelWord basis labels`. -/
noncomputable def encodeLabelWordProgram {d : ℕ}
    (basis : Fin d ≃ G) :
    Program (List ℕ) (List ℕ) LN LN :=
  (flattenFramedList N_finiteNetworkAffineProductLabels).comp
    (mapFramedList (C.labelRowAtProgram basis))

/-- The label word encoder computes the encoded label word. -/
@[simp] theorem encodeLabelWordProgram_run {d : ℕ}
    (basis : Fin d ≃ G) (labels : List ℕ) :
    (C.encodeLabelWordProgram basis).run labels =
      C.encodeLabelWord basis labels := by
  simp only [encodeLabelWordProgram, Program.comp_run,
    flattenFramedList_run, mapFramedList_run,
    encodeLabelWord]
  congr 1

end FixedAffineProductPresentation

end SymPlGH.Bridge
