module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualRawInsertion
public import SymPlGH.Bridge.Gadget.GadgetForeignScan

/-!
# Bound-independent scanner for actual ternary insertions

The mixed source chooses a bounded-copy palette whose left length
depends on the input. Every vertex selected for replacement has the
fixed appended right label `(true, P.palette.right.length)`. This
standard TM2 scans that literal label in the raw-backed host. A
valid extended host identifies its answer with the semantic
first-foreign vertex for any copy bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

abbrev BooleanCSPCaiFuFixedActualForeignScan.labelBits : BitEncoding (Bool × ℕ) :=
  prodBitEncoding boolBitEncoding natBitEncoding
open BooleanCSPCaiFuFixedActualForeignScan

/-- Test one literal appended right label. The source copy bound is
absent from both this program and its input encoding. -/
noncomputable def caiFuActualAppendedRightLabelProgram
    (P : Presentation 2) :
    Program (Bool × ℕ) Bool labelBits boolBitEncoding := by
  let side := projectFirst boolBitEncoding natBitEncoding
  let index := projectSecond boolBitEncoding natBitEncoding
  let expected := constant labelBits natBitEncoding P.palette.right.length
  let equalIndex := equal.comp (index.fanout expected)
  let reject := constant labelBits boolBitEncoding false
  exact ((selectByBool boolBitEncoding).comp
    (side.fanout (equalIndex.fanout reject))).transport
      (fun label => decide (label = (true, P.palette.right.length)))
      (fun label => by
        rcases label with ⟨tag, number⟩
        cases tag <;> simp [side, index, expected, equalIndex, reject])

/-- The appended-label test decides whether a label is the appended right label. -/
@[simp] theorem caiFuActualAppendedRightLabelProgram_run
    (P : Presentation 2) (label : Bool × ℕ) :
    (caiFuActualAppendedRightLabelProgram P).run label =
      decide (label = (true, P.palette.right.length)) := rfl

/-- The position in a label list of the first occurrence of the appended right label `(true,
    P.palette.right.length)`, or the length of the list if it does not occur. -/
def caiFuActualAppendedRightIndex
    (P : Presentation 2) (labels : List (Bool × ℕ)) : ℕ :=
  (labels.map fun label =>
    decide (label = (true, P.palette.right.length))).idxOf true

/-- Source-paid first matching physical label index; the list length
is returned as a sentinel when the appended right label is absent. -/
noncomputable def caiFuActualAppendedRightIndexProgram
    (P : Presentation 2) :
    Program (List (Bool × ℕ)) ℕ
      (listBitEncoding labelBits) natBitEncoding := by
  let marked := mapFramedList (caiFuActualAppendedRightLabelProgram P)
  let target := constant (listBitEncoding labelBits) boolBitEncoding true
  exact ((firstIndexFramedList boolBitEncoding).comp
    (target.fanout marked)).transport
      (caiFuActualAppendedRightIndex P) (fun _ => rfl)

/-- The appended-index program finds the position of the appended right label. -/
@[simp] theorem caiFuActualAppendedRightIndexProgram_run
    (P : Presentation 2) (labels : List (Bool × ℕ)) :
    (caiFuActualAppendedRightIndexProgram P).run labels =
      caiFuActualAppendedRightIndex P labels := rfl

/-- The same scan reads the labels directly from a raw-backed closed
host word. -/
noncomputable def caiFuActualFirstRightVertexProgram
    (P : Presentation 2) :
    Program (LabelledCode (fun _ => Bool × ℕ)) ℕ
      closedLabelledRawBackedBitEncoding natBitEncoding :=
  (caiFuActualAppendedRightIndexProgram P).comp paletteLabelsCodeProgram

/-- The first right vertex program finds the first right vertex of a labelled code. -/
@[simp] theorem caiFuActualFirstRightVertexProgram_run
    (P : Presentation 2)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (caiFuActualFirstRightVertexProgram P).run code =
      caiFuActualAppendedRightIndex P (paletteLabels code) := by
  simp [caiFuActualFirstRightVertexProgram, paletteLabelsCodeProgram]

/-- For a valid singleton-right extension, the only foreign vertex is
the appended ternary label, regardless of the source copy bound. -/
theorem caiFuActualForeignLabel_iff
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]))
    (vertex : Fin host.code.shape.vertexCount) :
    IsForeignLabel (caiFuBoundedCopyPresentation P large).palette
      (host.code.signatureCode vertex) ↔
    host.code.signatureCode vertex =
      (true, P.palette.right.length) := by
  let Q := caiFuBoundedCopyPresentation P large
  constructor
  · intro hforeign
    have hvalid := host.plane.colorConsistent.1 vertex
    have h := (single_right_singleton_foreign_label Q
      (caiFuActualTernarySignature table) rfl
      (host.code.shape.arity vertex)
      (host.code.signatureCode vertex) hvalid hforeign).2
    simpa [Q, caiFuBoundedCopyPresentation,
      caiFuBoundedCopyPalette] using h
  · intro hlabel
    rw [hlabel]
    simp [IsForeignLabel, paletteSide,
      caiFuBoundedCopyPresentation, caiFuBoundedCopyPalette]

/-- The source-dependent semantic first-foreign scanner and the
fixed-label standard TM2 return the same natural physical index. -/
theorem caiFuActualFirstRightVertexProgram_eq_firstForeign
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table])) :
    (caiFuActualFirstRightVertexProgram P).run host.code =
      firstForeignLabelIndex
        (caiFuBoundedCopyPresentation P large).palette
        (paletteLabels host.code) := by
  rw [caiFuActualFirstRightVertexProgram_run]
  unfold caiFuActualAppendedRightIndex firstForeignLabelIndex
  congr 1
  apply List.map_congr_left
  intro label hmem
  obtain ⟨vertex, hvertex⟩ := List.mem_ofFn.mp hmem
  subst label
  have hiff := caiFuActualForeignLabel_iff P table large host vertex
  by_cases h : host.code.signatureCode vertex =
      (true, P.palette.right.length)
  · simp [h, IsForeignLabel, paletteSide,
      caiFuBoundedCopyPresentation, caiFuBoundedCopyPalette]
  · have hf : ¬ IsForeignLabel
        (caiFuBoundedCopyPresentation P large).palette
        (host.code.signatureCode vertex) := by
      intro hf
      exact h (hiff.mp hf)
    simp [h, hf]

/-- On a positive certified host, the source-independent TM2 selects
literally the semantic first foreign vertex used by the substitution
trace. -/
theorem caiFuActualFirstRightVertexProgram_selected
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]))
    (hpositive : 0 < foreignVertexCount
      (caiFuBoundedCopyPresentation P large).palette host.code) :
    (caiFuActualFirstRightVertexProgram P).run host.code =
      (firstForeignVertex
        (caiFuBoundedCopyPresentation P large).palette
        host.code hpositive).val := by
  rw [caiFuActualFirstRightVertexProgram_eq_firstForeign]
  rfl

/-- Absence is also bound-independent: the scanner's sentinel equals
the physical vertex count exactly when no appended right row remains. -/
theorem caiFuActualFirstRightVertexProgram_absent_iff
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table])) :
    (caiFuActualFirstRightVertexProgram P).run host.code =
      host.code.shape.vertexCount ↔
    foreignVertexCount (caiFuBoundedCopyPresentation P large).palette
      host.code = 0 := by
  rw [caiFuActualFirstRightVertexProgram_eq_firstForeign,
    ← paletteLabels_length]
  constructor
  · intro hindex
    by_contra hpositive
    have hpositive' : 0 < foreignVertexCount
        (caiFuBoundedCopyPresentation P large).palette host.code := by omega
    have hselected := firstForeignVertexProgram_selected
      (caiFuBoundedCopyPresentation P large).palette host.code hpositive'
    obtain ⟨hbound, _⟩ := hselected
    rw [firstForeignVertexProgram_run] at hbound
    have hlen := paletteLabels_length host.code
    omega
  · intro hzero
    by_contra hindex
    have hlt : firstForeignLabelIndex
        (caiFuBoundedCopyPresentation P large).palette
        (paletteLabels host.code) < (paletteLabels host.code).length := by
      have hle : (((paletteLabels host.code).map
          (fun label => decide (IsForeignLabel
            (caiFuBoundedCopyPresentation P large).palette label))).idxOf
              true) ≤
          ((paletteLabels host.code).map
            (fun label => decide (IsForeignLabel
              (caiFuBoundedCopyPresentation P large).palette label))).length :=
        List.idxOf_le_length
      unfold firstForeignLabelIndex at hindex ⊢
      have hlen : ((paletteLabels host.code).map
          (fun label => decide (IsForeignLabel
            (caiFuBoundedCopyPresentation P large).palette label))).length =
            (paletteLabels host.code).length := by simp
      omega
    have hmem := (firstForeignLabelIndex_lt_length_iff
      (caiFuBoundedCopyPresentation P large).palette
      (paletteLabels host.code)).mp hlt
    obtain ⟨label, hlabelMem, hforeign⟩ := hmem
    obtain ⟨vertex, hvertex⟩ := List.mem_ofFn.mp hlabelMem
    have hcount := (foreignVertexCount_pos_iff_exists_foreign
      (caiFuBoundedCopyPresentation P large).palette host.code).mpr
        ⟨vertex, hvertex ▸ hforeign⟩
    omega

/-- The branch bit can be tested from the literal scanner and the
source-paid physical vertex count, with no source copy-bound input. -/
theorem caiFuActualFirstRightVertexProgram_present_iff
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table])) :
    (caiFuActualFirstRightVertexProgram P).run host.code <
      host.code.shape.vertexCount ↔
    0 < foreignVertexCount
      (caiFuBoundedCopyPresentation P large).palette host.code := by
  have hle : (caiFuActualFirstRightVertexProgram P).run host.code ≤
      host.code.shape.vertexCount := by
    rw [caiFuActualFirstRightVertexProgram_eq_firstForeign]
    change (((paletteLabels host.code).map (fun label =>
      decide (IsForeignLabel
        (caiFuBoundedCopyPresentation P large).palette label))).idxOf
          true) ≤ host.code.shape.vertexCount
    rw [← paletteLabels_length host.code]
    exact (List.idxOf_le_length).trans (by simp)
  have hzero := caiFuActualFirstRightVertexProgram_absent_iff
    P table large host
  constructor
  · intro hlt
    by_contra hpositive
    have hcount : foreignVertexCount
        (caiFuBoundedCopyPresentation P large).palette host.code = 0 := by
      omega
    have hh := hzero.mpr hcount
    omega
  · intro hpositive
    by_contra hlt
    have hcount : foreignVertexCount
        (caiFuBoundedCopyPresentation P large).palette host.code = 0 :=
      hzero.mp (by omega)
    omega

/-- Uniform presence flag for the guarded fixed-gadget
fold. The label and physical vertex-count scans are both source-paid. -/
noncomputable def caiFuActualForeignPresentProgram
    (P : Presentation 2) :
    Program (LabelledCode (fun _ => Bool × ℕ)) Bool
      closedLabelledRawBackedBitEncoding boolBitEncoding :=
  lessThan.comp
    ((caiFuActualFirstRightVertexProgram P).fanout
      paletteVertexCountProgram)

/-- The foreign presence program decides whether a labelled code has a foreign vertex. -/
theorem caiFuActualForeignPresentProgram_run
    (P : Presentation 2)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (caiFuActualForeignPresentProgram P).run code =
      decide ((caiFuActualFirstRightVertexProgram P).run code <
        code.shape.vertexCount) := by
  simp [caiFuActualForeignPresentProgram]

/-- The foreign-vertex scanner reports exactly whether the host has a vertex with the appended
    ternary label. -/
theorem caiFuActualForeignPresentProgram_semantic
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table])) :
    (caiFuActualForeignPresentProgram P).run host.code =
      decide (0 < foreignVertexCount
        (caiFuBoundedCopyPresentation P large).palette host.code) := by
  rw [caiFuActualForeignPresentProgram_run]
  exact Bool.decide_congr
    (caiFuActualFirstRightVertexProgram_present_iff P table large host)

end SymPlGH.Bridge
