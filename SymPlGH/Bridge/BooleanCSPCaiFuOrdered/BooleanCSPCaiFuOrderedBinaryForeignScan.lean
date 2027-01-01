module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedFixedBinaryInsertion
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualForeignScan

/-!
# A bound-independent scanner for the named binary δ11 row

The source has one appended right binary label. The left parity arity
bound varies with the input, while the appended right index is fixed.
The paid literal-label scanner therefore selects exactly the
semantic first foreign vertex at every bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

/-- In a valid binary right extension, a vertex is foreign exactly
when it carries the literal appended right label. The left parity
bound does not affect this characterization. -/
theorem caiFuEQcBinaryForeignLabel_iff
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]))
    (vertex : Fin host.code.shape.vertexCount) :
    IsForeignLabel (caiFuBoundedEQcPresentation P large).palette
      (host.code.signatureCode vertex) ↔
    host.code.signatureCode vertex =
      (true, P.palette.right.length) := by
  let Q := caiFuBoundedEQcPresentation P large
  constructor
  · intro hforeign
    have hvalid := host.plane.colorConsistent.1 vertex
    have h := (caiFuBinaryCore_foreign_unique Q.palette table
      (host.code.shape.arity vertex)
      (host.code.signatureCode vertex) hvalid hforeign).2
    simpa [Q, caiFuBoundedEQcPresentation,
      caiFuBoundedEQcPalette] using h
  · intro hlabel
    rw [hlabel]
    simp [IsForeignLabel, paletteSide,
      caiFuBoundedEQcPresentation, caiFuBoundedEQcPalette]

/-- The fixed-label standard TM2 and the source-dependent semantic
foreign scanner return the same natural vertex index. -/
theorem caiFuEQcBinaryFirstRightVertexProgram_eq_firstForeign
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table])) :
    (caiFuActualFirstRightVertexProgram P).run host.code =
      firstForeignLabelIndex
        (caiFuBoundedEQcPresentation P large).palette
        (paletteLabels host.code) := by
  rw [caiFuActualFirstRightVertexProgram_run]
  unfold caiFuActualAppendedRightIndex firstForeignLabelIndex
  congr 1
  apply List.map_congr_left
  intro label hmem
  obtain ⟨vertex, hvertex⟩ := List.mem_ofFn.mp hmem
  subst label
  have hiff := caiFuEQcBinaryForeignLabel_iff
    P table large host vertex
  by_cases h : host.code.signatureCode vertex =
      (true, P.palette.right.length)
  · simp [h, IsForeignLabel, paletteSide,
      caiFuBoundedEQcPresentation, caiFuBoundedEQcPalette]
  · have hf : ¬ IsForeignLabel
        (caiFuBoundedEQcPresentation P large).palette
        (host.code.signatureCode vertex) := by
      intro hf
      exact h (hiff.mp hf)
    simp [h, hf]

/-- A positive host's paid physical vertex is literally the first
semantic foreign vertex used by `replaceForeign`. -/
theorem caiFuEQcBinaryFirstRightVertexProgram_selected
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]))
    (hpositive : 0 < foreignVertexCount
      (caiFuBoundedEQcPresentation P large).palette host.code) :
    (caiFuActualFirstRightVertexProgram P).run host.code =
      (firstForeignVertex
        (caiFuBoundedEQcPresentation P large).palette
        host.code hpositive).val := by
  rw [caiFuEQcBinaryFirstRightVertexProgram_eq_firstForeign]
  rfl

/-- The paid scanner's sentinel is the vertex count exactly when no
adjoined binary vertex remains. -/
theorem caiFuEQcBinaryFirstRightVertexProgram_absent_iff
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table])) :
    (caiFuActualFirstRightVertexProgram P).run host.code =
      host.code.shape.vertexCount ↔
    foreignVertexCount (caiFuBoundedEQcPresentation P large).palette
      host.code = 0 := by
  rw [caiFuEQcBinaryFirstRightVertexProgram_eq_firstForeign,
    ← paletteLabels_length]
  constructor
  · intro hindex
    by_contra hpositive
    have hpositive' : 0 < foreignVertexCount
        (caiFuBoundedEQcPresentation P large).palette host.code := by
      omega
    have hselected := firstForeignVertexProgram_selected
      (caiFuBoundedEQcPresentation P large).palette host.code hpositive'
    obtain ⟨hbound, _⟩ := hselected
    rw [firstForeignVertexProgram_run] at hbound
    have hlen := paletteLabels_length host.code
    omega

  · intro hzero
    by_contra hindex
    have hlt : firstForeignLabelIndex
        (caiFuBoundedEQcPresentation P large).palette
        (paletteLabels host.code) < (paletteLabels host.code).length := by
      have hle : (((paletteLabels host.code).map
          (fun label => decide (IsForeignLabel
            (caiFuBoundedEQcPresentation P large).palette label))).idxOf
              true) ≤
          ((paletteLabels host.code).map
            (fun label => decide (IsForeignLabel
              (caiFuBoundedEQcPresentation P large).palette label))).length :=
        List.idxOf_le_length
      unfold firstForeignLabelIndex at hindex ⊢
      have hlen : ((paletteLabels host.code).map
          (fun label => decide (IsForeignLabel
            (caiFuBoundedEQcPresentation P large).palette label))).length =
            (paletteLabels host.code).length := by simp
      omega
    have hmem := (firstForeignLabelIndex_lt_length_iff
      (caiFuBoundedEQcPresentation P large).palette
      (paletteLabels host.code)).mp hlt
    obtain ⟨label, hlabelMem, hforeign⟩ := hmem
    obtain ⟨vertex, hvertex⟩ := List.mem_ofFn.mp hlabelMem
    have hcount := (foreignVertexCount_pos_iff_exists_foreign
      (caiFuBoundedEQcPresentation P large).palette host.code).mpr
        ⟨vertex, hvertex ▸ hforeign⟩
    omega

/-- The literal scanner reports a selected physical vertex exactly
when the extended host contains at least one foreign binary row. -/
theorem caiFuEQcBinaryFirstRightVertexProgram_present_iff
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table])) :
    (caiFuActualFirstRightVertexProgram P).run host.code <
      host.code.shape.vertexCount ↔
    0 < foreignVertexCount
      (caiFuBoundedEQcPresentation P large).palette host.code := by
  have hle : (caiFuActualFirstRightVertexProgram P).run host.code ≤
      host.code.shape.vertexCount := by
    rw [caiFuEQcBinaryFirstRightVertexProgram_eq_firstForeign]
    change (((paletteLabels host.code).map (fun label =>
      decide (IsForeignLabel
        (caiFuBoundedEQcPresentation P large).palette label))).idxOf
          true) ≤ host.code.shape.vertexCount
    rw [← paletteLabels_length host.code]
    exact (List.idxOf_le_length).trans (by simp)
  have hzero := caiFuEQcBinaryFirstRightVertexProgram_absent_iff
    P table large host
  constructor
  · intro hlt
    by_contra hpositive
    have hcount : foreignVertexCount
        (caiFuBoundedEQcPresentation P large).palette host.code = 0 := by
      omega
    have hh := hzero.mpr hcount
    omega
  · intro hpositive
    by_contra hlt
    have hcount : foreignVertexCount
        (caiFuBoundedEQcPresentation P large).palette host.code = 0 :=
      hzero.mp (by omega)
    omega

/-- The standard-TM2 presence bit is correct for the
binary EQc extension without reading the source's degree bound. -/
theorem caiFuEQcBinaryForeignPresentProgram_semantic
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table])) :
    (caiFuActualForeignPresentProgram P).run host.code =
      decide (0 < foreignVertexCount
        (caiFuBoundedEQcPresentation P large).palette host.code) := by
  rw [caiFuActualForeignPresentProgram_run]
  exact Bool.decide_congr
    (caiFuEQcBinaryFirstRightVertexProgram_present_iff
      P table large host)

end SymPlGH.Bridge
