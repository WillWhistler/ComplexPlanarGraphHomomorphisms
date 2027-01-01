module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryInitialHost

/-!
# Uniform positive host for a fixed actual binary gadget

The raw word is only the closed labelled host. An erased witness says
that it is valid over some bounded-parity palette and has a foreign
right vertex. The parity bound is absent from the program type. A paid
fixed-label scanner supplies the selected vertex index to the fixed
actual-gadget insertion machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuOrderedBinaryPositiveHost.Code := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPCaiFuOrderedBinaryPositiveHost
noncomputable abbrev BooleanCSPCaiFuOrderedBinaryPositiveHost.CodeBits := closedLabelledRawBackedBitEncoding

theorem BooleanCSPCaiFuOrderedBinaryPositiveHost.labelledCode_arity_cast
    {first second : Code} (h : first = second)
    (vertex : Fin first.shape.vertexCount) :
    second.shape.arity
      (Fin.cast (congrArg (fun code : Code => code.shape.vertexCount) h)
        vertex) = first.shape.arity vertex := by
  cases h
  rfl

/-- One proof-erased positive host over an input-dependent parity bound.
The encoded input contains only its raw-backed labelled code. -/
abbrev CaiFuEQcBinaryPositiveHost
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K) :=
  { code : Code // ∃ large : ℕ,
      ∃ host : ClosedPalettePlaneCode
        ((caiFuBoundedEQcPresentation P large).palette.extend []
          [caiFuBinaryCoreSignature table]),
        host.code = code ∧
          0 < foreignVertexCount
            (caiFuBoundedEQcPresentation P large).palette code }

/-- The bit encoding of `CaiFuEQcBinaryPositiveHost P table`. -/
noncomputable def caiFuEQcBinaryPositiveHostBitEncoding
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K) :
    BitEncoding (CaiFuEQcBinaryPositiveHost P table) :=
  BitEncoding.restrict CodeBits (fun code =>
    ∃ large : ℕ,
      ∃ host : ClosedPalettePlaneCode
        ((caiFuBoundedEQcPresentation P large).palette.extend []
          [caiFuBinaryCoreSignature table]),
        host.code = code ∧
          0 < foreignVertexCount
            (caiFuBoundedEQcPresentation P large).palette code)

/-- The selected host has exactly the index emitted by the uniform
fixed-label TM2. All range, arity and well-formedness evidence is
erased in the output encoding. -/
noncomputable def CaiFuEQcBinaryPositiveHost.firstSelected
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (input : CaiFuEQcBinaryPositiveHost P table) :
    CaiFuFixedBinaryActualSelectedInput := by
  rcases input with ⟨inputCode, inputProp⟩
  let large := Classical.choose inputProp
  let witness := Classical.choose_spec inputProp
  let host := Classical.choose witness
  have hdata := Classical.choose_spec witness
  have hcode := hdata.1
  have hpositive := hdata.2
  have hpositiveHost : 0 < foreignVertexCount
      (caiFuBoundedEQcPresentation P large).palette host.code := by
    rw [hcode]
    exact hpositive
  let chosen := firstForeignVertex
    (caiFuBoundedEQcPresentation P large).palette
    host.code hpositiveHost
  have hindex := caiFuEQcBinaryFirstRightVertexProgram_selected
    P table large host hpositiveHost
  have hforeign := firstForeignVertex_foreign
    (caiFuBoundedEQcPresentation P large).palette
    host.code hpositiveHost
  have harity := (single_right_singleton_foreign_label
    (caiFuBoundedEQcPresentation P large)
    (caiFuBinaryCoreSignature table) rfl
    (host.code.shape.arity chosen) (host.code.signatureCode chosen)
    (host.plane.colorConsistent.1 chosen) hforeign).1
  let vertex : Fin inputCode.shape.vertexCount :=
    ⟨(caiFuActualFirstRightVertexProgram P).run inputCode, by
      rw [← hcode, hindex]
      exact chosen.isLt⟩
  have hwell : inputCode.shape.WellFormed := by
    rw [← hcode]
    exact host.plane.wellFormed
  refine ⟨⟨inputCode, hwell, vertex⟩, ?_⟩
  change inputCode.shape.arity vertex = 2
  have hvertex : vertex = Fin.cast
      (congrArg (fun code : Code => code.shape.vertexCount) hcode)
        chosen := by
    apply Fin.ext
    change (caiFuActualFirstRightVertexProgram P).run inputCode =
      chosen.val
    exact (congrArg
      (fun code : Code => (caiFuActualFirstRightVertexProgram P).run code)
      hcode).symm.trans hindex
  rw [hvertex, labelledCode_arity_cast hcode chosen]
  change host.code.shape.arity chosen = 2
  exact harity

/-- The first selected vertex of a positive binary host is its first foreign right vertex. -/
theorem CaiFuEQcBinaryPositiveHost.firstSelected_vertex_val
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (input : CaiFuEQcBinaryPositiveHost P table) :
    (input.firstSelected P table).val.vertex.val =
      (caiFuActualFirstRightVertexProgram P).run input.val := by
  rfl

/-- The first selected vertex of a positive binary host lives in the host's code. -/
theorem CaiFuEQcBinaryPositiveHost.firstSelected_code
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (input : CaiFuEQcBinaryPositiveHost P table) :
    (input.firstSelected P table).val.code = input.val := by
  rfl

noncomputable def caiFuEQcBinaryRawSelectedIndexProgram
    (P : Presentation 2) :
    Program Code (Code × ℕ) CodeBits
      (prodBitEncoding CodeBits natBitEncoding) :=
  (Program.identity CodeBits).fanout
    (caiFuActualFirstRightVertexProgram P)

/-- The first fixed actual binary selected input is printed by one
standard TM2, uniformly over all source-dependent parity bounds. -/
noncomputable def caiFuEQcBinaryFirstSelectedProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K) :
    Program (CaiFuEQcBinaryPositiveHost P table)
      CaiFuFixedBinaryActualSelectedInput
      (caiFuEQcBinaryPositiveHostBitEncoding P table)
      caiFuFixedBinaryActualSelectedInputBitEncoding where
  run := CaiFuEQcBinaryPositiveHost.firstSelected P table
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := CaiFuEQcBinaryPositiveHost.firstSelected P table)
      (raw := (caiFuEQcBinaryRawSelectedIndexProgram P).outputSize)
    · intro _; rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := CaiFuEQcBinaryPositiveHost.firstSelected P table)
      (raw := (caiFuEQcBinaryRawSelectedIndexProgram P).polytime)
    · intro _; rfl
    · intro input
      rfl

/-- Package a certified positive host into the uniform erased-bound
input. The raw-backed bytes are exactly the host code bytes. -/
def CaiFuEQcBinaryPositiveHost.ofClosed
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]))
    (hpositive : 0 < foreignVertexCount
      (caiFuBoundedEQcPresentation P large).palette host.code) :
    CaiFuEQcBinaryPositiveHost P table :=
  ⟨host.code, large, host, rfl, hpositive⟩

/-- The paid fixed scanner and the semantic first-foreign selector
produce the identical typed selected host for a positive source. -/
theorem CaiFuEQcBinaryPositiveHost.ofClosed_firstSelected
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]))
    (hpositive : 0 < foreignVertexCount
      (caiFuBoundedEQcPresentation P large).palette host.code) :
    ((CaiFuEQcBinaryPositiveHost.ofClosed P table large host hpositive
      ).firstSelected P table) =
    caiFuFixedBinaryActualForeignInput
      (caiFuBoundedEQcPresentation P large) table host
      (firstForeignVertex
        (caiFuBoundedEQcPresentation P large).palette
        host.code hpositive)
      (firstForeignVertex_foreign
        (caiFuBoundedEQcPresentation P large).palette
        host.code hpositive) := by
  apply Subtype.ext
  have hcode := CaiFuEQcBinaryPositiveHost.firstSelected_code P table
    (CaiFuEQcBinaryPositiveHost.ofClosed P table large host hpositive)
  have hvertex := CaiFuEQcBinaryPositiveHost.firstSelected_vertex_val P table
    (CaiFuEQcBinaryPositiveHost.ofClosed P table large host hpositive)
  change _ = (caiFuActualFirstRightVertexProgram P).run host.code
    at hvertex
  rw [caiFuEQcBinaryFirstRightVertexProgram_selected P table large host
    hpositive] at hvertex
  cases hfirst : ((CaiFuEQcBinaryPositiveHost.ofClosed P table large host
    hpositive).firstSelected P table).val with
  | mk code well vertex =>
      have hcode' := congrArg
        (fun request : LabelledCode.SelectedVertexDependent
          (fun _ => Bool × ℕ) => request.code) hfirst
      have hvertex' := congrArg
        (fun request : LabelledCode.SelectedVertexDependent
          (fun _ => Bool × ℕ) => request.vertex.val) hfirst
      change _ = host.code at hcode
      have hcodeEq : code = host.code := hcode'.symm.trans hcode
      cases hcodeEq
      have hvertexEq : vertex = firstForeignVertex
          (caiFuBoundedEQcPresentation P large).palette
          host.code hpositive := Fin.ext (hvertex'.symm.trans hvertex)
      cases hvertexEq
      rfl

/-- One source-independent positive insertion program built by
composing the paid fixed-label selector with the paid fixed-gadget
insertion. Its type mentions neither the source parity bound nor an
instance-specific palette. -/
noncomputable def caiFuEQcBinaryPositiveInsertionProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false)) :
    Program (CaiFuEQcBinaryPositiveHost P table) Code
      (caiFuEQcBinaryPositiveHostBitEncoding P table)
      CodeBits :=
  actual.fixedBinaryActualInsertionProgram.comp
    (caiFuEQcBinaryFirstSelectedProgram P table)

/-- The positive insertion program inserts the actual boundary at the first selected site. -/
@[simp] theorem caiFuEQcBinaryPositiveInsertionProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (input : CaiFuEQcBinaryPositiveHost P table) :
    (caiFuEQcBinaryPositiveInsertionProgram P table actual).run input =
      actual.fixedBinaryActualInsertionProgram.run
        (input.firstSelected P table) := rfl

/-- The uniform standard-TM2 one-step insertion is literally the
semantic first-foreign replacement in every larger parity palette.
The fixed gadget is chosen once, before the source is read. -/
theorem caiFuEQcBinaryPositiveInsertionProgram_replaceForeign
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small large : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (hle : small ≤ large)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htableWide : ∀ ports : Fin 2 → Fin 2,
      (actual.widenCaiFuEQcBound hle).sourceValue ports =
        scalar * table ports)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]))
    (hpositive : 0 < foreignVertexCount
      (caiFuBoundedEQcPresentation P large).palette host.code) :
    (caiFuEQcBinaryPositiveInsertionProgram P table actual).run
      (CaiFuEQcBinaryPositiveHost.ofClosed P table large host hpositive) =
    (host.replaceForeign (caiFuBoundedEQcPresentation P large)
      [] [caiFuBinaryCoreSignature table]
      (caiFuBinaryCoreSubstitutionFamily
        (caiFuBoundedEQcPresentation P large) table
        (actual.widenCaiFuEQcBound hle)
        scalar hscalar htableWide)
      (firstForeignVertex
        (caiFuBoundedEQcPresentation P large).palette
        host.code hpositive)
      (firstForeignVertex_foreign
        (caiFuBoundedEQcPresentation P large).palette
        host.code hpositive)).code := by
  rw [caiFuEQcBinaryPositiveInsertionProgram_run,
    CaiFuEQcBinaryPositiveHost.ofClosed_firstSelected]
  exact actual.fixedBinaryActualInsertionProgram_widenedReplacement
    P hle table scalar hscalar htableWide host _ _

end SymPlGH.Bridge
