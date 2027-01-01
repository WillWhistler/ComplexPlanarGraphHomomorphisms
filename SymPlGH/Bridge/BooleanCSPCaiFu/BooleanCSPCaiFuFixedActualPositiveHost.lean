module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualForeignScan

/-!
# Uniform positive host for a fixed actual ternary gadget

The raw word is only the closed labelled host. An erased witness says
that it is valid over some bounded-copy palette and has a foreign
right vertex. The copy bound is absent from the program type. A paid
fixed-label scanner supplies the selected vertex index to the fixed
actual-gadget insertion machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuFixedActualPositiveHost.Code := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPCaiFuFixedActualPositiveHost
noncomputable abbrev BooleanCSPCaiFuFixedActualPositiveHost.CodeBits := closedLabelledRawBackedBitEncoding

theorem BooleanCSPCaiFuFixedActualPositiveHost.labelledCode_arity_cast
    {first second : Code} (h : first = second)
    (vertex : Fin first.shape.vertexCount) :
    second.shape.arity
      (Fin.cast (congrArg (fun code : Code => code.shape.vertexCount) h)
        vertex) = first.shape.arity vertex := by
  cases h
  rfl

/-- One proof-erased positive host over an input-dependent copy bound.
The encoded input contains only its raw-backed labelled code. -/
abbrev CaiFuActualPositiveHost
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) :=
  { code : Code // ∃ large : ℕ,
      ∃ host : ClosedPalettePlaneCode
        ((caiFuBoundedCopyPresentation P large).palette.extend []
          [caiFuActualTernarySignature table]),
        host.code = code ∧
          0 < foreignVertexCount
            (caiFuBoundedCopyPresentation P large).palette code }

/-- The bit encoding of `CaiFuActualPositiveHost P table`. -/
noncomputable def caiFuActualPositiveHostBitEncoding
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) :
    BitEncoding (CaiFuActualPositiveHost P table) :=
  BitEncoding.restrict CodeBits (fun code =>
    ∃ large : ℕ,
      ∃ host : ClosedPalettePlaneCode
        ((caiFuBoundedCopyPresentation P large).palette.extend []
          [caiFuActualTernarySignature table]),
        host.code = code ∧
          0 < foreignVertexCount
            (caiFuBoundedCopyPresentation P large).palette code)

/-- The selected host has exactly the index emitted by the uniform
fixed-label TM2. All range, arity and well-formedness evidence is
erased in the output encoding. -/
noncomputable def CaiFuActualPositiveHost.firstSelected
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (input : CaiFuActualPositiveHost P table) :
    CaiFuFixedActualSelectedInput := by
  rcases input with ⟨inputCode, inputProp⟩
  let large := Classical.choose inputProp
  let witness := Classical.choose_spec inputProp
  let host := Classical.choose witness
  have hdata := Classical.choose_spec witness
  have hcode := hdata.1
  have hpositive := hdata.2
  have hpositiveHost : 0 < foreignVertexCount
      (caiFuBoundedCopyPresentation P large).palette host.code := by
    rw [hcode]
    exact hpositive
  let chosen := firstForeignVertex
    (caiFuBoundedCopyPresentation P large).palette
    host.code hpositiveHost
  have hindex := caiFuActualFirstRightVertexProgram_selected
    P table large host hpositiveHost
  have hforeign := firstForeignVertex_foreign
    (caiFuBoundedCopyPresentation P large).palette
    host.code hpositiveHost
  have harity := (single_right_singleton_foreign_label
    (caiFuBoundedCopyPresentation P large)
    (caiFuActualTernarySignature table) rfl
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
  change inputCode.shape.arity vertex = 3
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
  change host.code.shape.arity chosen = 3
  exact harity

/-- The first selected vertex of a positive host is its first foreign right vertex. -/
theorem CaiFuActualPositiveHost.firstSelected_vertex_val
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (input : CaiFuActualPositiveHost P table) :
    (input.firstSelected P table).val.vertex.val =
      (caiFuActualFirstRightVertexProgram P).run input.val := by
  rfl

/-- The first selected vertex of a positive host lives in the host's code. -/
theorem CaiFuActualPositiveHost.firstSelected_code
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (input : CaiFuActualPositiveHost P table) :
    (input.firstSelected P table).val.code = input.val := by
  rfl

noncomputable def caiFuActualRawSelectedIndexProgram
    (P : Presentation 2) :
    Program Code (Code × ℕ) CodeBits
      (prodBitEncoding CodeBits natBitEncoding) :=
  (Program.identity CodeBits).fanout
    (caiFuActualFirstRightVertexProgram P)

/-- The first fixed actual ternary selected input is printed by one
standard TM2, uniformly over all source-dependent copy bounds. -/
noncomputable def caiFuActualFirstSelectedProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) :
    Program (CaiFuActualPositiveHost P table)
      CaiFuFixedActualSelectedInput
      (caiFuActualPositiveHostBitEncoding P table)
      caiFuFixedActualSelectedInputBitEncoding where
  run := CaiFuActualPositiveHost.firstSelected P table
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := CaiFuActualPositiveHost.firstSelected P table)
      (raw := (caiFuActualRawSelectedIndexProgram P).outputSize)
    · intro _; rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := CaiFuActualPositiveHost.firstSelected P table)
      (raw := (caiFuActualRawSelectedIndexProgram P).polytime)
    · intro _; rfl
    · intro input
      rfl

/-- Package a certified positive host into the uniform erased-bound
input. The raw-backed bytes are exactly the host code bytes. -/
def CaiFuActualPositiveHost.ofClosed
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]))
    (hpositive : 0 < foreignVertexCount
      (caiFuBoundedCopyPresentation P large).palette host.code) :
    CaiFuActualPositiveHost P table :=
  ⟨host.code, large, host, rfl, hpositive⟩

/-- The paid fixed scanner and the semantic first-foreign selector
produce the identical typed selected host for a positive source. -/
theorem CaiFuActualPositiveHost.ofClosed_firstSelected
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]))
    (hpositive : 0 < foreignVertexCount
      (caiFuBoundedCopyPresentation P large).palette host.code) :
    ((CaiFuActualPositiveHost.ofClosed P table large host hpositive
      ).firstSelected P table) =
    caiFuFixedActualForeignInput
      (caiFuBoundedCopyPresentation P large) table host
      (firstForeignVertex
        (caiFuBoundedCopyPresentation P large).palette
        host.code hpositive)
      (firstForeignVertex_foreign
        (caiFuBoundedCopyPresentation P large).palette
        host.code hpositive) := by
  apply Subtype.ext
  have hcode := CaiFuActualPositiveHost.firstSelected_code P table
    (CaiFuActualPositiveHost.ofClosed P table large host hpositive)
  have hvertex := CaiFuActualPositiveHost.firstSelected_vertex_val P table
    (CaiFuActualPositiveHost.ofClosed P table large host hpositive)
  change _ = (caiFuActualFirstRightVertexProgram P).run host.code
    at hvertex
  rw [caiFuActualFirstRightVertexProgram_selected P table large host
    hpositive] at hvertex
  cases hfirst : ((CaiFuActualPositiveHost.ofClosed P table large host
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
          (caiFuBoundedCopyPresentation P large).palette
          host.code hpositive := Fin.ext (hvertex'.symm.trans hvertex)
      cases hvertexEq
      rfl

/-- One source-independent positive insertion program built by
composing the paid fixed-label selector with the paid fixed-gadget
insertion. Its type mentions neither the source copy bound nor an
instance-specific palette. -/
noncomputable def caiFuActualPositiveInsertionProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false)) :
    Program (CaiFuActualPositiveHost P table) Code
      (caiFuActualPositiveHostBitEncoding P table)
      CodeBits :=
  actual.fixedActualSelectedInsertionProgram.comp
    (caiFuActualFirstSelectedProgram P table)

/-- The positive insertion program inserts the actual boundary at the first selected site. -/
@[simp] theorem caiFuActualPositiveInsertionProgram_run
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (input : CaiFuActualPositiveHost P table) :
    (caiFuActualPositiveInsertionProgram P table actual).run input =
      actual.fixedActualSelectedInsertionProgram.run
        (input.firstSelected P table) := rfl

/-- The uniform standard-TM2 one-step insertion is literally the
semantic first-foreign replacement in every larger copy palette.
The fixed gadget is chosen once, before the source is read. -/
theorem caiFuActualPositiveInsertionProgram_replaceForeign
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small large : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (hle : small ≤ large)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htableWide : ∀ ports : Fin 3 → Fin 2,
      (actual.widenCaiFuCopyBound hle).sourceValue ports =
        scalar * table ports)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]))
    (hpositive : 0 < foreignVertexCount
      (caiFuBoundedCopyPresentation P large).palette host.code) :
    (caiFuActualPositiveInsertionProgram P table actual).run
      (CaiFuActualPositiveHost.ofClosed P table large host hpositive) =
    (host.replaceForeign (caiFuBoundedCopyPresentation P large)
      [] [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        (caiFuBoundedCopyPresentation P large) table
        (actual.widenCaiFuCopyBound hle)
        scalar hscalar htableWide)
      (firstForeignVertex
        (caiFuBoundedCopyPresentation P large).palette
        host.code hpositive)
      (firstForeignVertex_foreign
        (caiFuBoundedCopyPresentation P large).palette
        host.code hpositive)).code := by
  rw [caiFuActualPositiveInsertionProgram_run,
    CaiFuActualPositiveHost.ofClosed_firstSelected]
  exact actual.fixedActualSelectedInsertionProgram_widenedReplacement
    P hle table scalar hscalar htableWide host _ _

end SymPlGH.Bridge
