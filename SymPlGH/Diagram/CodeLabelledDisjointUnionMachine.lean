module

public import SymPlGH.Diagram.CodeLabelledRawBackedEncoding
public import SymPlGH.Diagram.CodeRawBackedEncoding
public import SymPlGH.Diagram.CodeDisjoint
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Source.DisjointUnionGenus

/-!
# Polynomial-time disjoint union of constant-type labelled codes

A labelled code with labels in one fixed type has exactly the same bits as a
shape paired with its flat list of vertex labels. This lets the
shape disjoint-union machine and opaque framed-list append machine act in
parallel. The bit equalities below transport their finite TM2 witness to the
dependent labelled-code type; no cost is assigned to evaluating a Lean
function on the labels.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Concatenate the vertex labels in the two canonical vertex segments. -/
def disjointUnionConstant {α : Type}
    (first second : LabelledCode (fun _ => α)) :
    LabelledCode (fun _ => α) where
  shape := first.shape.disjointUnion second.shape
  signatureCode := Fin.append first.signatureCode second.signatureCode

/-- The disjoint union of labelled codes has the disjoint union shape. -/
@[simp]
theorem disjointUnionConstant_shape {α : Type}
    (first second : LabelledCode (fun _ => α)) :
    (disjointUnionConstant first second).shape =
      first.shape.disjointUnion second.shape :=
  rfl

/-- Product encoding of a shape and its ordinary list of fixed-type labels. -/
def flatEncoding {α : Type} (encoding : BitEncoding α) :
    BitEncoding (ShapeCode × List α) :=
  prodBitEncoding ShapeCode.rawBackedBitEncoding
    (listBitEncoding encoding)

/-- Forget the dependent table type, retaining the exact vertex order. -/
def flat (α : Type) (code : LabelledCode (fun _ => α)) :
    ShapeCode × List α :=
  (code.shape, List.ofFn code.signatureCode)

private theorem finitePi_constant_encode {α : Type}
    (encoding : BitEncoding α)
    {n : ℕ} (table : Fin n → α) :
    (finitePiBitEncoding (fun _ : Fin n => encoding)).encode table =
      (listBitEncoding encoding).encode (List.ofFn table) := by
  change (listBitEncoding bitstringEncoding).encode
      (List.ofFn fun index => encoding.encode (table index)) = _
  simpa only [List.map_ofFn, Function.comp_def] using
    listBitEncoding_encode_map_of_encode_eq
    encoding bitstringEncoding encoding.encode (fun _ => rfl)
      (List.ofFn table)

/-- Flattening a constant-type vertex table changes no input bit. -/
theorem rawBacked_encode_eq_flat {α : Type}
    (encoding : BitEncoding α)
    (code : LabelledCode (fun _ => α)) :
    (flatEncoding encoding).encode (flat α code) =
      (rawBackedBitEncoding (fun _ => encoding)).encode code := by
  change
    (prodBitEncoding ShapeCode.rawBackedBitEncoding
      (listBitEncoding encoding)).encode
        (code.shape, List.ofFn code.signatureCode) =
    (prodBitEncoding ShapeCode.rawBackedBitEncoding
      bitstringEncoding).encode
        (code.shape,
          (finitePiBitEncoding
            (fun _ : Fin code.shape.vertexCount => encoding)).encode
              code.signatureCode)
  simp only [prodBitEncoding_encode]
  rw [finitePi_constant_encode]
  rfl

/-- The flat form of a disjoint union is the disjoint union of the shapes with the labels of the
    first code followed by those of the second. -/
theorem flat_disjointUnionConstant {α : Type}
    (first second : LabelledCode (fun _ => α)) :
    flat α (disjointUnionConstant first second) =
      (first.shape.disjointUnion second.shape,
        (List.ofFn first.signatureCode) ++
          List.ofFn second.signatureCode) := by
  simp only [flat, disjointUnionConstant,
    List.ofFn_fin_append]

/-- A standard-bit structured program on the flat representation. Its shape
and label operations run in parallel after finite product routing. -/
noncomputable def flatDisjointUnionProgram {α : Type}
    (encoding : BitEncoding α) :
    Program
      ((ShapeCode × List α) × (ShapeCode × List α))
      (ShapeCode × List α)
      (prodBitEncoding (flatEncoding encoding)
        (flatEncoding encoding))
      (flatEncoding encoding) := by
  let getFirst :=
    projectFirst (flatEncoding encoding) (flatEncoding encoding)
  let getSecond :=
    projectSecond (flatEncoding encoding) (flatEncoding encoding)
  let firstShape :=
    (projectFirst ShapeCode.rawBackedBitEncoding
      (listBitEncoding encoding)).comp getFirst
  let secondShape :=
    (projectFirst ShapeCode.rawBackedBitEncoding
      (listBitEncoding encoding)).comp getSecond
  let firstLabels :=
    (projectSecond ShapeCode.rawBackedBitEncoding
      (listBitEncoding encoding)).comp getFirst
  let secondLabels :=
    (projectSecond ShapeCode.rawBackedBitEncoding
      (listBitEncoding encoding)).comp getSecond
  let shapePair := firstShape.fanout secondShape
  let labelPair := firstLabels.fanout secondLabels
  let operation :=
    ShapeCode.disjointUnionProgramRawBacked.parallel
      (appendFramedList encoding)
  exact (operation.comp (shapePair.fanout labelPair)).transport
    (fun input =>
      (input.1.1.disjointUnion input.2.1,
        input.1.2 ++ input.2.2))
    (fun _ => rfl)

/-- A concrete standard two-tape machine for labelled disjoint union under
the raw-backed shape and flat vertex-label encoding. -/
noncomputable def disjointUnionConstantProgramRawBacked {α : Type}
    (encoding : BitEncoding α) :
    Program
      (LabelledCode (fun _ => α) × LabelledCode (fun _ => α))
      (LabelledCode (fun _ => α))
      (prodBitEncoding
        (rawBackedBitEncoding (fun _ => encoding))
        (rawBackedBitEncoding (fun _ => encoding)))
      (rawBackedBitEncoding (fun _ => encoding)) where
  run input := disjointUnionConstant input.1 input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input :
        LabelledCode (fun _ => α) × LabelledCode (fun _ => α) =>
          (flat α input.1, flat α input.2))
      (function := fun input =>
        disjointUnionConstant input.1 input.2)
      (raw := (flatDisjointUnionProgram encoding).outputSize)
    · intro input
      rcases input with ⟨first, second⟩
      simp only [prodBitEncoding_encode, rawBacked_encode_eq_flat]
    · intro input
      rcases input with ⟨first, second⟩
      change (flatEncoding encoding).encode
          (first.shape.disjointUnion second.shape,
            List.ofFn first.signatureCode ++
              List.ofFn second.signatureCode) = _
      rw [← flat_disjointUnionConstant]
      exact rawBacked_encode_eq_flat encoding _
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        LabelledCode (fun _ => α) × LabelledCode (fun _ => α) =>
          (flat α input.1, flat α input.2))
      (function := fun input =>
        disjointUnionConstant input.1 input.2)
      (raw := (flatDisjointUnionProgram encoding).polytime)
    · intro input
      rcases input with ⟨first, second⟩
      simp only [prodBitEncoding_encode, rawBacked_encode_eq_flat]
    · intro input
      rcases input with ⟨first, second⟩
      change (flatEncoding encoding).encode
          (first.shape.disjointUnion second.shape,
            List.ofFn first.signatureCode ++
              List.ofFn second.signatureCode) = _
      rw [← flat_disjointUnionConstant]
      exact rawBacked_encode_eq_flat encoding _

end SymPlGH.Diagram.LabelledCode
