module

public import SymPlGH.Bridge.Gadget.GadgetSubstitutionResources
public import SymPlGH.Diagram.CodeLabelledRawBackedEncoding

/-!
# Encoded shape-size bounds for repeated substitution

The circle counter is binary. Its numerical value can be exponentially
larger than its word, so output-size accounting keeps its bit length
separate from the ordinary shape tables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Encoding
open SymPlGH.Complexity

/-- Adding `increment` to a natural increases its canonical binary word
by at most `increment` bits. -/
theorem natBitEncoding_size_add_le
    (value increment : ℕ) :
    natBitEncoding.size (value + increment) ≤
      natBitEncoding.size value + increment := by
  induction increment with
  | zero => simp
  | succ increment ih =>
      calc
        natBitEncoding.size (value + (increment + 1)) =
            natBitEncoding.size ((value + increment) + 1) := by
          simp only [Nat.add_assoc]
        _ ≤ natBitEncoding.size (value + increment) + 1 :=
          natBitEncoding_size_succ_le _
        _ ≤ natBitEncoding.size value + (increment + 1) := by
          omega

/-- The actual non-circle table entries of a closed shape. -/
def shapeTableItems (code : LabelledCode (fun _ => Bool × ℕ)) : ℕ :=
  code.shape.flag_count + code.shape.vertexCount +
    code.shape.boundaryCount + code.shape.portCount

/-- At a closed code, every flag is a vertex port. -/
theorem ClosedPalettePlaneCode.shapeTableItems_eq
    {K : Type} {d : ℕ} {palette : Palette K d}
    (host : ClosedPalettePlaneCode palette) :
    shapeTableItems host.code =
      host.code.shape.vertexCount + 2 * host.code.shape.flag_count := by
  have hports := host.code.shape.portCount_add_boundaryCount_eq_flagCount
    host.plane.wellFormed
  have hclosed := host.closed
  simp only [shapeTableItems]
  omega

/-- A valid fixed-palette label has a uniform bit-size bound, independent
of its vertex arity and of the host instance. -/
theorem closedVertexLabel_size_le_of_supported
    {K : Type} {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hsupported : PaletteSupported palette code)
    (vertex : Fin code.shape.vertexCount) :
    (closedVertexLabelEncoding (code.shape.arity vertex)).size
        (code.signatureCode vertex) ≤
      palette.left.length + palette.right.length + 6 := by
  obtain ⟨index, hindex, _⟩ := hsupported vertex
  have hnumber : (code.signatureCode vertex).2 <
      palette.left.length + palette.right.length := by
    have hlt := index.isLt
    rw [hindex] at hlt
    cases hside : (code.signatureCode vertex).1 <;>
      simp [paletteSide, hside] at hlt <;> omega
  rcases hlabel : code.signatureCode vertex with ⟨side, number⟩
  simp only [hlabel] at hnumber
  rw [closedVertexLabelEncoding, prodBitEncoding_size]
  simp only [boolBitEncoding_size, natBitEncoding_size_eq_natSize]
  have hsize := natSize_le_self number
  omega

end SymPlGH.Bridge
