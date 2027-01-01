module

public import SymPlGH.Problem.Bipartite.BipartiteNumericCorrectness
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter
public import PlanarHom.LocalProgramBridge
public import PlanarHom.PromiseFP

/-!
# Official two-sorted query writer under the computed proper-side promise

The physical numeric graph writer is followed by the public
serializer. Exact equality with `numberedCode` supplies the plane proof
without adding it to the word. This module keeps the proper-side
promise explicit; the rejection branch is handled by the public
bipartition test.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.TwoSorted

noncomputable section

/-- Inputs whose computed side table is proper. -/
abbrev ProperBipartiteInput :=
  {input : PlaneGraphInput //
    IsProperSide input (bipartiteSide input)}

/-- The bit encoding of `ProperBipartiteInput`. -/
def properBipartiteInputBits :
    PlanarHom.Complexity.BitEncoding ProperBipartiteInput :=
  publicInputBits.restrict
    (fun input => IsProperSide input (bipartiteSide input))

/-- The official planar two-sorted query on a source input with a
proper computed bipartition. -/
def properBipartiteTypedInput
    (input : ProperBipartiteInput) :
    SymPlGH.TwoSorted.PlaneInput :=
  numberedPlaneInput input.val (bipartiteSide input.val)
    input.property

/-- A standard polynomial-time bit program prints the official
public two-sorted graph word from the public GH word on the stated
proper-side promise. -/
theorem properBipartiteTypedInput_fp :
    FP properBipartiteInputBits
      (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
      properBipartiteTypedInput := by
  have hnumeric : FP properBipartiteInputBits
      (BitEncoding.ofLocal SymPlGH.TwoSorted.graphNumericEncoding)
      (fun input : ProperBipartiteInput =>
        bipartiteNumericCode input.val) := by
    have h := FP.transportInput
      (ea := properBipartiteInputBits)
      (eb := publicInputBits)
      (view := Subtype.val)
      (fun _ => rfl) bipartiteNumericCode_fp
    exact h
  have hgraph := hnumeric.comp
    (FP.ofLocalProgram
      SymPlGH.TwoSorted.GraphCode.numericToPublicProgram)
  exact hgraph.transportOutput
    (ec := BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
    (g := properBipartiteTypedInput)
    (fun input => by
      change (SymPlGH.TwoSorted.GraphCode.numericToPublicProgram.run
        (bipartiteNumericCode input.val) |> fun graph =>
        (BitEncoding.ofLocal _).encode graph) =
        (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits).encode
          (properBipartiteTypedInput input)
      rw [SymPlGH.TwoSorted.GraphCode.numericToPublicProgram_run]
      rw [bipartiteNumericCode_eq_numberedCode input.val input.property]
      rfl)

/-- The same machine at the local structured-program interface. -/
def properBipartiteTypedInputProgram :
    SymPlGH.Complexity.Structured.Program
      ProperBipartiteInput SymPlGH.TwoSorted.PlaneInput
      properBipartiteInputBits.toFinEncoding
      SymPlGH.TwoSorted.publicInputBits :=
  properBipartiteTypedInput_fp.toLocalProgram
    SymPlGH.TwoSorted.publicInputBits (fun _ => rfl)

/-- Running `properBipartiteTypedInputProgram` on `input` returns `properBipartiteTypedInput
    input`. -/
@[simp] theorem properBipartiteTypedInputProgram_run
    (input : ProperBipartiteInput) :
    properBipartiteTypedInputProgram.run input =
      properBipartiteTypedInput input := rfl

/-- Relabeling and edgewise reorientation preserve the exact
symmetric-block GH value of the official query. -/
theorem properBipartiteTypedInput_symmetricBlock_value_eq
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours)
    (input : ProperBipartiteInput) :
    value P.symmetricBlockPresentation
      (properBipartiteTypedInput input).toOrdinaryInput =
      value P.symmetricBlockPresentation input.val :=
  numberedPlaneInput_symmetricBlock_value_eq P input.val
    (bipartiteSide input.val) input.property

end
end SymPlGH.GHStatement
