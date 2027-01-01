module

public import SymPlGH.Problem.Four.FourPortZeroPinRawRecovery
public import SymPlGH.Problem.ZeroPinKernelPowers
public import SymPlGH.Complexity.Structured.FramedUnaryIndices

/-!
# The positive powers-of-two sample grid

Each sample path length is printed in unary. A separate field program reads
the corresponding node with the same index, in the original exact field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Statement SymPlGH.Problem.CSP
open PlanarHom.Boolean (Cube)

abbrev FourPortZeroPinSampleGrid.RawBits := RawInstance.complexityBitEncoding
open FourPortZeroPinSampleGrid
abbrev FourPortZeroPinSampleGrid.Unary := unaryNatBitEncoding

/-- There are `exponent * ports + 1` positive path lengths. -/
def zeroPinSamplePathLengthsProgram (exponent : ℕ) :
    Program RawInstance (List ℕ) RawBits (listBitEncoding Unary) := by
  let product := mulUnary.comp ((constant RawBits Unary exponent).fanout zeroPinScopeCountProgram)
  let count := successorUnary.comp product
  let indices := (framedUnaryIndices unitBitEncoding).comp unaryMarkers
  exact (mapFramedList successorUnary).comp (indices.comp count)

/-- Running `zeroPinSamplePathLengthsProgram` on `input` returns `List.ofFn (fun i : Fin (exponent
    * input.scopeEntryCount + 1) => i.val + 1)`. -/
@[simp] theorem zeroPinSamplePathLengthsProgram_run (exponent : ℕ) (input : RawInstance) :
    (zeroPinSamplePathLengthsProgram exponent).run input =
      List.ofFn (fun i : Fin (exponent * input.scopeEntryCount + 1) => i.val + 1) := by
  simp only [zeroPinSamplePathLengthsProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    successorUnary_run, mulUnary_run, constant_run, zeroPinScopeCountProgram_run, framedUnaryIndices_run,
    unaryMarkers, List.length_replicate]
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

variable (P : Presentation 2)

def nodePower : Program ℕ P.K Unary P.bitEncoding :=
  P.fieldPowerMarkersProgram.comp ((constant Unary P.bitEncoding 2).fanout unaryMarkers)

@[simp] theorem nodePower_run (exponent : ℕ) : (nodePower P).run exponent = (2 : P.K)^exponent := by
  simp [nodePower, unaryMarkers]

/-- Print the field nodes for that exact row of positive path lengths. -/
def zeroPinSampleNodesProgram (exponent : ℕ) : Program RawInstance (List P.K) RawBits (listBitEncoding P.bitEncoding) :=
  (mapFramedList (nodePower P)).comp (zeroPinSamplePathLengthsProgram exponent)

/-- The zero-pin sample nodes are the powers `2 ^ (i + 1)` for `i` from `0` to `exponent *
    scopeEntryCount`. -/
@[simp] theorem zeroPinSampleNodesProgram_run (exponent : ℕ) (input : RawInstance) :
    (zeroPinSampleNodesProgram P exponent).run input =
      List.ofFn (fun i : Fin (exponent * input.scopeEntryCount + 1) => (2 : P.K)^(i.val+1)) := by
  simp only [zeroPinSampleNodesProgram, Program.comp_run, mapFramedList_run, zeroPinSamplePathLengthsProgram_run,
    List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => nodePower_run P (i.val+1))

variable {d : ℕ} (basis : Module.Basis (Fin d) ℚ P.K)

end SymPlGH.SheetSelector
