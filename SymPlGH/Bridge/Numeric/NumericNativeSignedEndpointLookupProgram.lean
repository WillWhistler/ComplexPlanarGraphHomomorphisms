module

public import SymPlGH.Bridge.Numeric.NumericNativeSignedEndpointRowsProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Source-paid vertex lookup for a signed native wire end

The W4 cut classifies each internal wire by whether its two signed
ends lie in the residual vertex set. This total TM2 lookup returns
the old vertex ID of the first matching signed end, with zero only
for absent or malformed keys. On well-formed native networks each
genuine signed internal end occurs exactly once.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericNativeSignedEndpointLookupProgram.N := natBitEncoding
open NumericNativeSignedEndpointLookupProgram
abbrev NumericNativeSignedEndpointLookupProgram.B := boolBitEncoding
abbrev NumericNativeSignedEndpointLookupProgram.NB := prodBitEncoding N B
abbrev NumericNativeSignedEndpointLookupProgram.Dart := prodBitEncoding NB N
abbrev NumericNativeSignedEndpointLookupProgram.LDart := listBitEncoding Dart
abbrev NumericNativeSignedEndpointLookupProgram.LNB := listBitEncoding NB
abbrev NumericNativeSignedEndpointLookupProgram.Input := prodBitEncoding LDart NB

/-- Total numeric lookup with a visible default for malformed input. -/
def numericNativeSignedEndVertex
    (ends : List NumericNativeSignedVertexEnd)
    (wire : ℕ) (negative : Bool) : ℕ :=
  (ends[ (ends.map Prod.fst).idxOf (wire, negative)]?.getD
    ((0, false), 0)).2

/-- Standard-TM2 endpoint lookup charged to the complete framed
signed-end row. -/
noncomputable def numericNativeSignedEndVertexProgram :
    Program (List NumericNativeSignedVertexEnd × (ℕ × Bool)) ℕ
      Input N := by
  let ends : Program _ _ Input LDart := projectFirst LDart NB
  let key : Program _ _ Input NB := projectSecond LDart NB
  let keys : Program _ _ Input LNB :=
    (mapFramedList (projectFirst NB N)).comp ends
  let position : Program _ _ Input N :=
    (firstIndexFramedList NB).comp (key.fanout keys)
  let entry : Program _ _ Input Dart :=
    (selectFramedListGetD Dart ((0, false), 0)).comp
      (position.fanout ends)
  exact (projectSecond NB N).comp entry

/-- `numericNativeSignedEndVertexProgram` computes `numericNativeSignedEndVertex`. -/
@[simp] theorem numericNativeSignedEndVertexProgram_run
    (ends : List NumericNativeSignedVertexEnd)
    (wire : ℕ) (negative : Bool) :
    numericNativeSignedEndVertexProgram.run
        (ends, (wire, negative)) =
      numericNativeSignedEndVertex ends wire negative := by
  have hkey : (projectFirst NB N).run =
      (Prod.fst : NumericNativeSignedVertexEnd → ℕ × Bool) := by
    funext entry
    rfl
  simp [numericNativeSignedEndVertexProgram,
    numericNativeSignedEndVertex, hkey]

end SymPlGH.Bridge
