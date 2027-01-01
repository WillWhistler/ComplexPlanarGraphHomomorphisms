module

public import SymPlGH.Problem.FramedCheckerboardReplayEntrance

/-!
# Write the original fringe bindings

Original root slots use the combined site numerals. The decoder at
site `i` is already saved at word handle `i + 1`, with zero reserved
for the empty word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_initialFringeDirectory := natBitEncoding
abbrev B_initialFringeDirectory := boolBitEncoding
abbrev InitialFringeDirectory.Tag := prodBitEncoding B_initialFringeDirectory N_initialFringeDirectory
open InitialFringeDirectory
abbrev InitialFringeDirectory.Bindings := prodBitEncoding (listBitEncoding N_initialFringeDirectory) (listBitEncoding B_initialFringeDirectory)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_initialFringeDirectory := FieldedNonzeroConnectedInput D.residuePalette
private abbrev original (x : Input_initialFringeDirectory D) := x.val.val.val.val
private abbrev graph (x : Input_initialFringeDirectory D) := (original D x).graph
private abbrev sites (x : Input_initialFringeDirectory D) := (graph D x).val.leftVertices + (graph D x).val.rightVertices

/-- Allocate exactly one saved handle and one shore tag per printed
original decoder row, with the same site numerals as the root slots. -/
def framedInitialFringeDirectoryProgram :
    Program (Input_initialFringeDirectory D) (List ℕ × List Bool) (fieldedNonzeroConnectedInputBits D.residuePalette) Bindings :=
  let handles := (mapFramedList (successor.comp (projectFirst N_initialFringeDirectory Tag))).comp (enumerateFramedList Tag)
  let shores := mapFramedList (projectFirst B_initialFringeDirectory N_initialFringeDirectory)
  (handles.fanout shores).comp (framedInitialDecoderTaggedRowsProgram D)

end SymPlGH.Record
