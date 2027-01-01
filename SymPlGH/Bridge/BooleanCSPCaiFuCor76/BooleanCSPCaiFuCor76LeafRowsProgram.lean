module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76LeafPlane
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-paid physical rows for the Cai–Fu unary-leaf compiler

The original edge identifier and its new leaf identifier are printed
together for every existing physical left port. Two retained framed-row
hosts reuse the binary edge count across all rows and ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuCor76LeafRowsProgram := natBitEncoding
abbrev L_booleanCSPCaiFuCor76LeafRowsProgram := listBitEncoding N_booleanCSPCaiFuCor76LeafRowsProgram
abbrev BooleanCSPCaiFuCor76LeafRowsProgram.LL := listBitEncoding L_booleanCSPCaiFuCor76LeafRowsProgram
open BooleanCSPCaiFuCor76LeafRowsProgram

/-- Print `[e, E + e]` from the encoded edge count and old edge ID. -/
noncomputable def caiFuCor76LeafPortProgram :
    Program (ℕ × ℕ) (List ℕ) (prodBitEncoding N_booleanCSPCaiFuCor76LeafRowsProgram N_booleanCSPCaiFuCor76LeafRowsProgram) L_booleanCSPCaiFuCor76LeafRowsProgram := by
  let old : Program (ℕ × ℕ) ℕ (prodBitEncoding N_booleanCSPCaiFuCor76LeafRowsProgram N_booleanCSPCaiFuCor76LeafRowsProgram) N_booleanCSPCaiFuCor76LeafRowsProgram :=
    projectSecond N_booleanCSPCaiFuCor76LeafRowsProgram N_booleanCSPCaiFuCor76LeafRowsProgram
  let fresh : Program (ℕ × ℕ) ℕ (prodBitEncoding N_booleanCSPCaiFuCor76LeafRowsProgram N_booleanCSPCaiFuCor76LeafRowsProgram) N_booleanCSPCaiFuCor76LeafRowsProgram :=
    add
  exact (appendFramedList N_booleanCSPCaiFuCor76LeafRowsProgram).comp
    (((singletonFramedList N_booleanCSPCaiFuCor76LeafRowsProgram).comp old).fanout
      ((singletonFramedList N_booleanCSPCaiFuCor76LeafRowsProgram).comp fresh))

/-- The leaf port program replaces an edge by itself and its leaf copy. -/
@[simp] theorem caiFuCor76LeafPortProgram_run
    (count edge : ℕ) :
    caiFuCor76LeafPortProgram.run (count, edge) =
      [edge, count + edge] := by
  simp [caiFuCor76LeafPortProgram]

/-- Interleave every old edge in one variable row with its new unary
leaf edge. The retained edge count is parsed once. -/
noncomputable def caiFuCor76LeafRowProgram :
    Program (ℕ × List ℕ) (List ℕ) (prodBitEncoding N_booleanCSPCaiFuCor76LeafRowsProgram L_booleanCSPCaiFuCor76LeafRowsProgram) L_booleanCSPCaiFuCor76LeafRowsProgram :=
  (flattenFramedList N_booleanCSPCaiFuCor76LeafRowsProgram).comp
    (retainedWordRow caiFuCor76LeafPortProgram)

/-- The leaf row program replaces each edge of a row by itself and its leaf copy. -/
@[simp] theorem caiFuCor76LeafRowProgram_run
    (count : ℕ) (row : List ℕ) :
    caiFuCor76LeafRowProgram.run (count, row) =
      row.flatMap fun edge => [edge, count + edge] := by
  simp [caiFuCor76LeafRowProgram, List.flatMap_def]

/-- Repeat the source-paid row printer for every existing physical
variable row, including empty and repeated-port rows. -/
noncomputable def caiFuCor76LeafRowsProgram :
    Program (ℕ × List (List ℕ)) (List (List ℕ))
      (prodBitEncoding N_booleanCSPCaiFuCor76LeafRowsProgram LL) LL :=
  retainedWordRow caiFuCor76LeafRowProgram

/-- The leaf rows program applies the leaf row program to each row. -/
@[simp] theorem caiFuCor76LeafRowsProgram_run
    (count : ℕ) (rows : List (List ℕ)) :
    caiFuCor76LeafRowsProgram.run (count, rows) =
      rows.map (fun row => row.flatMap
        (fun edge => [edge, count + edge])) := by
  simp [caiFuCor76LeafRowsProgram]

/-- The printed physical rows are exactly the rows of the explicit
enlarged incidence code, with original edge names unchanged. -/
theorem caiFuCor76LeafRowsProgram_exact (base : RawCode) :
    caiFuCor76LeafRowsProgram.run
      (base.edgeCount,
        base.left.map (fun row => row.ports.map Fin.val)) =
      (caiFuCor76LeafGeometryCode base).left.map
        (fun row => row.ports.map Fin.val) := by
  rw [caiFuCor76LeafRowsProgram_run]
  simp only [caiFuCor76LeafGeometryCode, caiFuCor76LeafCode,
    List.map_map]
  apply List.map_congr_left
  intro row _
  simp [caiFuCor76LeafLeftRow,
    List.map_flatMap, List.flatMap_map,
    caiFuCor76OldEdge, caiFuCor76LeafEdge, Nat.add_comm]

end SymPlGH.Bridge
