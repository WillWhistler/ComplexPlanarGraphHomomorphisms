module

public import SymPlGH.Even.Direct.OrbitKeysStateProgram
public import SymPlGH.Even.Direct.OrbitKeysProgOwner

/-!
# The program of the keys of a state from the program of the nodes of an owner

See Lemma 14.34.

The program of the nodes of an owner `ownerKeysProgram` gives the delta forms of the owners that the program of the keys of a
state takes (`ownerKeysProgram_hO`); with it, the compressed program of the route computed from the program of the keys
carries the decorated words of the decorated replay of the route (`routeCompactDecoP_ownerKeys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.JoinProg (PieceB)

/-! ## The delta forms of the owners -/

section Instance

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
    (listBitEncoding PieceB)) (listOneP : Program ℕ Bool NB BB)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {I : OrbitIds listOne tsrc noRail} (O : OrbitIdPrograms I)

/-- **The program of the nodes of an owner gives the delta forms of the owners** (the hypothesis `hO` of
`keyWordBP_run`), when `piecesP` reads the pieces of the tables and `listOneP` the first letters of the lists. -/
theorem ownerKeysProgram_hO (TP : TablePieces listOne tsrc) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) (p : MacroState) :
    ∀ (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (D : List Unit), AddrsIn p.1.1 r →
      r.CircleTyped p.1.1 listOne tsrc → I.count p.1.1 r ≤ D.length →
        (ownerKeysProgram piecesP listOneP O).run ((((p, r), pb), (n, R)), D) = ownerNodesD n R listOne tsrc TP p pb r :=
  fun r pb n R D hA hr hD => ownerKeysProgram_run piecesP listOneP O TP hP hL p r pb n R D hA hr hD

end Instance

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

end Route

end SymPlGH.Record.Direct.OrbitKeys
