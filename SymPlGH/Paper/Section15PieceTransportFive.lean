module

public import SymPlGH.Paper.Section15PieceTransportClauses
public import SymPlGH.Paper.Section15PiecesMinimalEnds
public import SymPlGH.Paper.Section15Pieces
public import SymPlGH.Paper.Section15PieceTransportCuts
public import SymPlGH.Paper.Section15PieceTransportCells
public import SymPlGH.Paper.Section15PieceTransportPrinted
public import SymPlGH.Paper.Section15PieceTransportCellTests

/-!
# Lemma 15.72 (Step 9: transport), the five clauses together

`lemma_15_72`: the clauses (i), (ii), (iii) and the transport of (v) in the whole lifts
(`Section15Steps.lemma_15_72_core`); the finite test of (iii) (`Section15Steps.scalar_of_gens`); (iii) in full for the
printed `𝒞` at the whole lifts of a cell with the projection rules: the finite test, `𝒞` a commutative algebra closed
under adjoints containing every realisable central projection and the closed diagrams of the lifts, the two actions
agreeing on `𝒩 ⊗ X`, and the cuts under a realisable projection with every element of `𝒞` a scalar on each cut, over a
field splitting the centre (`Section15Steps.TestLifts.lemma_15_72_iii`); the same at every record frame, whose field
splits the centre (`Section15Steps.lemma_15_72_iii_atFrames`), and at the cell with the tests of the cuts on the
two-letter parts and their projection rule (`RNatCell.lemma_15_72_iii_cellTests`); at the
cells, the realisable central projections in `𝒞` with (i) and the cuts of (iii) (`Section15Steps.lemma_15_72_at_cells`)
and (T1) (`Section15Steps.cutTransport_at_cells`); (ii) in signed coordinates (`pieces_c`); (iv) at every cell
(`rnatBentWholePiecesEnds_of`); (v) (T1) `lemma_15_74`, (T2) `transport_along_string`, (T3) `insertion_arcs`.

Paper: Lemma 15.72.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.72** (Step 9: transport), its five clauses: (i), (ii) and (iii) in the whole lifts and the transport of
(v) (`Section15Steps.lemma_15_72_core`); the finite test of (iii) (`Section15Steps.scalar_of_gens`); (iii) in full for the
printed `𝒞` (`Section15Steps.TestLifts.lemma_15_72_iii`), at every record frame
(`Section15Steps.lemma_15_72_iii_atFrames`) and at the cell with the tests of the cuts
(`Evaluation.Odd.Record.RNatCell.lemma_15_72_iii_cellTests`); at the cells, where the realisable central projections lie in
`𝒞`, (i) and the cuts of (iii) (`Section15Steps.lemma_15_72_at_cells`) and (T1) (`Section15Steps.cutTransport_at_cells`);
(ii) in signed coordinates, the algebra of a piece being `End(S)`,
`S = ℂ^(p|q)`, with the trace of a projection its rank (`pieces_c`); (iv) at every cell, under the end projections
(`rnatBentWholePiecesEnds_of`); (v) (T1) for every cut below a minimal realisable projection
(`Section15Steps.lemma_15_74`), (T2) (`Section15Steps.transport_along_string`) and (T3)
(`Section15Steps.insertion_arcs`). -/
theorem lemma_15_72 :
    type_of% @Section15Steps.lemma_15_72_core ∧ type_of% @Section15Steps.scalar_of_gens ∧
      type_of% @Section15Steps.TestLifts.lemma_15_72_iii ∧ type_of% @Section15Steps.lemma_15_72_iii_atFrames ∧
      type_of% @Evaluation.Odd.Record.RNatCell.lemma_15_72_iii_cellTests ∧
      type_of% @Section15Steps.lemma_15_72_at_cells ∧
      type_of% @Section15Steps.cutTransport_at_cells ∧ type_of% @pieces_c ∧ RNatBentWholePiecesEnds ∧
      type_of% @Section15Steps.lemma_15_74_core ∧ type_of% @Section15Steps.transport_along_string_core ∧
      type_of% @Section15Steps.insertion_arcs :=
  ⟨@Section15Steps.lemma_15_72_core, @Section15Steps.scalar_of_gens, @Section15Steps.TestLifts.lemma_15_72_iii,
    @Section15Steps.lemma_15_72_iii_atFrames, @Evaluation.Odd.Record.RNatCell.lemma_15_72_iii_cellTests,
    @Section15Steps.lemma_15_72_at_cells, @Section15Steps.cutTransport_at_cells, @pieces_c,
    rnatBentWholePiecesEnds_of, @Section15Steps.lemma_15_74_core, @Section15Steps.transport_along_string_core,
    @Section15Steps.insertion_arcs⟩

end SymPlGH.Paper.Section15
