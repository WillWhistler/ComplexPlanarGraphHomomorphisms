module

public import SymPlGH.Paper.Section15PiecesCentreUnit

/-!
# Lemma 15.72 (Step 9: transport): the algebra of a piece and the minimal projections at its ends

* `piece_algebra_transport`: of **Lemma 15.72**, the algebra of a cut piece in signed coordinates and
  the transport of minimal realisable central projections: for the pieces of a family at an atom of
  the whole lifts, with the lifts split, signed coordinates exist, and in them the algebra of a piece
  of dimension `d` is `End(S)`, `S = ℂ^(p|q)`, `p + q = d`, a passage being the super flip and the trace
  of a projection its rank (`pieces_c`), at the cells with `d` the residual dimension
  (`pieces_c_cells`); and for minimal realisable central projections `h`, `k'` under the two end
  projections of a piece, `hY = Yk' ≠ 0` or `hYk' = 0`, with exactly one `k'` for each `h` and one `h`
  for each `k'` (`pieces_d`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Paper.Section15

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.72** (Step 9), the algebra of a piece and the minimal projections: in signed
coordinates the algebra of a piece is `End(ℂ^(p|q))`, `p + q` its dimension, the residual dimension at
the cells, a passage being the super flip and the trace of a projection its rank; and for minimal
realisable central projections `h`, `k'` under the two end projections, `hY = Yk' ≠ 0` or `hYk' = 0`,
with exactly one `k'` for each `h` and exactly one `h` for each `k'`. -/
theorem piece_algebra_transport :
    type_of% @pieces_c ∧ type_of% @pieces_c_cells ∧ RNatBentWholePieces :=
  ⟨@pieces_c, @pieces_c_cells, pieces_d⟩

end SymPlGH.Paper.Section15Steps
