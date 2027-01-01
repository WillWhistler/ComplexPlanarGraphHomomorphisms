module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossover
public import SymPlGH.Problem.Counting.CountingOneInThreeCNF

/-!
# A numbered twelve-clause one-in-three crossover

Boundary variables `x,y,x',y'` have indices `0,1,2,3`; the shared
equivalence output is `4`. The top, right, bottom, and left NOR-EQV gates
have private `(n,i,j)` triples `5–7`, `8–10`, `11–13`, and `14–16`.
Each gate contributes three positive one-in-three clauses. The literal
numbered formula has exactly the abstract crossover's satisfying states.
Its planar incidence embedding and physical source writer remain separate.
-/

@[expose] public section

namespace SymPlGH.Problem

/-- Four copies of the three-clause NOR-EQV gate sharing index `4`. -/
def oneInThreeCrossoverFormula : PositiveOneInThreeCNF where
  varCount := 17
  clauses :=
    [(0, 6, 5), (1, 7, 5), (4, 6, 7),
     (1, 9, 8), (2, 10, 8), (4, 9, 10),
     (2, 12, 11), (3, 13, 11), (4, 12, 13),
     (3, 15, 14), (0, 16, 14), (4, 15, 16)]

/-- Encode a structured state as the seventeen numbered bits. The
shared `e` field is `centre`; other witness fields have separate slots. -/
def oneInThreeCrossoverBitsOfState
    (state : OneInThreeCrossoverState) : Fin 17 → Bool :=
  ![state.x, state.y, state.xPrime, state.yPrime, state.centre,
    state.top.n, state.top.i, state.top.j,
    state.right.n, state.right.i, state.right.j,
    state.bottom.n, state.bottom.i, state.bottom.j,
    state.left.n, state.left.i, state.left.j]

end SymPlGH.Problem
