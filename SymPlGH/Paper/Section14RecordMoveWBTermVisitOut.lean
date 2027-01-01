module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeVerts
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRoot
public import SymPlGH.Paper.Section14RecordMoveWBTermStages

/-!
# The unshaded bigon on records: the shapes after the visit that the merge reads (Theorem 14.10)

After the host visit of the term `τ`, the tree of the vertex of the dart `i` of the bigon is the root crossing of the
visit (`Record.mgRoot`) above a tree whose first child is the chain of the deleted `P`, and the tree of the vertex of
`F i` has the bare corner of the deleted `Q` as its first child (`MergeShape`); the root crossing reads the root strip
of the visit: the string of the stack `psQ` of `Q`, its first sides, and the leaving side of the visit of `d`, as the
state after the visit lists it (`OState.wbVisitDesc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- **The shapes after the visit** that the merge reads, at the dart number `i` of `d`, the root corner `X` of the
vertex of `d` visited when `vis`. -/
def wbVisitOutShape (Kt : OpenKit) (vac : Letter → ℕ → ℂ) {E : Type} [Fintype E] [DecidableEq E] (st : OState E)
    (c d : E) (τ : NFTerm) (r : Record) (nm : Naming) (i : ℕ) (vis : Bool) : Prop :=
  MergeShape r nm i (r.mgRoot i vis) (stackWord (wbVacOut Kt vac st c d τ).2.1)
    (stackFirst (wbVacOut Kt vac st c d τ).2.1)
    ((st.liftAt c).wbVisitDesc Kt vac ((st.liftAt c).wbClear Kt d) d ((st.liftAt c).wbRecY d).1
      ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d) ((st.liftAt c).wbPartsY d).2.2 τ
      ((st.liftAt c).wbRecX d).1).1

end SymPlGH.Paper.Section14Record
