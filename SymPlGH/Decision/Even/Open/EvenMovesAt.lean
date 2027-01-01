module

public import SymPlGH.Decision.Even.Open.StateLYDMove
public import SymPlGH.Decision.Even.Open.OpenMovesCert
public import SymPlGH.Decision.Even.Open.StateLXMove
public import SymPlGH.Decision.Even.Open.StateBDMove
public import SymPlGH.Decision.Even.Open.StateBBAbsNorm
public import SymPlGH.Decision.Even.Open.StateWBStep
public import SymPlGH.Decision.Even.Open.StateWLPStep
public import SymPlGH.Decision.Even.Open.EndClosed
public import SymPlGH.Decision.Even.Open.SeedMaps
public import SymPlGH.Decision.Even.Open.SeedCert
public import SymPlGH.Decision.Even.Open.EvenMoves

/-!
# The open moves at the even certificates

See Section 42. At a passing certificate the laws of the kit
(`kitLaws_of_cert`), what the white moves read of the plane maps (`whiteLaws_cert`, `whiteLaws_zero`) and the
planarity of closed trees (`closedPlane_cert`, `closedPlane_zero`) make every move of the open induction a
transition (`openTransitions_of_moves`): M2, the black and the white bigons, the black leaf petal in its three
shapes (`u = x`, `u = y`, and both ends of degree two, where the tree of `x` is retained as a detached marked tree),
the white leaf petal and the outer black bigons. This holds at a certificate with remainders (`movesCert`) and at
one without (`movesZero`), and with the seed maps (`seedMapsAt`) it gives the open moves of the even branch at every
passing certificate (`evenMovesAt_moreQ`).
-/

@[expose] public section

namespace SymPlGH.Decision.Even.Open

/-- **The moves at a certificate with remainders** (for Theorem 42.1): every move of the open induction is a
transition of the states with the invariant. -/
theorem movesCert : MovesCert := by
  intro c cc s A L hv hlits hex ha hD hl hs hok hpos
  have laws := kitLaws_of_cert (evenValid_moreT_of_moreQ' hv) hlits hex
  have wl := whiteLaws_cert hv hlits hex ha hD hl hs hok hpos
  have hcl := closedPlane_cert hv hlits hex ha hD hl hs hok hpos
  apply openTransitions_of_moves
  · exact fun st hst => hst.inv.sel
  · exact MoveTransitions.toQ (m2_moveTransitions laws)
  · exact MoveTransitionsQ.of_colours (MoveTransitions.toQ (bb_moveTransitions laws))
      (MoveTransitions.toQ (wbTransitions laws wl))
  · exact MoveTransitionsQ.of_colours
      (bl_moveTransitionsQ laws (lx_transitionsQ laws hcl) (ly_transitionsQ laws hcl) (lyd_transitionsQ laws hcl))
      (MoveTransitions.toQ (wlpTransitions laws wl))
  · exact bo_moveTransitions laws

/-- **The moves at a certificate without remainders** (for Theorem 42.1), for the scalar region maps. -/
theorem movesZero : MovesZero := by
  intro c cc s A L hv hlits hex ha hs hok h0
  have laws := kitLaws_of_cert (evenValid_moreT_of_moreQ' hv) hlits hex
  have wl := whiteLaws_zero hv hlits hex ha hs hok h0
  have hcl := closedPlane_zero hv hlits hex ha hs hok h0
  apply openTransitions_of_moves
  · exact fun st hst => hst.inv.sel
  · exact MoveTransitions.toQ (m2_moveTransitions laws)
  · exact MoveTransitionsQ.of_colours (MoveTransitions.toQ (bb_moveTransitions laws))
      (MoveTransitions.toQ (wbTransitions laws wl))
  · exact MoveTransitionsQ.of_colours
      (bl_moveTransitionsQ laws (lx_transitionsQ laws hcl) (ly_transitionsQ laws hcl) (lyd_transitionsQ laws hcl))
      (MoveTransitions.toQ (wlpTransitions laws wl))
  · exact bo_moveTransitions laws

/-- **The open moves of the even branch** (Theorem 42.1) at every passing certificate. -/
theorem evenMovesAt_moreQ : Cert.EvenMovesAt Cert.moreQ :=
  evenMovesAt_of_moves seedMapsAt movesCert movesZero

end SymPlGH.Decision.Even.Open
