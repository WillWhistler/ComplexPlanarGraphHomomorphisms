module

public import SymPlGH.Evaluation.Odd.Record.PrefixCupFibre
public import SymPlGH.Evaluation.Odd.Record.ParityLawBlocks
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitAct
public import SymPlGH.Evaluation.Odd.Record.Reflection
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.GapJuxtParity
public import SymPlGH.Evaluation.Odd.Record.FreshUniform

@[expose] public section

attribute [local simp] Function.swap

/-!
# The densities of the partial cup systems

Lemma 15.23 (a state inserted at a member acts at the member reached at its gap; a cap test covering several
intervals is the identity on the missed positions times the interval operators; each connected interval of removed
positions carries a full cup diagram, with the identity on the remaining positions), Lemma 15.24.

The density statement of the prefix of depth `n` of a cap system on a word read as pieces (`PrefixCupDensityAtW`, the
statement `PrefixCupDensityAtP` with the word cast), every cap keyed at the component chosen by a gap function, holds
for the empty cap system, for the prefix of depth `0` (the identity, the unit state acting as the readers of the
pieces), and at every member of a family for the prefix of depth `n + 1` of a cap with label `g` of a coupon of `Q`
followed by a cap system, from the prefix of depth `n` of the rest read at `mv g i` (`mapDensity_capStep`, the insertion
law in operator coordinates `insertDensity_physWPOp`, the passage unitaries keeping the identity on the positions left
of the gap). The cap is keyed at the member `i` where the cap system is read and the caps of the rest at the members
they have at `mv g i` (`famCapGaps_cap`). Its block state is the cut of one uncut state at every member
(`VerFamily.FreshUniform`): the cut at the member `j` reached at the gap acts, the cut at `i` is read in the fibre
(`gapJuxtLine_of_onPieces`). When the block spinor of the cap vanishes at `i` or at `j` the prefix density vanishes;
otherwise both spinors are even, the caps of `Q` being letter caps, and the passage unitaries of the slot line are
those of parity `0`. Hence the densities of the partial cup systems of caps of `Q` at every member
(`prefixCupDensitiesP_family`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (Kc : V.CapKeyTableP) (Ec : V.CapParityTable)

omit V Kc Ec in
/-- **The term of an identity**: the identity at the label `1`, zero otherwise. -/
theorem termOf_id_word (w : List (Fin R.letters)) (g : R.Perms) :
    termOf R laws (Expr.id w : Expr R.signature w w) g = if (1 : R.Perms) = g then oid laws w else 0 := by
  have e := R.eq_leftExtend_atUnit laws (R.term_leftLinear laws (Expr.id w : Expr R.signature w w) g)
  have e' : termOf R laws (Expr.id w : Expr R.signature w w) g =
      leftExtend (R.regAlgebra laws) (R.termX laws (Expr.id w : Expr R.signature w w) g) := e
  rw [e', R.atUnit_term_id laws]
  split_ifs
  · exact (oid_eq_leftExtend laws w).symm
  · exact leftExtend_zero laws

omit Kc Ec in
/-- **A slot permutation `1` fixes the members.** -/
theorem mv_one (Fam : VerFamily V.toLetters) (i : Fam.ι) : Fam.mv 1 i = i := by
  refine Fam.comp_injective _ _ ?_
  have e := Fam.mv_comp 1 i
  rwa [inv_one, laws.slotAction_one, Matrix.one_mulVec] at e

end VerificationData

end SymPlGH.Evaluation.Odd.Record
