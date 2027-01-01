module

public import SymPlGH.Even.Direct.Route.RouteTokenFields
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkWeight

/-!
# The data of the nodes of a subterm at their root tokens, on the environment of the walk at the lifts

Lemma 14.36 (the supports and their witness functions are computed in polynomial time, bottom-up) and Lemma 14.37,
over the compressed positions of the word program.

On the environment of the walk at the lifts of an expression `c`, the programs of the data at the tokens
(`EvenProg.tagELP`, `EvenProg.startELP`, `EvenProg.envOffProgram`, `routeIslOccP`, `EvenProg.liftInPP`,
`EvenProg.liftOutPP`) read the data of the nodes of every subterm `U` of `c` at their root tokens (`SegTokens`), for
every block test computed by a program on the tokens of the subterms (`routeSegTokens`), and the tokens of `U` lie
among the tokens of the environment from its first token (`routeSeg_len`). These are the facts that the program of a
segment (`segDefsP`, `coreSegP`) takes at the segment of the tokens of `U`; for the nested fold of an island core the
block test is the leaf test `isLeafC leafL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt)

section RouteSeg

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val}
  {code : RT.Perms ↪ Fin d} {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀}
  {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)} {b : EvenProg.TDBase Tb Gl}
  {e : WEnvL Tb Gl R₀ H d}

/-- **The data of the nodes of a subterm at their root tokens, on the environment of the walk at the lifts**
(Lemma 14.37): at every subterm `U` of the expression, placed at `(a, w)`, the programs of the data at the
tokens read the data of the nodes of `U`, for every block test computed by a program on the tokens of the
subterms. -/
theorem routeSegTokens
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (carriesC : Fin R₀.signature.coupons → Bool) {U : CExpr R₀.signature} {a w : ℕ} (hU : SubAt c 0 0 U a w) :
    SegTokens (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d)
      (EvenProg.envOffProgram Tb LB Gl R₀ H d) (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC)
      (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
      (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) carriesC isIslandC e U a w where
  tagC _ _ _ _ h := routeTok_tagC he (subAt_trans hU h)
  tagT _ _ _ _ h := routeTok_tagT he (subAt_trans hU h)
  tagL _ _ _ h hl := routeTok_tagL he (subAt_trans hU h) hl
  isl _ _ _ _ h := routeTok_isl he islandTokProgram isIslandC hisl carriesC (subAt_trans hU h)
  start _ _ _ h := routeTok_start he (subAt_trans hU h)
  inPt _ _ _ h := routeTok_inPt he (subAt_trans hU h)
  outPt _ _ _ h := routeTok_outPt he (subAt_trans hU h)
  offC _ _ _ _ h := routeTok_offC he (subAt_trans hU h)
  offT _ _ _ _ h := routeTok_offT he (subAt_trans hU h)

/-- **The tokens of a subterm lie among the tokens of the environment** from its first token. -/
theorem routeSeg_len
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {U : CExpr R₀.signature} {a w : ℕ} (hU : SubAt c 0 0 U a w) :
    a + U.tokens.length ≤ ((EvenProg.elToks Tb LB Gl R₀ H d).run e).length := by
  rw [routeTok_len he]
  have h := hU.bounds.2.1
  omega

end RouteSeg

end SymPlGH.Record.Direct
