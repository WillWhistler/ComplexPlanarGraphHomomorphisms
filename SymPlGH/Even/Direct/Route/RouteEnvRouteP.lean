module

public import SymPlGH.Even.Direct.Route.RouteEnvRoute
public import SymPlGH.Even.Direct.TrackFinalExpr
public import SymPlGH.Even.Direct.CompactDecoWProgram
public import SymPlGH.Even.Direct.Cut.CutOriginsP
public import SymPlGH.Even.Direct.TypingMarksProgram
public import SymPlGH.Even.Direct.Cut.CutPositionsRouteP

/-!
# The programs of the parts of an entry of the route

Lemmas 14.34 and 14.37 (Lemma 14.24): the parts of the environment of an
entry of the route, computed from the input of a family of states by programs of the bound and the state.

On an input `x` of a family with the program `stP` of its final state, the bound `cB · (size + 1)^eB` and the respelled
state (`routeBRP`) are read by the programs of the parts:

* `routeExprFP`: the compiled expression of the decorated replay (`exprP`);
* `routePcFP`, `routePhiFP`: the compressed decorated program with the pieces and the table of its address map, at the
  bound, the respelled state and the cuts of its circles (`compactPcWP`, `compactPhiWP`);
* `routeOrigTFP`, `routeOrigIFP`: the pieces of the turn slots and of the inputs at their keys, from the data of the
  reads (`originsReadsProgram`, `inputOriginsReadsProgram`);

the positions with sharing and the typing starts are the programs of the family of states `positionsFamilyProgram` and
`routeTypingMarksFamilyProgram`; and `routeEnvFP` is the program of the environment of an entry (`routeEnvInP`) with these
parts read off the input of the family, the tuple aside. The run lemmas read every part at the bound and the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB tableB UB NodeTablePrograms)
open SymPlGH.Record.Direct.CutGraph
open SymPlGH.Algorithm.Bands SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Record.Direct.TrackW (TrackNodeTables trackNodeTablesBits NodeWindowPrograms)

/-! ## The bound and the state of the input -/

section Input

variable {Xi : Type} (enc : BitEncoding Xi) (stP : Program Xi MacroState enc macroStateBits) (cB eB : ℕ)

/-- **The bound and the respelled final state of the input of a family**: the unary bound `cB · (size + 1)^eB`. -/
def routeBRP : Program Xi (List Unit × MacroState) enc circleInB :=
  (budgetProgram enc cB eB).fanout (respellStateProgram.comp stP)

/-- Running the program `routeBRP enc stP cB eB` on `x` returns `(List.replicate (cB * (enc.size x +
1) ^ eB) (), respellState (stP.run x))`. -/
@[simp] theorem routeBRP_run (x : Xi) :
    (routeBRP enc stP cB eB).run x = (List.replicate (cB * (enc.size x + 1) ^ eB) (), respellState (stP.run x)) := by
  simp only [routeBRP, Program.fanout_run, Program.comp_run, budgetProgram_run, respellStateProgram_run]

end Input

/-! ## The parts at their producers -/

section Parts

open SymPlGH.Record.Direct.CutGraph (exprP routeDataProgram originsReadsProgram inputOriginsReadsProgram)
open SymPlGH.Record.Direct.KeyRuns (PcIn pcInB compactDecoWP compactPcWP compactPhiWP KeySLP keySLPBits)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b) (Xc : CompressedExpansion R.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (hletter : ∀ x, letterP.run x = (Xc.letterOf x).val)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {I : OrbitIds listOne tsrc rail}
  (O : OrbitIdPrograms I) (B0 : ℕ)
  (nsP : Program CutGraph.StIn (List StrandStart) CutGraph.stInB (listBitEncoding CompileProg.sSB))
  (rsP : Program MacroState (List (List (List (ℕ × ℕ)))) macroStateBits
    (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))))
  (cutsRP : Program (List Unit × MacroState) (List ((ℕ × ℕ) × StartRep)) circleInB
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) startRepBits)))
  (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB)
  (slsProgram : Program (MacroState × List (CEnd × StartRep)) SLT (prodBitEncoding macroStateBits cERLB) sLetB)
  (ttP : Program (List Unit × MacroState) TrackTables circleInB trackTablesBits)
  (tbP : Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits)
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
    (listBitEncoding JoinProg.PieceB))
  (listOneP ntOneP : Program ℕ Bool NB BB) (kdP : Program ℕ ℕ NB NB) (tlab : ℕ)
  (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw Kp : ℕ)
  (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding CompileProg.sSB))
  (nslP : Program (MacroState × List (CEnd × StartRep)) (List StrandStart) (prodBitEncoding macroStateBits cERLB)
    (listBitEncoding CompileProg.sSB))
  (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits)
  {Xi : Type} (enc : BitEncoding Xi) (stP : Program Xi MacroState enc macroStateBits) (cB eB : ℕ)

/-- **The input of the compressed program on the input of a family**: the bound, the respelled state and the cuts of
its circles. -/
def routePcInProgram : Program Xi PcIn enc pcInB :=
  (budgetProgram enc cB eB).fanout ((respellStateProgram.comp stP).fanout
    ((circleCutsProgram O).comp (routeBRP enc stP cB eB)))

/-- Running the compaction input program returns the fuel, the respelled state and its circle cuts. -/
theorem routePcInProgram_run (x : Xi) :
    (routePcInProgram O enc stP cB eB).run x =
      (List.replicate (cB * (enc.size x + 1) ^ eB) (), respellState (stP.run x),
        (circleCutsProgram O).run (List.replicate (cB * (enc.size x + 1) ^ eB) (), respellState (stP.run x))) := by
  simp only [routePcInProgram, Program.fanout_run, Program.comp_run, budgetProgram_run, respellStateProgram_run,
    routeBRP_run]

/-- **The compiled expression of the decorated replay on the input of a family** (Lemma 14.34). -/
def routeExprFP : Program Xi (CExpr R.signature) enc compressBits :=
  (exprP O b P Q Xc letterP hletter railP listOneP kdP tlab xt bw Kp stsP).comp (routeBRP enc stP cB eB)

/-- Running the expression program returns the expression of the respelled state. -/
theorem routeExprFP_run (x : Xi) :
    (routeExprFP P Q Xc letterP hletter O railP listOneP kdP tlab xt bw Kp stsP enc stP cB eB).run x =
      (exprP O b P Q Xc letterP hletter railP listOneP kdP tlab xt bw Kp stsP).run
        (List.replicate (cB * (enc.size x + 1) ^ eB) (), respellState (stP.run x)) := by
  simp only [routeExprFP, Program.comp_run, routeBRP_run]

/-- **The compressed decorated program with the pieces on the input of a family** (Lemma 14.34). -/
def routePcFP : Program Xi DecoProgram enc decoProgramBits :=
  (compactPcWP keyP).comp (routePcInProgram O enc stP cB eB)

/-- **The table of the address map on the input of a family.** -/
def routePhiFP : Program Xi (List (ℕ × ℕ)) enc tableB :=
  (compactPhiWP keyP).comp (routePcInProgram O enc stP cB eB)

/-- Running the program `routePcFP O keyP enc stP cB eB` on `x` returns `((compactDecoWP keyP).run
((routePcInProgram O enc stP cB eB).run x)).1`. -/
theorem routePcFP_run (x : Xi) :
    (routePcFP O keyP enc stP cB eB).run x = ((compactDecoWP keyP).run ((routePcInProgram O enc stP cB eB).run x)).1 := by
  simp only [routePcFP, compactPcWP, Program.comp_run, projectFirst_run]

/-- Running the program `routePhiFP O keyP enc stP cB eB` on `x` returns `((compactDecoWP keyP).run
((routePcInProgram O enc stP cB eB).run x)).2`. -/
theorem routePhiFP_run (x : Xi) :
    (routePhiFP O keyP enc stP cB eB).run x = ((compactDecoWP keyP).run ((routePcInProgram O enc stP cB eB).run x)).2 := by
  simp only [routePhiFP, compactPhiWP, Program.comp_run, projectSecond_run]

/-- **The pieces of the turn slots at their keys on the input of a family** (Lemma 14.37): the pieces
at the keys from the data of the reads of the bound and the state. -/
def routeOrigTFP : Program Xi (List (ℕ × List (KeyPiece R))) enc (kPSB R) :=
  (originsReadsProgram railP piecesP listOneP ntOneP kdP tlab xt bw Kp).comp
    ((routeDataProgram P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP tlab bw).comp
      ((budgetProgram enc cB eB).fanout stP))

/-- **The pieces of the inputs at their keys on the input of a family.** -/
def routeOrigIFP : Program Xi (List (ℕ × List (KeyPiece R))) enc (kPSB R) :=
  (inputOriginsReadsProgram railP piecesP listOneP ntOneP tlab bw (R := R)).comp
    ((routeDataProgram P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP tlab bw).comp
      ((budgetProgram enc cB eB).fanout stP))

/-- Running the turn origins program returns the turn origins of the route. -/
theorem routeOrigTFP_run (x : Xi) :
    (routeOrigTFP P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP ntOneP kdP
      tlab xt bw
      Kp enc stP cB eB).run x =
      (originsReadsProgram railP piecesP listOneP ntOneP kdP tlab xt bw Kp).run
        ((routeDataProgram P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP tlab bw).run
          (List.replicate (cB * (enc.size x + 1) ^ eB) (), stP.run x)) := by
  simp only [routeOrigTFP, Program.comp_run, Program.fanout_run, budgetProgram_run]

/-- Running the input origins program returns the input origins of the route. -/
theorem routeOrigIFP_run (x : Xi) :
    (routeOrigIFP P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP ntOneP tlab bw
      enc
      stP cB eB).run x =
      (inputOriginsReadsProgram railP piecesP listOneP ntOneP tlab bw (R := R)).run
        ((routeDataProgram P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP tlab bw).run
          (List.replicate (cB * (enc.size x + 1) ^ eB) (), stP.run x)) := by
  simp only [routeOrigIFP, Program.comp_run, Program.fanout_run, budgetProgram_run]

end Parts

/-! ## The environment of an entry on the input of a family -/

section Env

open SymPlGH.Record.Direct.CutGraph (positionsFamilyProgram routeTypingMarksFamilyProgram)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits TDBase envLInBits)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trFbP : Program (Word × ℕ × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks K : ℕ)
  {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (tl : Letter → H → Letter) (tlP : Program (Letter × H) Letter (prodBitEncoding PB (liftBits H)) PB)
  (htl : ∀ x l, tlP.run (x, l) = tl x l) (act : H → RT.Perms → RT.Perms)
  (slot0 : (a : Fin R₀.letters) → Fin (R₀.readerCount a))
  (loProgram : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrail : ∀ a, railP.run (dualLetter a) = railP.run a)
  (leafFlagP : Program ℕ Bool NB BB)
  {NT : NodeTables R₀.signature} {b : ℕ} (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {I : OrbitIds listOne tsrc rail}
  (O : OrbitIdPrograms I) (B0 : ℕ)
  (nsP : Program CutGraph.StIn (List StrandStart) CutGraph.stInB (listBitEncoding CompileProg.sSB))
  (rsP : Program MacroState (List (List (List (ℕ × ℕ)))) macroStateBits
    (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))))
  (cutsRP : Program (List Unit × MacroState) (List ((ℕ × ℕ) × StartRep)) circleInB
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) startRepBits)))
  (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB)
  (slsProgram : Program (MacroState × List (CEnd × StartRep)) SLT (prodBitEncoding macroStateBits cERLB) sLetB)
  (ttP : Program (List Unit × MacroState) TrackTables circleInB trackTablesBits)
  (tbP : Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
    (listBitEncoding JoinProg.PieceB))
  (listOneP ntOneP : Program ℕ Bool NB BB) (kdP : Program ℕ ℕ NB NB) (tlab : ℕ) (stripLP : Program ℕ Bool NB BB)
  (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R₀))) (bw Kp : ℕ)
  (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding CompileProg.sSB))
  (nslP : Program (MacroState × List (CEnd × StartRep)) (List StrandStart) (prodBitEncoding macroStateBits cERLB)
    (listBitEncoding CompileProg.sSB))
  (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits)
  {Xi : Type} (enc : BitEncoding Xi) (stP : Program Xi MacroState enc macroStateBits) (cB eB : ℕ)

/-- **The program of the environment of an entry of the route on the input of a family**
(Lemmas 14.34 and 14.37): `routeEnvInP` with its parts at their producers, read off the input of the
family, the tuple aside. -/
def routeEnvFP (c₀ : CExpr RT.signature) :
    Program (Xi × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × TDBase Tb Gl)
      (entryInBits enc d) (envLInBits Tb LB Gl (R₀ := R₀) (d := d)) :=
  routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl tlP htl
    act slot0 loProgram railP hrail leafFlagP enc
    ((routeExprFP P Q X letterP letter_run O railP listOneP kdP tlab xt bw Kp stsP enc stP cB eB).comp
      (projectFirst enc (listBitEncoding (finBitEncoding d))))
    ((routePcFP O keyP enc stP cB eB).comp (projectFirst enc (listBitEncoding (finBitEncoding d))))
    ((routePhiFP O keyP enc stP cB eB).comp (projectFirst enc (listBitEncoding (finBitEncoding d))))
    ((positionsFamilyProgram P Q X letterP letter_run O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP ntOneP
      kdP
      tlab xt bw Kp enc stP cB eB).comp (projectFirst enc (listBitEncoding (finBitEncoding d))))
    ((routeOrigTFP P Q X letterP letter_run O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP ntOneP kdP
      tlab
      xt bw Kp enc stP cB eB).comp (projectFirst enc (listBitEncoding (finBitEncoding d))))
    ((routeOrigIFP P Q X letterP letter_run O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP ntOneP tlab
      bw
      enc stP cB eB).comp (projectFirst enc (listBitEncoding (finBitEncoding d))))
    ((routeTypingMarksFamilyProgram P Q X letterP letter_run O legsRP nslP ttP tbP listOneP enc stP cB eB).comp
      (projectFirst enc (listBitEncoding (finBitEncoding d)))) tlab stripLP c₀

/-- **The environment of an entry on the input of a family returns the expression of its parts, the compact program and
the tuple** (`routeEnvInProgram_run` with the parts read off the input). -/
theorem routeEnvFP_run_fst (c₀ : CExpr RT.signature) (x : Xi) (y : List (Fin d)) :
    ((routeEnvFP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl tlP htl
      act slot0 loProgram railP hrail leafFlagP P Q O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP piecesP listOneP ntOneP kdP tlab
        stripLP
      xt bw Kp stsP nslP keyP enc stP cB eB c₀).run (x, y)).1 =
      ((routeExpr ((routeExprFP P Q X letterP letter_run O railP listOneP kdP tlab xt bw Kp stsP enc stP cB eB).run x)
          ((routePhiFP O keyP enc stP cB eB).run x),
        compactProg ((positionsFamilyProgram P Q X letterP letter_run O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP
          listOneP
          ntOneP kdP tlab xt bw Kp enc stP cB eB).run x) ((routePcFP O keyP enc stP cB eB).run x)), y) := by
  rw [routeEnvFP, routeEnvInProgram_run]
  simp only [Program.comp_run, projectFirst_run]

end Env

end SymPlGH.Record.Direct
