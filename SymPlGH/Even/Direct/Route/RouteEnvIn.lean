module

public import SymPlGH.Even.Direct.Route.RouteEnvParts
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.TD.TDOracleTransfer
public import SymPlGH.Even.Direct.TD.TDKappaP
public import SymPlGH.Even.Direct.Typed.TypedDecoXsP
public import SymPlGH.Even.Direct.Typed.TypedDecoProgramP
public import SymPlGH.Even.Direct.TD.TDOracleMixLeafP
public import SymPlGH.Even.Direct.Route.RouteTDBase
public import SymPlGH.Even.Direct.CompactProgP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvBase

/-!
# The environment of an entry of the route as a program

Lemmas 14.34 and 14.37, at the typed datum of the route (Section 14). The program of an entry at the
typed datum reads off its input the expression, the decorated program
and the base of the walk at the lifts. Here they are computed from programs of the parts of the route, read off the
input: a compressed expression `exprP`, a compressed decorated program `PcP` with the table of its address map `phiP`,
the positions with sharing `sharedP`, the pieces of the turn slots and of the inputs at their keys `origTP`, `origIP`,
and the start marks `marksProgram`.

* the expression is the expression of the input with the addresses of its word nodes moved through the address map
  (`routeExprProgram`), the decorated program is the compressed program followed by the standalone nodes of the positions with
  sharing (`routeProgP`, `compactProg`), and the pieces are moved through the address map (`moveOriginsProgram`);
* the merged tables of the turn slots and of the inputs put the rails back into the compact values placed after the
  compressed program, with their members addresses of the extended group words (`routeMergedTP`, `routeMergedIP`);
* the base of the walk is the base program at the typed program (`routeBaseInProgram`, `routeEnvInP`): the values of the
  decorations at the twists of the typing table (`routeDecoValsProgram`), the typed nodes with their selected letters at the
  context of the start marks (`routeXsProgram`), and the typed tables of the turn slots at the left lifts of the word
  nodes, their read cup and read cap values split at their letter midpoints (`routeNormTP`), and of the inputs at
  the lifts of their inputs (`routeOTabProgram`, `routeITabProgram`);
* the base is the base of the environment of every expression and tuple at the reading of the start marks at the typed
  datum (`routeEnvIn_base`), and its tables are the typed merged tables (`routeEnvIn_tables`, `routeOTabProgram_run`,
  `routeITabProgram_run`), the table of the inputs holding the input values typed at the lifts of their inputs
  (`otAt_tdOTabMix_inputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB tableB ifProgram ifProgram_run lensOf eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run lengthProgram lengthProgram_run wordLens
  wordLensProgram wordLensProgram_run)
open SymPlGH.Record.Direct.CutGraph (keyPieceCode keyPieceBits kPCB kPSB pieceCodeProgram pieceCodeProgram_run fstK fstK_run sndK
  sndK_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits tokensP tokensP_run
  letterSlots Slot EnvBase tdEnv envBaseProgram envBase_tdEnv OTab otAt EIn einBits TDBase tdBaseBits envLInBits xsProgram xsProgram_run
  nodeSlots' gwBits decoSelBits)

/-! ## The pieces moved through the address map -/

section Moves

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The code of a moved piece**: the code of a literal piece kept, the node of a stretch moved. -/
theorem keyPieceCode_movePiece (ψ : ℕ → ℕ) (q : KeyPiece R₀) :
    keyPieceCode (movePiece ψ q) =
      if (keyPieceCode q).1.isSome then keyPieceCode q else (none, ψ (keyPieceCode q).2.1, (keyPieceCode q).2.2) := by
  rcases q with _ | _ <;> rfl

/-- **The code of a piece moved through the address map of a table**, on `(piece, table)`, as a program. -/
def movedCodeProgram : Program (KeyPiece R₀ × List (ℕ × ℕ)) (Option (SelWord R₀) × ℕ × Bool × ℕ × ℕ × Option ℕ)
    (prodBitEncoding (keyPieceBits R₀) tableB) (kPCB R₀) :=
  ifProgram ((optionIsSome _).comp (fstK (pieceCodeProgram (projectFirst (keyPieceBits R₀) tableB))))
    (pieceCodeProgram (projectFirst (keyPieceBits R₀) tableB))
    ((constant _ _ none).fanout ((phiAddrProgram.comp
      ((fstK (sndK (pieceCodeProgram (projectFirst (keyPieceBits R₀) tableB)))).fanout (projectSecond _ _))).fanout
        (sndK (sndK (pieceCodeProgram (projectFirst (keyPieceBits R₀) tableB))))))

/-- Running the program `movedCodeProgram (R₀ := R₀)` on `(q, tab)` returns `keyPieceCode (movePiece
(KeyRuns.phiOf tab) q)`. -/
theorem movedCodeProgram_run (q : KeyPiece R₀) (tab : List (ℕ × ℕ)) :
    (movedCodeProgram (R₀ := R₀)).run (q, tab) = keyPieceCode (movePiece (KeyRuns.phiOf tab) q) := by
  rw [keyPieceCode_movePiece]
  simp only [movedCodeProgram, ifProgram_run, Program.comp_run, optionIsSome_run, fstK_run, sndK_run, pieceCodeProgram_run,
    Program.fanout_run, constant_run, projectFirst_run, projectSecond_run, phiAddrProgram_run]

/-- **A piece moved through the address map of a table**, on `(piece, table)`, as a program over its code. -/
def movePieceProgram : Program (KeyPiece R₀ × List (ℕ × ℕ)) (KeyPiece R₀) (prodBitEncoding (keyPieceBits R₀) tableB)
    (keyPieceBits R₀) :=
  Program.ofEncodedWord (keyPieceBits R₀) ((encodeAsBits (kPCB R₀)).comp movedCodeProgram)
    (fun z => movePiece (KeyRuns.phiOf z.2) z.1) fun z => by
      obtain ⟨q, tab⟩ := z
      rw [Program.comp_run, encodeAsBits_run, movedCodeProgram_run]
      rfl

/-- Running the program `movePieceProgram` on `(q, tab)` returns `movePiece (KeyRuns.phiOf tab) q`. -/
@[simp] theorem movePieceProgram_run (q : KeyPiece R₀) (tab : List (ℕ × ℕ)) :
    (movePieceProgram (R₀ := R₀)).run (q, tab) = movePiece (KeyRuns.phiOf tab) q := rfl

/-- **The pieces at the keys moved through the address map of a table.** -/
def moveOrigins (tab : List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece R₀))) : List (ℕ × List (KeyPiece R₀)) :=
  origs.map fun t => (t.1, t.2.map (movePiece (KeyRuns.phiOf tab)))

variable {J : Type} {eJ : BitEncoding J}

/-- **The pieces at the keys moved through the address map of a table**, both read off the input, as a program. -/
def moveOriginsProgram (origs : Program J (List (ℕ × List (KeyPiece R₀))) eJ (kPSB R₀))
    (tab : Program J (List (ℕ × ℕ)) eJ tableB) : Program J (List (ℕ × List (KeyPiece R₀))) eJ (kPSB R₀) :=
  mapWithProgram origs (((projectFirst NB _).comp (entProgram _)).fanout
    (mapWithProgram ((projectSecond NB _).comp (entProgram _)) ((movePieceProgram (R₀ := R₀)).comp ((entProgram _).fanout (inProgram (inProgram tab))))))

/-- Running the program `moveOriginsProgram origs tab` on `j` returns `moveOrigins (tab.run j) (origs.run
j)`. -/
@[simp] theorem moveOriginsProgram_run (origs : Program J (List (ℕ × List (KeyPiece R₀))) eJ (kPSB R₀))
    (tab : Program J (List (ℕ × ℕ)) eJ tableB) (j : J) :
    (moveOriginsProgram origs tab).run j = moveOrigins (tab.run j) (origs.run j) := by
  simp only [moveOriginsProgram, mapWithProgram_run, Program.fanout_run, Program.comp_run, entProgram_run, inProgram_run, projectFirst_run,
    projectSecond_run, movePieceProgram_run, moveOrigins]

end Moves

/-! ## The program of the environment -/

/-- The encoding of the input of an entry: an input and a tuple. -/
abbrev entryInBits {I : Type} (eI : BitEncoding I) (d : ℕ) : BitEncoding (I × List (Fin d)) :=
  prodBitEncoding eI (listBitEncoding (finBitEncoding d))

section Env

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
  (leafFlagP : Program ℕ Bool NB BB) {I : Type} (eI : BitEncoding I)

variable
  (exprP : Program (I × List (Fin d)) (CExpr R₀.signature) (entryInBits eI d) compressBits)
  (PcP : Program (I × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (I × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (I × List (Fin d)) (SharedPositions R₀) (entryInBits eI d) (sharedPositionsBits R₀))
  (origTP origIP : Program (I × List (Fin d)) (List (ℕ × List (KeyPiece R₀))) (entryInBits eI d) (kPSB R₀))
  (marksProgram : Program (I × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (stripLP : Program ℕ Bool NB BB)

/-- **The expression of an entry of the route** (Lemma 14.34): the expression of the input with the addresses of all its
word nodes (tables, identities, cups and caps) moved through the address map of the compressed program. -/
def routeExpr (c : CExpr R₀.signature) (tab : List (ℕ × ℕ)) : CExpr R₀.signature :=
  c.mapAddr fun q => (KeyRuns.phiOf tab q.1, q.2)

/-- **The expression of an entry as a program**. -/
def routeExprProgram : Program (I × List (Fin d)) (CExpr R₀.signature) (entryInBits eI d) compressBits :=
  (renameExprProgram (R := R₀)).comp (exprP.fanout phiP)

/-- Running the program `routeExprProgram eI exprP phiP` on `z` returns `routeExpr (exprP.run z) (phiP.run
z)`. -/
@[simp] theorem routeExprProgram_run (z : I × List (Fin d)) :
    (routeExprProgram eI exprP phiP).run z = routeExpr (exprP.run z) (phiP.run z) := by
  simp only [routeExprProgram, Program.comp_run, Program.fanout_run, renameExprProgram_run, routeExpr]

/-- **The decorated program of an entry as a program** (Lemma 14.34): the compressed decorated program followed by the
standalone nodes of the positions with sharing (`compactProg`). -/
def routeProgP : Program (I × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits := compactProgP PcP sharedP

/-- Running the program `routeProgP eI PcP sharedP` on `z` returns `compactProg (sharedP.run z)
(PcP.run z)`. -/
@[simp] theorem routeProgProgram_run (z : I × List (Fin d)) :
    (routeProgP eI PcP sharedP).run z = compactProg (sharedP.run z) (PcP.run z) :=
  compactProgProgram_run PcP sharedP z

/-- The word program of the decorated program of an entry, as a program. -/
def routeWordProgProgram : Program (I × List (Fin d)) WordProgram (entryInBits eI d) (listBitEncoding wordNodeBits) :=
  eraseProgram.comp (routeProgP eI PcP sharedP)

/-- Running the program `routeWordProgProgram eI PcP sharedP` on `z` returns `eraseDecorated (compactProg
(sharedP.run z) (PcP.run z))`. -/
@[simp] theorem routeWordProgProgram_run (z : I × List (Fin d)) :
    (routeWordProgProgram eI PcP sharedP).run z = eraseDecorated (compactProg (sharedP.run z) (PcP.run z)) := by
  simp only [routeWordProgProgram, Program.comp_run, eraseProgram_run, routeProgProgram_run]

/-- The tokens of the expression of an entry, as a program. -/
def routeToksProgram : Program (I × List (Fin d)) (List CToken) (entryInBits eI d) (listBitEncoding ctokenBits) :=
  (tokensP (R := R₀)).comp (routeExprProgram eI exprP phiP)

/-- Running the program `routeToksProgram eI exprP phiP` on `z` returns `(routeExpr (exprP.run z)
(phiP.run z)).tokens`. -/
@[simp] theorem routeToksProgram_run (z : I × List (Fin d)) :
    (routeToksProgram eI exprP phiP).run z = (routeExpr (exprP.run z) (phiP.run z)).tokens := by
  simp only [routeToksProgram, Program.comp_run, tokensP_run, routeExprProgram_run]

/-- The shared group words of the positions with sharing of an entry, as a program. -/
def sharedWordsProgram : Program (I × List (Fin d)) (List GroupWordNode) (entryInBits eI d) (listBitEncoding gwBits) :=
  fstK (sndK sharedP)

/-- Running the program `sharedWordsProgram eI sharedP` on `z` returns `(sharedP.run z).words`. -/
@[simp] theorem sharedWordsProgram_run (z : I × List (Fin d)) :
    (sharedWordsProgram eI sharedP).run z = (sharedP.run z).words := rfl

/-- **The merged table of the turn slots of an entry, the merged values and the extended group words**: the compact
values of the turn slots placed after the compressed program with the rails of the pieces moved through the address
map put back (Lemma 14.37), as a program. -/
def routeMergedTP : Program (I × List (Fin d)) (List (ℕ × DecoSel R₀ ℕ) × List GroupWordNode) (entryInBits eI d)
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) (listBitEncoding gwBits)) :=
  (mergedTurnsProgram R₀ railP hrail).comp (((routeProgP eI PcP sharedP).fanout (sharedWordsProgram eI sharedP)).fanout
    ((shiftValsProgram (fstK (sndK (sndK sharedP))) (lengthProgram PcP)).fanout (moveOriginsProgram origTP phiP)))

/-- **The merged table of the inputs of an entry, the merged values and the extended group words**, as a program. -/
def routeMergedIP : Program (I × List (Fin d)) (List (ℕ × DecoSel R₀ ℕ) × List GroupWordNode) (entryInBits eI d)
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) (listBitEncoding gwBits)) :=
  (mergedTurnsProgram R₀ railP hrail).comp (((routeProgP eI PcP sharedP).fanout (sharedWordsProgram eI sharedP)).fanout
    ((shiftValsProgram (fstK (sndK (sndK (sndK sharedP)))) (lengthProgram PcP)).fanout (moveOriginsProgram origIP phiP)))

/-- **The merged values of a table of an entry**: the compact values placed after the compressed program, with the
rails of the pieces moved through the address map put back, their members addresses of the extended group words. -/
def routeMerged (S : SharedPositions R₀) (Pc : DecoProgram) (tab : List (ℕ × ℕ)) (rail : Letter → Bool)
    (cv : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀))) :
    List (ℕ × DecoSel R₀ ℕ) × List GroupWordNode :=
  mergeTurnsW (compactProg S Pc) S.words rail (cv.map fun t => (t.1, t.2.shiftRefs Pc.length))
    (moveOrigins tab origs) (mergeKeys (cv.map fun t => (t.1, t.2.shiftRefs Pc.length)) (moveOrigins tab origs))
    S.words

/-- Running the merged turns program returns the merged turn values. -/
theorem routeMergedTP_run (z : I × List (Fin d))
    (hq : ∀ x ∈ moveOrigins (phiP.run z) (origTP.run z), ∀ q ∈ x.2,
      PiecePure (compactProg (sharedP.run z) (PcP.run z)) railP.run q) :
    (routeMergedTP railP hrail eI PcP phiP sharedP origTP).run z =
      routeMerged (sharedP.run z) (PcP.run z) (phiP.run z) railP.run (sharedP.run z).turns (origTP.run z) := by
  simp only [routeMergedTP, Program.comp_run, Program.fanout_run, routeProgProgram_run, sharedWordsProgram_run, shiftValsProgram_run,
    fstK_run, sndK_run, lengthProgram_run, moveOriginsProgram_run]
  exact mergedTurnsP_run railP hrail _ _ _ _ hq

/-- Running the merged inputs program returns the merged input values. -/
theorem routeMergedIP_run (z : I × List (Fin d))
    (hq : ∀ x ∈ moveOrigins (phiP.run z) (origIP.run z), ∀ q ∈ x.2,
      PiecePure (compactProg (sharedP.run z) (PcP.run z)) railP.run q) :
    (routeMergedIP railP hrail eI PcP phiP sharedP origIP).run z =
      routeMerged (sharedP.run z) (PcP.run z) (phiP.run z) railP.run (sharedP.run z).inputs (origIP.run z) := by
  simp only [routeMergedIP, Program.comp_run, Program.fanout_run, routeProgProgram_run, sharedWordsProgram_run, shiftValsProgram_run,
    fstK_run, sndK_run, lengthProgram_run, moveOriginsProgram_run]
  exact mergedTurnsP_run railP hrail _ _ _ _ hq

/-- **The merged turn values are the compact values of the positions with sharing placed after the compressed
program**, with the rails of the moved pieces put back (`compactTurns`). -/
theorem routeMerged_turns (S : SharedPositions R₀) (Pc : DecoProgram) (tab : List (ℕ × ℕ)) (rail : Letter → Bool)
    (origs : List (ℕ × List (KeyPiece R₀))) :
    routeMerged S Pc tab rail S.turns origs = mergeTurnsW (compactProg S Pc) S.words rail (compactTurns S Pc.length)
      (moveOrigins tab origs) (mergeKeys (compactTurns S Pc.length) (moveOrigins tab origs)) S.words := rfl

/-- The leaves of the variables of the expression of an entry at the lifts of its tuple, as a program. -/
def routeLeafPairsProgram :
    Program (I × List (Fin d)) (List (RT.Perms × H)) (entryInBits eI d) (listBitEncoding (tdPairBits RT H)) :=
  (leafListProgram T code X letterP letter_run).comp
    (((routeToksProgram eI exprP phiP).fanout (routeWordProgProgram eI PcP sharedP)).fanout (projectSecond _ _))

/-- **The values of the extended group words of a merged table**, the left parts of their values at pairs at the
leaves of the tuple, as a program. -/
def routeValsProgram (merged : Program (I × List (Fin d)) (List (ℕ × DecoSel R₀ ℕ) × List GroupWordNode) (entryInBits eI d)
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) (listBitEncoding gwBits))) :
    Program (I × List (Fin d)) (List RT.Perms) (entryInBits eI d) (listBitEncoding (permsBits (R := RT))) :=
  (mapFramedList (projectFirst _ _)).comp ((pairValsProgram act).comp
    ((routeLeafPairsProgram code T X letterP letter_run eI exprP PcP phiP sharedP).fanout (sndK merged)))

/-- **The values of group words at the leaves of a tuple**: the left parts of their values at pairs. -/
def routeWordVals (ws : WordProgram) (c : CExpr R₀.signature) (y : List (Fin d)) (words : List GroupWordNode) :
    List RT.Perms :=
  (pairValuesFrom act (fun j => (leafList T code (CExpr.occLifts (EvenProg.outPC T X ws) 1 c) y).getD j (1, 1)) []
    words).map Prod.fst

/-- Running the values program returns the word values of the route. -/
theorem routeValsProgram_run
    (merged : Program (I × List (Fin d)) (List (ℕ × DecoSel R₀ ℕ) × List GroupWordNode) (entryInBits eI d)
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) (listBitEncoding gwBits)))
    (z : I × List (Fin d)) :
    (routeValsProgram code T X letterP letter_run act eI exprP PcP phiP sharedP merged).run z =
      routeWordVals code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
        (routeExpr (exprP.run z) (phiP.run z)) z.2 (merged.run z).2 := by
  simp only [routeValsProgram, routeLeafPairsProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, pairValsProgram_run,
    sndK_run, projectSecond_run, routeToksProgram_run, routeWordProgProgram_run, leafListProgram_run, routeWordVals]
  rfl

/-- **The merged table of the turn slots of an entry split at its read cups and read caps**: the value of every read
cup and read cap key split at its letter midpoint (Lemma 14.34), the kinds of the word nodes read off the expression and
the lengths of the nodes off the word program, as a program. -/
def routeNormTP : Program (I × List (Fin d)) (List (ℕ × DecoSel R₀ ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) :=
  (normTurnsProgram (R := R₀)).comp ((fstK (routeMergedTP railP hrail eI PcP phiP sharedP origTP)).fanout
    (((wordKindsProgram trLabel stripLP).comp (routeToksProgram eI exprP phiP)).fanout
      (wordLensProgram.comp (routeWordProgProgram eI PcP sharedP))))

/-- The lengths of the words of the erased program are the lengths of the nodes. -/
theorem getD_wordLens_eraseDecorated (P : DecoProgram) :
    (fun i => (wordLens (eraseDecorated P)).getD i 0) = P.len := by
  funext i
  rw [wordLens_getD_eraseDecorated P i true, length_decoWordAt]

/-- Running the normalized turns program returns the normalized turns. -/
theorem routeNormTP_run (z : I × List (Fin d))
    (hq : ∀ x ∈ moveOrigins (phiP.run z) (origTP.run z), ∀ q ∈ x.2,
      PiecePure (compactProg (sharedP.run z) (PcP.run z)) railP.run q) :
    (routeNormTP railP hrail eI exprP PcP phiP sharedP origTP trLabel stripLP).run z =
      normTurns (compactProg (sharedP.run z) (PcP.run z)).len
        (wordKinds stripLP.run trLabel (routeExpr (exprP.run z) (phiP.run z)))
        (routeMerged (sharedP.run z) (PcP.run z) (phiP.run z) railP.run (sharedP.run z).turns (origTP.run z)).1 := by
  simp only [routeNormTP, Program.comp_run, Program.fanout_run, fstK_run, routeMergedTP_run (hq := hq),
    routeToksProgram_run,
    wordKindsProgram_run trLabel (stripL := stripLP.run) (fun _ => rfl), routeWordProgProgram_run, wordLensProgram_run,
    normTurnsProgram_run, getD_wordLens_eraseDecorated]

/-- **The typed table of the turn slots of an entry**, the merged values split at the read cups and read caps and
typed from the left lifts of their word nodes (at the leaf labels at the lifts of their letters), as a program. -/
def routeOTabProgram : Program (I × List (Fin d)) (OTab RT) (entryInBits eI d) (EvenProg.otabBits RT) :=
  (tdOTabMixP T hreaders).comp
    (((routeNormTP railP hrail eI exprP PcP phiP sharedP origTP trLabel stripLP).fanout
      (routeValsProgram code T X letterP letter_run act eI exprP PcP phiP sharedP
        (routeMergedTP railP hrail eI PcP phiP sharedP origTP))).fanout
    ((((wordLeftLiftsProgram T X letterP letter_run).comp
        ((routeToksProgram eI exprP phiP).fanout (routeWordProgProgram eI PcP sharedP))).fanout
      ((wordLeafFlagsProgram leafFlagP).comp (routeToksProgram eI exprP phiP))).fanout
      (((wordPermTableProgram T X letterP letter_run).comp (routeWordProgProgram eI PcP sharedP)).fanout
        (wordLensProgram.comp (routeWordProgProgram eI PcP sharedP)))))

/-- **The typed table of the inputs of an entry**, the merged input values typed from the lifts of the inputs of their
word nodes, as a program. -/
def routeITabProgram : Program (I × List (Fin d)) (OTab RT) (entryInBits eI d) (EvenProg.otabBits RT) :=
  (tdOTabMixP T hreaders).comp
    (((fstK (routeMergedIP railP hrail eI PcP phiP sharedP origIP)).fanout
      (routeValsProgram code T X letterP letter_run act eI exprP PcP phiP sharedP
        (routeMergedIP railP hrail eI PcP phiP sharedP origIP))).fanout
    ((((wordInLiftsProgram T X letterP letter_run).comp
        ((routeToksProgram eI exprP phiP).fanout (routeWordProgProgram eI PcP sharedP))).fanout
      (constant _ (listBitEncoding BB) [])).fanout
      (((wordPermTableProgram T X letterP letter_run).comp (routeWordProgProgram eI PcP sharedP)).fanout
        (wordLensProgram.comp (routeWordProgProgram eI PcP sharedP)))))

/-- Running the oracle table program returns the oracle table of the route. -/
theorem routeOTabProgram_run (isLeaf : ℕ → Bool) (hleaf : ∀ l, leafFlagP.run l = isLeaf l) (z : I × List (Fin d))
    (hq : ∀ x ∈ moveOrigins (phiP.run z) (origTP.run z), ∀ q ∈ x.2,
      PiecePure (compactProg (sharedP.run z) (PcP.run z)) railP.run q) :
    (routeOTabProgram code T hreaders X letterP letter_run act railP hrail leafFlagP eI exprP PcP phiP sharedP
        origTP trLabel stripLP).run z =
      tdOTabMix T X.letterOf hreaders (compactProg (sharedP.run z) (PcP.run z))
        ((normTurns (compactProg (sharedP.run z) (PcP.run z)).len
          (wordKinds stripLP.run trLabel (routeExpr (exprP.run z) (phiP.run z)))
          (routeMerged (sharedP.run z) (PcP.run z) (phiP.run z) railP.run (sharedP.run z).turns
            (origTP.run z)).1).map fun p => (p.1, p.2.map fun k =>
              (routeWordVals code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
                (routeExpr (exprP.run z) (phiP.run z)) z.2 (routeMerged (sharedP.run z) (PcP.run z) (phiP.run z)
                  railP.run (sharedP.run z).turns (origTP.run z)).2).getD k 1))
        (wordLeftOffsets T X (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
          (routeExpr (exprP.run z) (phiP.run z)))
        (wordLeafFlags isLeaf (routeExpr (exprP.run z) (phiP.run z))) := by
  simp only [routeOTabProgram, Program.comp_run, Program.fanout_run, routeValsProgram_run, routeToksProgram_run,
    routeWordProgProgram_run, wordLeftLiftsProgram_run, wordLeafFlagsProgram_run leafFlagP isLeaf hleaf,
    wordPermTableProgram_run, wordLensProgram_run, routeNormTP_run (hq := hq), routeMergedTP_run (hq := hq)]
  exact tdOTabMixProgram_run T X hreaders _ _ _ _ _

/-- Running the input table program returns the input table of the route. -/
theorem routeITabProgram_run (z : I × List (Fin d))
    (hq : ∀ x ∈ moveOrigins (phiP.run z) (origIP.run z), ∀ q ∈ x.2,
      PiecePure (compactProg (sharedP.run z) (PcP.run z)) railP.run q) :
    (routeITabProgram code T hreaders X letterP letter_run act railP hrail eI exprP PcP phiP sharedP origIP).run z =
      tdOTabMix T X.letterOf hreaders (compactProg (sharedP.run z) (PcP.run z))
        ((routeMerged (sharedP.run z) (PcP.run z) (phiP.run z) railP.run (sharedP.run z).inputs
          (origIP.run z)).1.map fun p => (p.1, p.2.map fun k =>
            (routeWordVals code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
              (routeExpr (exprP.run z) (phiP.run z)) z.2 (routeMerged (sharedP.run z) (PcP.run z) (phiP.run z)
                railP.run (sharedP.run z).inputs (origIP.run z)).2).getD k 1))
        (wordInOffsets T X (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
          (routeExpr (exprP.run z) (phiP.run z))) [] := by
  simp only [routeITabProgram, Program.comp_run, Program.fanout_run, fstK_run, routeValsProgram_run, routeToksProgram_run,
    routeWordProgProgram_run, wordInLiftsProgram_run, constant_run, wordPermTableProgram_run, wordLensProgram_run,
    routeMergedIP_run (hq := hq)]
  exact tdOTabMixProgram_run T X hreaders _ _ _ _ _

/-- **The values of the decorations of the typed program of an entry** at the twists of the typing table of its
tuple, as a program. -/
def routeDecoValsProgram :
    Program (I × List (Fin d)) (List RT.Perms) (entryInBits eI d) (listBitEncoding (permsBits (R := RT))) :=
  (tdDecoValsP act T X letterP letter_run code).comp
    (((((routeToksProgram eI exprP phiP).fanout (routeWordProgProgram eI PcP sharedP)).fanout (projectSecond _ _)).fanout
      (sharedWordsProgram eI sharedP)).fanout ((routeProgP eI PcP sharedP).fanout marksProgram))

/-- **The twists of the typing table of an entry**: the first marked lifts of the typing table at the twists of the
shared group words at the leaves of the tuple and at the start readers of the marks. -/
def routeEnvKappa (ws : WordProgram) (c : CExpr R₀.signature) (y : List (Fin d)) (S : SharedPositions R₀)
    (P : DecoProgram) (marks : List ((ℕ × ℕ) × ℕ)) (i : ℕ) : H :=
  (kappaList (typesTab T X (envStart X (tdTEnv act T X code ws c y S.words P marks))
    (envTw (tdTEnv act T X code ws c y S.words P marks)) P)).getD i 1

/-- Running the decorated values program returns the typed decorated values. -/
theorem routeDecoValsProgram_run (z : I × List (Fin d)) :
    (routeDecoValsProgram code T X letterP letter_run act eI exprP PcP phiP sharedP marksProgram).run z =
      typedDecoVals (fun h => (routeWordVals code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
          (routeExpr (exprP.run z) (phiP.run z)) z.2 (sharedP.run z).words).getD h 1)
        (compactProg (sharedP.run z) (PcP.run z)) act
        (routeEnvKappa code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
          (routeExpr (exprP.run z) (phiP.run z)) z.2 (sharedP.run z) (compactProg (sharedP.run z) (PcP.run z))
          (marksProgram.run z)) := by
  simp only [routeDecoValsProgram, Program.comp_run, Program.fanout_run, routeToksProgram_run, routeWordProgProgram_run,
    projectSecond_run, sharedWordsProgram_run, routeProgProgram_run]
  exact tdDecoValsProgram_run act T X letterP letter_run code _ _ _ _ _ _

/-- **The typed nodes of an entry with their selected letters**, at the context of the start reading of its tuple, as
a program. -/
def routeXsProgram : Program (I × List (Fin d)) (List (DecoNode × Option (Slot RT × Slot RT))) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding decoNodeBits EvenProg.lsBits)) :=
  (typedXsProgram T hreaders X letterP letter_run tl tlP htl).comp ((xsProgram slot0 loProgram).comp
    ((routeProgP eI PcP sharedP).fanout (routeSlotCtxP (projectSecond _ _) marksProgram)))

/-- Running the typed selections program returns the typed selections of the route. -/
theorem routeXsProgram_run (hlo : ∀ a, loProgram.run a = X.letterOf a) (z : I × List (Fin d)) :
    (routeXsProgram T hreaders X letterP letter_run tl tlP htl slot0 loProgram eI PcP sharedP marksProgram).run z =
      (typedXsProgram T hreaders X letterP letter_run tl tlP htl).run
        ((compactProg (sharedP.run z) (PcP.run z)).map fun n =>
          (n, nodeSlots' X.letterOf slot0 (z.2, ((marksProgram.run z).map Prod.fst, (marksProgram.run z).map Prod.snd)) n)) := by
  simp only [routeXsProgram, Program.comp_run, Program.fanout_run, routeProgProgram_run, routeSlotCtxProgram_run, projectSecond_run,
    xsProgram_run X.letterOf slot0 loProgram hlo]

/-- **The data of the base of an entry**: an expression `c₀` (the base does not read it), the typed program, the
tuple, the values of the decorations, the typed nodes with their selected letters and the two typed tables, as a
program. -/
def routeBaseInProgram (c₀ : CExpr RT.signature) : Program (I × List (Fin d)) (EIn RT d) (entryInBits eI d) (einBits RT d) :=
  (((constant _ compressBits c₀).fanout ((typedDecoProgramProgram T X letterP letter_run tl tlP htl).comp
      (routeProgP eI PcP sharedP))).fanout (projectSecond _ _)).fanout
    ((routeDecoValsProgram code T X letterP letter_run act eI exprP PcP phiP sharedP marksProgram).fanout
      ((routeXsProgram T hreaders X letterP letter_run tl tlP htl slot0 loProgram eI PcP sharedP marksProgram).fanout
        ((routeOTabProgram code T hreaders X letterP letter_run act railP hrail leafFlagP eI exprP PcP phiP sharedP
            origTP trLabel stripLP).fanout
          (routeITabProgram code T hreaders X letterP letter_run act railP hrail eI exprP PcP phiP sharedP origIP))))

/-- **The program of the environment of an entry of the route** (Lemmas 14.34 and 14.37), the `envInP` of
`tdEntryP`: the expression with its addresses moved, the compact program, the tuple, and the base of the walk read
off the data of the base at the typed program. -/
def routeEnvInP (c₀ : CExpr RT.signature) :
    Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × TDBase Tb Gl) (entryInBits eI d)
      (envLInBits Tb LB Gl (R₀ := R₀) (d := d)) :=
  (((routeExprProgram eI exprP phiP).fanout (routeProgP eI PcP sharedP)).fanout (projectSecond _ _)).fanout
    ((envBaseProgram Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).comp
      (routeBaseInProgram code T hreaders X letterP letter_run tl tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP
        phiP sharedP origTP origIP marksProgram trLabel stripLP c₀))

/-- **The program of the environment returns the renamed expression, the compact program and the tuple**, with the
base program at the data of the base. -/
theorem routeEnvInProgram_run (c₀ : CExpr RT.signature) (z : I × List (Fin d)) :
    (routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl tlP
        htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP
        c₀).run z =
      (((routeExpr (exprP.run z) (phiP.run z), compactProg (sharedP.run z) (PcP.run z)), z.2),
        (envBaseProgram Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run
          (((c₀, typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z))), z.2),
            ((routeDecoValsProgram code T X letterP letter_run act eI exprP PcP phiP sharedP marksProgram).run z,
              ((routeXsProgram T hreaders X letterP letter_run tl tlP htl slot0 loProgram eI PcP sharedP marksProgram).run z,
                ((routeOTabProgram code T hreaders X letterP letter_run act railP hrail leafFlagP eI exprP PcP phiP sharedP
                    origTP trLabel stripLP).run z,
                  (routeITabProgram code T hreaders X letterP letter_run act railP hrail eI exprP PcP phiP sharedP
                    origIP).run z))))) := by
  simp only [routeEnvInP, routeBaseInProgram, Program.fanout_run, Program.comp_run, constant_run, projectSecond_run,
    routeExprProgram_run, routeProgProgram_run, typedDecoProgramProgram_run]

/-- **The tables of the base of an entry are its two typed tables.** -/
theorem routeEnvIn_tables (c₀ : CExpr RT.signature) (z : I × List (Fin d)) :
    ((routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl tlP
        htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP
        c₀).run z).2.2.2 =
      ((routeOTabProgram code T hreaders X letterP letter_run act railP hrail leafFlagP eI exprP PcP phiP sharedP
          origTP trLabel stripLP).run z,
        (routeITabProgram code T hreaders X letterP letter_run act railP hrail eI exprP PcP phiP sharedP origIP).run z) := by
  rw [routeEnvInProgram_run]
  simp only [envBaseProgram, Program.comp_run, projectSecond_run, EvenProg.envProgram_run]

/-- **The base of an entry is the base of the environment of every expression and tuple** at the typed datum
(`EnvBase`), at the reading at the typed datum of the reading of the start marks at its tuple, whose decorations have
the values of the shared group words at the leaves of the tuple read at the twists of the typing table. -/
theorem routeEnvIn_base (c₀ : CExpr RT.signature) (z : I × List (Fin d)) (hlo : ∀ a, loProgram.run a = X.letterOf a)
    {loT : Letter → Fin RT.letters} {untyped : Fin RT.letters → Fin R₀.letters}
    (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (permMap : R₀.Perms → RT.Perms)
    (hloT : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (hunt : ∀ l a, untyped (T.lo l a) = a)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hKs : 1 ≤ Ks)
    (vals₀ : ℕ → R₀.Perms) (c : CExpr RT.signature) (y : List (Fin d)) :
    EnvBase Tb Gl code y c (typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z)))
      (tdReading (marksReading X.letterOf slot0 (marksProgram.run z) z.2 vals₀) loT untyped hcount
        (fun h => (routeWordVals code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
          (routeExpr (exprP.run z) (phiP.run z)) z.2 (sharedP.run z).words).getD h 1)
        (compactProg (sharedP.run z) (PcP.run z)) act
        (routeEnvKappa code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
          (routeExpr (exprP.run z) (phiP.run z)) z.2 (sharedP.run z) (compactProg (sharedP.run z) (PcP.run z))
          (marksProgram.run z)))
      (lensOf (typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z))))
      ((routeDecoValsProgram code T X letterP letter_run act eI exprP PcP phiP sharedP marksProgram).run z) Ks
      (tdEnv Tb Gl code (typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z))) c y
        ((routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl
          tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP
          c₀).run z).2) := by
  have hxs2 : ∀ x ∈ (compactProg (sharedP.run z) (PcP.run z)).map (fun n =>
      (n, nodeSlots' X.letterOf slot0 (z.2, ((marksProgram.run z).map Prod.fst, (marksProgram.run z).map Prod.snd)) n)),
      x.2 = letterSlots (marksReading X.letterOf slot0 (marksProgram.run z) z.2 vals₀) x.1 := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    exact (letterSlots_marksReading X.letterOf slot0 (marksProgram.run z) z.2 vals₀ n).symm
  have hP : ((compactProg (sharedP.run z) (PcP.run z)).map fun n =>
      (n, nodeSlots' X.letterOf slot0 (z.2, ((marksProgram.run z).map Prod.fst, (marksProgram.run z).map Prod.snd)) n)).map
        Prod.fst = compactProg (sharedP.run z) (PcP.run z) := by
    rw [List.map_map]
    exact List.map_id _
  rw [routeEnvInProgram_run, routeXsProgram_run T hreaders X letterP letter_run tl tlP htl slot0 loProgram eI PcP sharedP marksProgram hlo,
    typedXsProgram_run T hreaders X letterP letter_run tl tlP htl (marksReading X.letterOf slot0 (marksProgram.run z) z.2 vals₀)
      hcount permMap (compactProg (sharedP.run z) (PcP.run z)) act
      (routeEnvKappa code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
        (routeExpr (exprP.run z) (phiP.run z)) z.2 (sharedP.run z) (compactProg (sharedP.run z) (PcP.run z))
        (marksProgram.run z)) hloT hunt hdual hmate _ hxs2, hP, routeDecoValsProgram_run]
  refine envBase_tdEnv Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K c₀ _ z.2 _ _ _ _ _
    (fun k => (typedDecoVals_getD _ _ act _ k).symm) (by rw [List.map_map]; exact List.map_id _) ?_ hKs c y
  intro x hx
  obtain ⟨nd, -, rfl⟩ := List.mem_map.mp hx
  exact (letterSlots_tdReading _ _ _ _ _ _ _ act _ nd).symm

end Env

/-! ## The tables of the base -/

section Tables

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **A reference or an empty word typed at one lift is typed from that lift**: a term with at most one token read at
the list of one lift. -/
theorem typedSelL_single_eq (σ : DecoSel R₀ RT.Perms) (hσ : (∃ j g b, σ = .ref j g b) ∨ σ = .lit []) (μ : H) :
    typedSelL T lo hreaders P σ [μ] = typedSelZ T lo hreaders P σ μ := by
  rcases hσ with ⟨j, g, b, rfl⟩ | rfl
  · simp [typedSelL, typedSelZ, refLiftL, refLiftZ]
  · simp [typedSelL, typedSelZ, LiftedLetters.selWordL, LiftedLetters.selWord]

end Tables

end SymPlGH.Record.Direct
