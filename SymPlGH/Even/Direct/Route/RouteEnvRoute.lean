module

public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Even.Direct.Route.RoutePortAddrs
public import SymPlGH.Even.Direct.MapAddrWords

/-!
# The environment of an entry of the route at the typed reading of the walk

Lemmas 14.34 and 14.37, at the typed datum of the route (Lemma 14.24).

The base of the environment of an entry of the route (`routeEnvIn_base`) is the base of the walk at the typed reading
of the start marks at the tuple, its decorations at the values of the shared group words at the leaves of the tuple
and their twists from the typing table:

* `routeWordVals_getD`: the values of the group words at the leaves of a tuple, read off the program of pairs, are the
  values of the group words at the stored lists of the leaves (`pairValue`);
* `routeEnvKappa_eq`: the twists of the decorations read off the environment of the typing table are those of the
  typing table of the start marks (`routeKappaL`);
* `routeEnvIn_base_walk`: the base of the environment of an entry is the base at that typed reading;
* `portsMoved_compressDeco_compactProg`, `expandVars_routeExpr_decoFinalW`: the expression of an entry, the compiled
  expression of the decorated replay with its ports moved by the address map, expands over the compressed program as the
  compiled expression over the decorated replay, when the address map moves every port address of the decorated replay
  to an address of the compressed program carrying its decorated word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB tableB lensOf)
open SymPlGH.Record.Direct.CutGraph (kPSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits EnvBase tdEnv)

/-! ## The values and the twists of the decorations -/

section Values

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms) {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

omit [Fintype H] in
/-- **The values of the group words at the leaves of a tuple are their values at the stored lists of the leaves.** -/
theorem routeWordVals_getD (ws : WordProgram) (c : CExpr R₀.signature) (y : List (Fin d))
    (words : List GroupWordNode) (h : ℕ) :
    (routeWordVals code T X act ws c y words).getD h 1 =
      (pairValue hact hmul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).left :=
  getD_map_fst_tdPairs act T X ws code hact hmul c y words h

/-- **The twists of the decorations read off the environment of the typing table are those of the typing table of the
start marks** (Lemma 14.37). -/
theorem routeEnvKappa_eq (ws : WordProgram) (c : CExpr R₀.signature) (y : List (Fin d)) (S : SharedPositions R₀)
    (P : DecoProgram) (marks : List ((ℕ × ℕ) × ℕ)) :
    routeEnvKappa code T X act ws c y S P marks = routeKappaL T X ws c (marks, []) S.words P := by
  funext i
  unfold routeEnvKappa routeKappaL
  rw [envStart_tdTEnv act T X ws code c y S.words P (marks, []), envTw_tdTEnv act T X ws code c y S.words P marks]

end Values

/-! ## The base of an entry at the typed reading of the walk -/

section Base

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
  (exprP : Program (I × List (Fin d)) (CExpr R₀.signature) (entryInBits eI d) compressBits)
  (PcP : Program (I × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (I × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (I × List (Fin d)) (SharedPositions R₀) (entryInBits eI d) (sharedPositionsBits R₀))
  (origTP origIP : Program (I × List (Fin d)) (List (ℕ × List (KeyPiece R₀))) (entryInBits eI d) (kPSB R₀))
  (marksProgram : Program (I × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (stripLP : Program ℕ Bool NB BB)
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

/-- **The base of an entry of the route is the base of the walk at the typed reading of its tuple**
(Lemmas 14.34 and 14.37): the reading of the start marks at the tuple, read at the typed letters, with the decorations
at the values of the shared group words at the stored lists of the leaves of the tuple (`pairValue`) and their twists
from the typing table of the start marks (`routeKappaL`). -/
theorem routeEnvIn_base_walk (c₀ : CExpr RT.signature) (z : I × List (Fin d)) (hlo : ∀ a, loProgram.run a = X.letterOf a)
    {loT : Letter → Fin RT.letters} {untyped : Fin RT.letters → Fin R₀.letters}
    (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (permMap : R₀.Perms → RT.Perms)
    (hloT : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (hunt : ∀ l a, untyped (T.lo l a) = a)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hKs : 1 ≤ Ks)
    (vals₀ : ℕ → R₀.Perms) (c : CExpr RT.signature) (y : List (Fin d)) :
    EnvBase Tb Gl code y c (typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z)))
      (tdReading (marksReading X.letterOf slot0 (marksProgram.run z) z.2 vals₀) loT untyped hcount
        (fun h => (pairValue hact hmul (sharedP.run z).words (liftLeaf T code
          (EvenProg.outPC T X (eraseDecorated (compactProg (sharedP.run z) (PcP.run z))))
          (routeExpr (exprP.run z) (phiP.run z)) z.2) h).left)
        (compactProg (sharedP.run z) (PcP.run z)) act
        (routeKappaL T X (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
          (routeExpr (exprP.run z) (phiP.run z)) (marksProgram.run z, []) (sharedP.run z).words
          (compactProg (sharedP.run z) (PcP.run z))))
      (lensOf (typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z))))
      ((routeDecoValsProgram code T X letterP letter_run act eI exprP PcP phiP sharedP marksProgram).run z) Ks
      (tdEnv Tb Gl code (typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z))) c y
        ((routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl
          tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP
          c₀).run z).2) := by
  have h := routeEnvIn_base Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP
    letter_run tl tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel
    stripLP c₀ z hlo hcount permMap hloT hunt hdual hmate hKs vals₀ c y
  have hv : (fun h => (routeWordVals code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
      (routeExpr (exprP.run z) (phiP.run z)) z.2 (sharedP.run z).words).getD h 1) =
      fun h => (pairValue hact hmul (sharedP.run z).words (liftLeaf T code
        (EvenProg.outPC T X (eraseDecorated (compactProg (sharedP.run z) (PcP.run z))))
        (routeExpr (exprP.run z) (phiP.run z)) z.2) h).left :=
    funext fun h => routeWordVals_getD T X code act hact hmul _ _ _ _ h
  rw [hv, routeEnvKappa_eq] at h
  exact h

end Base

/-! ## The expansion of the expression of an entry -/

section Text

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum) (p : MacroState)

/-- **The ports of an expression reading the port addresses of the decorated replay move to the compressed program**
(Lemma 14.34), from the word program of the decorated replay itself, when the address map moves every port address to an
address of the compressed program carrying its decorated word. -/
theorem portsMoved_compressDeco_compactProg (Sh : SharedPositions R) {Pc : DecoProgram} {ψ : ℕ → ℕ}
    (hW : ∀ a, RoutePortAddr dd p a → a < (compressDeco (derivedProg dd) wrapperAddr p).length ∧ ψ a < Pc.length ∧
      Pc.word (ψ a) = (compressDeco (derivedProg dd) wrapperAddr p).word a)
    (c : CExpr R.signature) (hc : c.AddrsIn (RoutePortAddr dd p)) :
    c.PortsMoved (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p)) (eraseDecorated (compactProg Sh Pc))
      (renameAddr ψ) := by
  refine portsMoved_of_addrsIn (fun q hq => ?_) c hc
  obtain ⟨a, b⟩ := q
  obtain ⟨-, hψ, hw⟩ := hW a hq
  have e1 : (eraseDecorated (compactProg Sh Pc)).word (ψ a) =
      (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p)).word a := by
    rw [← word_eraseDecorated, ← word_eraseDecorated, compactProg, DecoProgram.word_append _ _ hψ, hw]
  show portWordAt _ (ψ a, b) = portWordAt _ (a, b)
  simp only [portWordAt, e1]

/-- **The expression of an entry expands over the compressed program as the compiled expression of the decorated
replay over the decorated replay** (Lemma 14.34): its ports moved by the address map of the table carry the same words,
when the coupon nodes of list `1` are the identity of the empty word. -/
theorem expandVars_routeExpr_decoFinalW {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature)
    (T : ReplayTable K) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
    (rail : Letter → Bool) (hL : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false))
    (Sh : SharedPositions R) {Pc : DecoProgram} {tab : List (ℕ × ℕ)}
    (hW : ∀ a, RoutePortAddr dd p a → a < (compressDeco (derivedProg dd) wrapperAddr p).length ∧
      KeyRuns.phiOf tab a < Pc.length ∧
      Pc.word (KeyRuns.phiOf tab a) = (compressDeco (derivedProg dd) wrapperAddr p).word a) :
    CExpr.expandVars X (eraseDecorated (compactProg Sh Pc))
        (routeExpr (decoFinalW X NT T (derivedDeco NT dd) hpos transportLabel coreOf rail p).1 tab) =
      CExpr.expandVars X (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p))
        (decoFinalW X NT T (derivedDeco NT dd) hpos transportLabel coreOf rail p).1 :=
  expandVars_mapAddr X _ (portsMoved_compressDeco_compactProg dd p Sh hW _
    (addrsIn_decoFinalW_derived NT dd p X T hpos transportLabel coreOf rail hL))

end Text

end SymPlGH.Record.Direct
