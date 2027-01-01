module

public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.TD.TDBaseTabsTyped

/-!
# The tables of the base of an entry of the route

Lemma 14.37, at the lifts of the letters (Lemma 14.24).

The base returned by the environment of an entry (`routeEnvInProgram_run`) is the base program at the typed program of the
entry, the values of its decorations at the typed reading of its tuple, its typed nodes with their selected letters and
its two typed tables. When the fallbacks of the environment are the fixed tables of the read cups, the read caps and the
transports over an alphabet holding the typed letters, the base has the tables of the typed program
(`routeEnvIn_baseTabsS`, from `baseTabsS_typedTables`), the oracle values read off the two typed tables of the entry.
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

open SymPlGH.Evaluation.Odd.Record.EvenProg in
/-- **The base of an entry of the route has the tables of its typed program** (Lemma 14.37): at the fixed
tables of the read cups, the read caps and the transports over an alphabet holding the typed letters, the transports
read on currents closed under them and holding the last current of every port word, the leaves read by `leafP`, and
the oracle values read off the two typed tables of the base (`routeEnvIn_tables`; `baseTabsS_typedTables` at
`routeEnvInProgram_run`). -/
theorem routeEnvIn_baseTabsS (c₀ : CExpr RT.signature) (z : I × List (Fin d)) (hlo : ∀ a, loProgram.run a = X.letterOf a)
    {loT : Letter → Fin RT.letters} {untyped : Fin RT.letters → Fin R₀.letters}
    (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (permMap : R₀.Perms → RT.Perms)
    (hloT : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (hunt : ∀ l a, untyped (T.lo l a) = a)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hKs : 1 ≤ Ks)
    (vals₀ : ℕ → R₀.Perms) (alpha : List Letter) (htlA : ∀ x l, tl x l ∈ alpha)
    (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a))
    (table : ℕ → (u v : Word) → Option (OExpr RT.signature (u.map lo') (v.map lo')))
    (lo : ℕ → Letter → Fin RT.letters) (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ)
    (tp : Letter → ℕ → Fin RT.signature.coupons)
    (tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M])
    (tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x])
    (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
    (carries : Fin RT.signature.coupons → Bool)
    (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e →
      RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry)
    (hcup : cupFbP = cupTableProgram (datumExpansion lo' hd' table) (letterCupOf lo' hd') Tb couponOut carries leaf
      (letterCupH lo' (SelAlg.explicit RT) Tb leaf) LB alpha)
    (hcap : capFbP = capTableProgram (datumExpansion lo' hd' table) (letterCapOf lo' hd') hF' Tb couponOut carries leaf LB
      alpha)
    (htrFb : trFbP = trTablePS lo cl tr tp tin tout Tb couponOut carries leaf LB alpha Gl)
    (hFbW : FbW = fbWTyped alpha lo' hd' hF' table lo cl tr tp tin tout Tb couponOut carries leaf LB Gl)
    {leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry} (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (htrP : ∀ x N, trProgram.run (x, N) = tr x N)
    (hlast : ∀ x, x < (typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z))).length →
      ∀ b, lastCur (pw (eraseDecorated (typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z))))
        x b) ∈ Gl)
    (hcl : ∀ N ∈ Gl, clP.run N = cl N) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hor : ∀ off, otAt ((routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP
      letter_run tl tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel
      stripLP c₀).run z).2.2.2.1 off = (Or off).tokens)
    (hir : ∀ off, otAt ((routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP
      letter_run tl tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel
      stripLP c₀).run z).2.2.2.2 off = (Ir off).tokens) :
    BaseTabsS (datumExpansion lo' hd' table) lo cl tr tp tin tout
      (typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z)))
      (tdReading (marksReading X.letterOf slot0 (marksProgram.run z) z.2 vals₀) loT untyped hcount
        (fun h => (routeWordVals code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
          (routeExpr (exprP.run z) (phiP.run z)) z.2 (sharedP.run z).words).getD h 1)
        (compactProg (sharedP.run z) (PcP.run z)) act
        (routeEnvKappa code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
          (routeExpr (exprP.run z) (phiP.run z)) z.2 (sharedP.run z) (compactProg (sharedP.run z) (PcP.run z))
          (marksProgram.run z)))
      (letterCupOf lo' hd') (letterCapOf lo' hd') hF' Tb couponOut carries leaf
      (letterCupH lo' (decoAlg (typedDecoProgram T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z)))
        (tdReading (marksReading X.letterOf slot0 (marksProgram.run z) z.2 vals₀) loT untyped hcount
          (fun h => (routeWordVals code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
            (routeExpr (exprP.run z) (phiP.run z)) z.2 (sharedP.run z).words).getD h 1)
          (compactProg (sharedP.run z) (PcP.run z)) act
          (routeEnvKappa code T X act (eraseDecorated (compactProg (sharedP.run z) (PcP.run z)))
            (routeExpr (exprP.run z) (phiP.run z)) z.2 (sharedP.run z) (compactProg (sharedP.run z) (PcP.run z))
            (marksProgram.run z)))) Tb leaf)
      lo cl tr tp tin tout Or Ir Gl K
      ((routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl
        tlP htl act slot0 loProgram railP hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP
        c₀).run z).2 := by
  rw [routeEnvIn_tables] at hor hir
  subst hcup hcap htrFb hFbW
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
  exact baseTabsS_typedTables T X.letterOf tl (compactProg (sharedP.run z) (PcP.run z)) alpha lo' hd' hF' table lo
    cl tr tp tin tout _ Tb couponOut carries leaf LB Gl Or Ir K code trProgram leafP LK clP Ks htlA hleafP hleafW hleafCol
    hKs c₀ z.2 _ (fun k => (typedDecoVals_getD _ _ act _ k).symm) _ (by rw [List.map_map]; exact List.map_id _)
    (fun x hx => by
      obtain ⟨nd, -, rfl⟩ := List.mem_map.mp hx
      exact (letterSlots_tdReading _ _ _ _ _ _ _ act _ nd).symm)
    _ _ hG htrP hlast hcl hor hir

end Env

end SymPlGH.Record.Direct
