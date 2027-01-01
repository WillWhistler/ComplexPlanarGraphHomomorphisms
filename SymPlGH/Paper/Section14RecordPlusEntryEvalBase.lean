module

public import SymPlGH.Paper.Section14RecordPlusEntryBaseCtx
public import SymPlGH.Even.Direct.TD.TDBaseTabsTyped

/-!
# The tables of the base of the walk on the expansion `D⁺` (Section 14.10, proof of Lemma 14.23)

The base of the walk of an entry of the table of `D⁺` (`plusBaseP`) has the tables of its typed decorated program
(`BaseTabsS`): when the fallbacks of the base program are the fixed tables of the read cups, the read caps and the
transports over an alphabet holding the typed letters, the transports are read on currents closed under them and
holding the last current of every port word, the leaves are read by the leaf program and the oracle values are those
of the two typed tables of the base (`plusBaseP_baseTabsS`, from `baseTabsS_typedTables`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB lensOf eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLensProgram wordLensProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits tokensP tokensP_run
  letterSlots Slot EnvBase tdEnv envBaseProgram envBase_tdEnv OTab EIn einBits TDBase tdBaseBits xsProgram xsProgram_run nodeSlots'
  otabBits lsBits decoSelBits BaseTabsS otAt cupTableProgram capTableProgram trTablePS cw)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {d : ℕ} (code : RT.Perms ↪ Fin d)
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
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (tl : Letter → H → Letter) (tlP : Program (Letter × H) Letter (prodBitEncoding PB (liftBits H)) PB)
  (htl : ∀ x l, tlP.run (x, l) = tl x l) (act : H → RT.Perms → RT.Perms)
  (slot0 : (a : Fin R₀.letters) → Fin (R₀.readerCount a))
  (loProgram : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  {Ctx : Type} (cb : BitEncoding Ctx)
  (exprDecoP : Program Ctx (CExpr R₀.signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits))

variable
  (vzP : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (permsBits (R := RT))))
  (kappaP : Program (Ctx × List (Fin d)) (List H) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (liftBits H)))
  (marksProgram : Program (Ctx × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (turnsProgram insP : Program (Ctx × List (Fin d)) (List (ℕ × DecoSel R₀ ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (prodBitEncoding NB (decoSelBits (R := R₀) NB))))
  (tvP ivProgram : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (permsBits (R := RT))))
  (leafFP : Program ℕ Bool NB BB)

/-- **The base of the walk on the expansion has the tables of its typed decorated program**:
at the decorated program `P₀` of the input and the typed reading of the start marks, the values of the decorations and
the twists that the programs give, when the fallbacks of the base program are the fixed tables of the read cups, the
read caps and the transports over an alphabet holding the typed letters, the transports are read by `trProgram` on currents
`Gl` closed under them and holding the last current of every port word, the currents by `clP` on `Gl`, the leaves by
`leafP`, and the oracle values `Or`, `Ir` are held by the two typed tables of the base. -/
theorem plusBaseP_baseTabsS (hlo : ∀ a, loProgram.run a = X.letterOf a) {loT : Letter → Fin RT.letters}
    {un : Fin RT.letters → Fin R₀.letters} (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a)
    (hloT : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (hunt : ∀ l a, un (T.lo l a) = a)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hKs : 1 ≤ Ks)
    (vals₀ : ℕ → R₀.Perms) (x : Ctx) (y : List (Fin d))
    (alpha : List Letter) (htlA : ∀ a l, tl a l ∈ alpha)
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
    (hlast : ∀ i, i < (typedDecoProgram T X.letterOf tl (exprDecoP.run x).2).length →
      ∀ b, lastCur (pw (eraseDecorated (typedDecoProgram T X.letterOf tl (exprDecoP.run x).2)) i b) ∈ Gl)
    (hcl : ∀ N ∈ Gl, clP.run N = cl N) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hor : ∀ off, otAt ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP
      letter_run tl tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP).run
        (x, y)).2.2.1 off =
        (Or off).tokens)
    (hir : ∀ off, otAt ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP
      letter_run tl tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP).run
        (x, y)).2.2.2 off =
        (Ir off).tokens) :
    BaseTabsS (datumExpansion lo' hd' table) lo cl tr tp tin tout
      (typedDecoProgram T X.letterOf tl (exprDecoP.run x).2)
      (tdReading (marksReading X.letterOf slot0 (marksProgram.run (x, y)) y vals₀) loT un hcount
        (fun h => (vzP.run (x, y)).getD h 1) (exprDecoP.run x).2 act (fun i => (kappaP.run (x, y)).getD i 1))
      (letterCupOf lo' hd') (letterCapOf lo' hd') hF' Tb couponOut carries leaf
      (letterCupH lo' (decoAlg (typedDecoProgram T X.letterOf tl (exprDecoP.run x).2)
        (tdReading (marksReading X.letterOf slot0 (marksProgram.run (x, y)) y vals₀) loT un hcount
          (fun h => (vzP.run (x, y)).getD h 1) (exprDecoP.run x).2 act (fun i => (kappaP.run (x, y)).getD i 1)))
        Tb leaf)
      lo cl tr tp tin tout Or Ir Gl K
      ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl
        tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP).run (x, y)) := by
  rw [plusBaseP_turns] at hor
  rw [plusBaseP_inputs] at hir
  subst hcup hcap htrFb hFbW
  set P₀ := (exprDecoP.run x).2 with hP₀
  set D₀ := marksReading X.letterOf slot0 (marksProgram.run (x, y)) y vals₀
  set vz : ℕ → RT.Perms := fun h => (vzP.run (x, y)).getD h 1
  set κ : ℕ → H := fun i => (kappaP.run (x, y)).getD i 1
  have hxs2 : ∀ q ∈ P₀.map (fun n =>
      (n, nodeSlots' X.letterOf slot0 (y, ((marksProgram.run (x, y)).map Prod.fst, (marksProgram.run (x, y)).map Prod.snd)) n)),
      q.2 = letterSlots D₀ q.1 := by
    intro q hq
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hq
    exact (letterSlots_marksReading X.letterOf slot0 (marksProgram.run (x, y)) y vals₀ n).symm
  have hxsP : (plusXsP T hreaders X letterP letter_run tl tlP htl slot0 loProgram cb exprDecoP marksProgram).run (x, y) =
      (typedDecoProgram T X.letterOf tl P₀).map
        fun nd => (nd, letterSlots (typedDecoReading D₀ loT un hcount (fun _ => 1) P₀ act κ) nd) := by
    have h1 := typedXsProgram_run T hreaders X letterP letter_run tl tlP htl D₀ hcount (fun _ => 1) P₀ act κ hloT hunt
      hdual hmate _ hxs2
    have hP : (P₀.map fun n => (n, nodeSlots' X.letterOf slot0
        (y, ((marksProgram.run (x, y)).map Prod.fst, (marksProgram.run (x, y)).map Prod.snd)) n)).map Prod.fst = P₀ := by
      rw [List.map_map]
      exact List.map_id _
    rw [hP] at h1
    rw [← h1]
    simp only [plusXsP, Program.comp_run, Program.fanout_run, plusP0P_run, routeSlotCtxProgram_run, projectSecond_run,
      xsProgram_run X.letterOf slot0 loProgram hlo]
    rfl
  rw [plusBaseP_run, plusValsP_run, hxsP]
  exact baseTabsS_typedTables T X.letterOf tl P₀ alpha lo' hd' hF' table lo cl tr tp tin tout _ Tb couponOut carries
    leaf LB Gl Or Ir K code trProgram leafP LK clP Ks htlA hleafP hleafW hleafCol hKs (CExpr.identity (0, false)) y _
    (fun k => (typedDecoVals_getD vz P₀ act κ k).symm) _ (by rw [List.map_map]; exact List.map_id _)
    (fun q hq => by
      obtain ⟨nd, -, rfl⟩ := List.mem_map.mp hq
      exact (letterSlots_tdReading D₀ loT un hcount vz (fun _ => 1) P₀ act κ nd).symm)
    _ _ hG htrP hlast hcl
    (fun off => by rw [plusOTabP_run]; exact hor off) (fun off => by rw [plusITabP_run]; exact hir off)

end SymPlGH.Paper.Section14Record
