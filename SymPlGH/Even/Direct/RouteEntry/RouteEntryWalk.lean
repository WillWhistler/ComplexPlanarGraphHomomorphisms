module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryShort

/-!
# The walk facts at the relift with the caps and the small tokens discharged

See Lemmas 14.36 and 14.37, at the lifts of the letters (Lemma 13.25). At an environment of the walk
the facts of `TDLegWalk` at the relifting algebra with the output handle at the
lifts of the nodes (`tdHoutLR`, retyped by `rtOut`) hold under the hypotheses of `TDLegWalk.ofKRR` other than the
bounds: the caps are those of the environment (`K1 = tdCapK1R + KT`, `LW = tdCapLWK`, the bound of the nodes
`tdCapJBR`, a multiple of the order of the lifts, `Ω = tdCapΩ`; `tdWalkCapsRK`), the tokens added by a leaf are bounded
(`ntok_tdHoutLR_le`, `ntok_rtR`), and the outputs of the leaves and blocks are small where their explicit outputs are
short (`hblkO_relift`, `hblkF_relift`): `TDLegWalk.ofKRRS`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB lensOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits NoDupRef SmallToks ntok occKeyLBits slotLBits idColLetterBits smallToks_lit smallToks_ref
  smallToks_cat)


section Run

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
  {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (xl : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {Am : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T Am act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (xl x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (xl x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (xl (dualLetter x)) = (T.σ (xl x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (EvenProg.eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb LB))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB permsBits)) (EvenProg.plBits Pt LB))
  (idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (EvenProg.peBits Pt LB))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (WG WI : ℕ) (trLabel : ℕ)
  (letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin R₀.letters, Fin (readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits readers)) (colBits Tb LB))
  (emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB)) (LKi : ℕ)
  (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
    ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
    (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
  (rdP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (colBits Tb LB))
  (rdOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
  (islP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (domP : Program (I × List (Fin d)) Bool (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) BB)
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀) (P₀ : DecoProgram)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (hr : ∀ a, RT.readerCount a ≤ d) (Or Ir : ℕ → DecoSel RT RT.Perms)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (stripL : ℕ → Bool)
  {carries : Fin RT.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry}
  {letterH : Letter → RT.Perms → (decoAlg (typedDecoProgram T xl tl P₁) (tdReading D₀ loT un hcount vz P₁ act κ)).Sel
    → Fin M.blocks → Tb.Entry}
  {gateE : Letter → ℕ → RT.Perms → Pt.LEntry}
  {idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry}
  {vals : List RT.Perms} {Ks : ℕ} {leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry}
  {letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry}
  {emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry}


local notation "PT" => typedDecoProgram T xl tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
set_option quotPrecheck false in
local notation "HC" => refCons_typed T un xl tl P₁ (DT) hmate hdual
  (hlo : ∀ x l, (DT).lo (tl x l) = T.lo l (xl x)) hunlo
set_option quotPrecheck false in
local notation "HO" => rtOut xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "INP" => EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)
local notation "IP" => EvenProg.inPC T X (eraseDecorated P₀)
local notation "OP" => EvenProg.outPC T X (eraseDecorated P₀)
set_option quotPrecheck false in
/-- The output handle of the walk at the lifts of the nodes at the typed program of `P₁`. -/
local notation "HR" => tdHoutLR laws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀
  (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code xl P₁ stripL Or Ir

/-- **The walk facts at an environment at the relift with the caps of the environment**
(Lemmas 13.25, 14.36 and 14.37): `TDLegWalk.ofKRR` at the output handle at the lifts of the nodes (`tdHoutLR`),
at `K1 = tdCapK1R + KT`, `KT` a bound of the output words of the entries of the table, with the explicit words of
the tokens at most `tdCapLWK`, their nodes at most `tdCapJBR` and the turn terms of the oracle rows of the table of the
environment (`hturns`), for oracle values without slots of a duplication (`hOr`) and leaves and blocks with
short explicit outputs (`hshO`, `hshF₁`, `hshF₂`). -/
def TDLegWalk.ofKRRS (KT Cw ew : ℕ)
    (y : List (Fin d))
    (c : CExpr R₀.signature)
    (b : EvenProg.TDBase Tb Gl)
    (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (lo' : Letter → Fin RT.letters)
    (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a))
    {lo : ℕ → Letter → Fin RT.letters}
    {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]}
    {K : ℕ}
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (occH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Fin M.blocks → Tb.Entry)
    (IH : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel → Fin M.blocks → Tb.Entry)
    (rdH : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → Fin M.blocks → Tb.Entry)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → Prop)
    (tabOP : Program (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) (List (Tok RT × (H × H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
    (rtP : Program (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))))
    (rt : CExpr R₀.signature → H → (ART).Sel → (ART).Sel)
    (htab : TabReads T un (PT) (DT) e.2.1.2)
    (hT : EvenProg.BaseTabsS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout (PT) (DT) (letterCupOf
      lo' hd')
      (letterCapOf lo' hd') hF' Tb couponOut carries leaf letterH lo cl tr tp tin tout Or Ir Gl K e.2.2)
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals))
    (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (hvals : ∀ k, (DT).decoVal k = vals.getD k 1)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks (DT) ((PT).word j))
    (hks : 1 ≤ Ks)
    (hOr : ∀ off, NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl)
    (hlast : ∀ x, x < (PT).length → ∀ b, lastCur (pw (eraseDecorated (PT)) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, EvenProg.Late (PT) j → cupFbP.run (pw (eraseDecorated (PT)) j b, h,
        DecoSel.den (PT) (DT) (cupSel (j, b) g), col) =
      readCupL lo' (letterCupOf lo' hd') (decoAlg (typedDecoProgram T xl tl P₁) (tdReading D₀ loT un hcount vz P₁ act
        κ)) Tb couponOut carries leaf letterH (pw (eraseDecorated
        (PT)) j b) h
        (cupSel (j, b) g) col)
    (hfbA : ∀ j b g h col, EvenProg.Late (PT) j → capFbP.run (pw (eraseDecorated (PT)) j b, h,
        DecoSel.den (PT) (DT) (capSel (j, b) (h⁻¹ * g)), DecoSel.den (PT) (DT) (capSel (j, b) g), col) =
      capFallback lo' (letterCapOf lo' hd') hF' (decoAlg (typedDecoProgram T xl tl P₁) (tdReading D₀ loT un hcount vz
        P₁ act κ)) Tb couponOut carries leaf (pw (eraseDecorated
        (PT)) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N)
    (hcl0 : clP.run 0 = cl 0)
    (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h)
    (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG)
    (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI)
    (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LKi)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LKi)
    (hact : ∀ g, act 1 g = g)
    (hislLeaf : ∀ s : CExpr R₀.signature, IsLeafC s → isIslandC s = false)
    (hCk : ∀ s q v, EvenProg.SubAt c 0 0 s q v → EvenProg.BlockL carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), C s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        TDLeafOK trLabel s)
    (hHoutB : ∀ s q v, EvenProg.SubAt c 0 0 s q v → EvenProg.BlockL carriesC isIslandC s → IsWordNode s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), C s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        (HR) s (EvenProg.yseg y v s) off st.1 ((ART).move st.2.1 (permLift (IP s) st.1) σ) =
          tdHoutL (laws := laws) T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀ (eraseDecorated P₀)
            couponOut cl tr trLabel hr couponOutL code Or Ir s (EvenProg.yseg y v s) off st.1
            ((ART).move st.2.1 (permLift (IP s) st.1) σ))
    (hHoutW : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) →
      ∀ off (ρ : H) (τ : (ART).Sel), C' s (EvenProg.yseg y v s) off ρ τ →
        (HR) s (EvenProg.yseg y v s) off ρ τ = tdHoutL (laws := laws) T readers hreaders un hun act (PT) (DT) hunlo hS
          (HC)
          Im lo₀ table₀ (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code Or Ir s (EvenProg.yseg y v s) off
          ρ (rt s ρ τ))
    (hrtP : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) →
      ∀ off (ρ t : H) (τ : (ART).Sel), C' s (EvenProg.yseg y v s) off ρ τ →
        rtP.run (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1)) =
          (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 (rt s ρ τ).1)))
    (htabO : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel),
      C' (.table l a b) (EvenProg.yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), tabOP.run (e, (5, EvenProg.rootAt q
          (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t),
            encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.table l a b)
            (EvenProg.yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ).1)
    (hoccC : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel),
      C (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ →
        (occBPL Tb LB Gl R₀ d readers un hun occTP mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
          fun col => occH (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ col)
    (hoccO : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel),
      C (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ →
        (rtAToksProgram T readers hreaders un hun act).run ((st.1, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers
          hreaders un hun occTP mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1))) =
          encTyped T un e.2.1.2 ((HO (HR)) (.occ k) (EvenProg.yseg y v (.occ k)) off st.1
            ((ART).move st.2.1 (permLift (IP (.occ k)) st.1) σ)).1)
    (hoccO' : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel),
      C' (.occ k) (EvenProg.yseg y v (.occ k)) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers
          hreaders un hun occTP mI).run
            (e, (5, EvenProg.rootAt q (.occ k), v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 ((HO (HR)) (.occ k) (EvenProg.yseg y v (.occ k)) off ρ τ).1)
    (hrdC : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsReaderBlock carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), C s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        rdP.run (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 ((ART).move st.2.1 (permLift (IP s) st.1) σ).1)) =
          fun col => rdH s (EvenProg.yseg y v s) off st.1 ((ART).move st.2.1 (permLift (IP s) st.1) σ) col)
    (hrdO : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsReaderBlock carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), C s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        (rtAToksProgram T readers hreaders un hun act).run ((st.1, e.2.2.1.1.1.2.1), rdOP.run (e, (0, EvenProg.rootAt q s,
            v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 ((ART).move st.2.1 (permLift (IP s) st.1) σ).1))) =
          encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) s (EvenProg.yseg y v s) off
            st.1
            ((ART).move st.2.1 (permLift (IP s) st.1) σ)).1)
    (hrdO' : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsReaderBlock carriesC isIslandC s →
      ∀ off (ρ : H) (t : H) (τ : (ART).Sel), C' s (EvenProg.yseg y v s) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), rdOP.run (e, (5, EvenProg.rootAt q s, v,
          off, (ρ, 1, t),
          encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 ((HO (HR)) s (EvenProg.yseg y v s) off ρ τ).1)
    (hislP : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ∀ off (ρ : H) (τ : (ART).Sel),
        islP.run (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 τ.1),
            encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.comp f g)
              (EvenProg.yseg y v (.comp f g)) off ρ τ).1)) =
          fun col => IH (.comp f g) (EvenProg.yseg y v (.comp f g)) off ρ τ
            (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.comp f g) (EvenProg.yseg y v (.comp f g)) off
              ρ τ)
            col)
    (hone : EvenProg.CompRelifts code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) carriesC isIslandC (fun _ => True)
      C C' T.σ)
    (hfl : EvenProg.FlowIL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) carriesC isIslandC C C' T.σ c y 0 1 1 1
      ((ART).lit []))
    (hCw : Cw = walkFoldCL RT Tb LB H (tdCapK0 RT R₀)
      (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
        trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
          (rtAToksProgram T readers hreaders un hun act)))
      (EvenProg.progOutE (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
        trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
          (rtAToksProgram T readers hreaders un hun act)))
      (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T
        readers hreaders un hun act)))
      (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T
        readers hreaders un hun act))) *
      (tdCapK1R RT H + KT + 1 + 1) ^ walkFoldEL RT Tb LB H (tdCapK0 RT R₀)
        (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
          trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
            (rtAToksProgram T readers hreaders un hun act)))
        (EvenProg.progOutE (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
          trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
            (rtAToksProgram T readers hreaders un hun act)))
        (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP
          (moveRtProgram T readers hreaders un hun act)))
        (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP
          (moveRtProgram T readers hreaders un hun act))))
    (hew : ew = walkFoldEL RT Tb LB H (tdCapK0 RT R₀)
      (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
        trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
          (rtAToksProgram T readers hreaders un hun act)))
      (EvenProg.progOutE (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP
        trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act)
          (rtAToksProgram T readers hreaders un hun act)))
      (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T
        readers hreaders un hun act)))
      (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T
        readers hreaders un hun act))))
    (hturns : ∀ off, ∃ o, EvenProg.otAt e.2.2.2.2.1 o = (Or off).tokens)
    (hshO : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → ∀ off ρ (τ : (ART).Sel),
      C' s (EvenProg.yseg y v s) off ρ τ → LeafShort laws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀
        table₀ (eraseDecorated P₀) couponOut
        trLabel hr couponOutL
        code stripL (tdCapLWK Tb LB Gl R₀ H d KT e) Or s (EvenProg.yseg y v s) off ρ (rtR T readers
          hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ))
    (hshF₁ : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → EvenProg.BlockL carriesC isIslandC s →
      ∀ off ρ h t (σ : (ART).Sel), C s (EvenProg.yseg y v s) off ρ h t σ →
        LeafShort laws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀ (eraseDecorated P₀) couponOut
        trLabel hr couponOutL
        code stripL (tdCapLWK Tb LB Gl R₀ H d KT e) Or s (EvenProg.yseg y v s) off ρ (rtR T readers
          hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ ((ART).move h (permLift (IP s) ρ) σ)))
    (hshF₂ : ∀ k ls q v, EvenProg.SubAt c 0 0 (.comp (.occ k) (.select ls)) q v →
      ∀ off ρ h t (σ : (ART).Sel),
        C (.comp (.occ k) (.select ls)) (EvenProg.yseg y v (.comp (.occ k) (.select ls))) off ρ h t σ →
        LeafShort laws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀ (eraseDecorated P₀) couponOut
        trLabel hr couponOutL
        code stripL (tdCapLWK Tb LB Gl R₀ H d KT e) Or (.occ k) ((EvenProg.yseg y v (.comp (.occ k)
          (.select ls))).take (nVars (.occ k))) off ρ
            (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ ((ART).move h (permLift (IP (.comp
              (.occ k) (.select ls))) ρ) σ)) ∧
          LeafShort laws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀ (eraseDecorated P₀)
            couponOut
        trLabel hr couponOutL
        code stripL (tdCapLWK Tb LB Gl R₀ H d KT e) Or (.select ls) ((EvenProg.yseg y v (.comp (.occ k)
          (.select ls))).drop (nVars (.occ k)))
            (off + nWord (.occ k)) ρ (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ ((HO (HR))
              (.occ k)
              ((EvenProg.yseg y v (.comp (.occ k) (.select ls))).take (nVars (.occ k))) off ρ
              ((ART).move h (permLift (IP (.comp (.occ k) (.select ls))) ρ) σ)))) :
    TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act
      (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀
        WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers
          hreaders un hun act))
      (tdLeafOPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel occTP mI rdOP (rtAToksProgram T readers hreaders un
        hun act) rtP tabOP)
      (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T readers hreaders un
        hun act)) islandTokProgram carriesC X code
      (moveRtProgram T readers hreaders un hun act)
      (fun _ : Unit => ART) (fun _ σ => σ.1) Cw ew y c P₀ () (fun _ => (HO (HR))) isIslandC e :=
  have caps := tdWalkCapsRK Tb LB Gl R₀ H d KT e hctx Or hturns
  TDLegWalk.ofKRR (Cw := Cw) (ew := ew) (y := y) (c := c) (b := b) (e := e) (he := he) (lo' := lo') (hd' := hd') (hF'
    := hF') (isIslandC := isIslandC) (hisl := hisl) (occH := occH) (IH := IH) (rdH := rdH) (C := C) (C' := C') (tabOP
    := tabOP) (rtP := rtP) (rt := rt) (htab := htab) (hT := hT) (hctx := hctx) (hfits := hfits) (hvals := hvals) (hsl
    := hsl) (hks := hks) (hOr := hOr) (hG := hG) (hlast := hlast) (hfbC := hfbC) (hfbA := hfbA) (hleafP := hleafP)
    (hleafW := hleafW) (hleafCol := hleafCol) (hcl := hcl) (hcl0 := hcl0) (htrP := htrP) (hgate := hgate) (hid := hid)
    (hGw := hGw) (hIw := hIw) (hletP := hletP) (hempP := hempP) (hletW := hletW) (hempW := hempW) (hact := hact)
    (hislLeaf := hislLeaf) (hCk := hCk) (hHoutB := hHoutB) (hHoutW := hHoutW) (hrtP := hrtP) (htabO := htabO) (hoccC
    := hoccC) (hoccO := hoccO) (hoccO' := hoccO') (hrdC := hrdC) (hrdO := hrdO) (hrdO' := hrdO') (hislP := hislP)
    (hone := hone) (hfl := hfl) (hCw := hCw) (hew := hew)
    (K0 := tdCapK0 RT R₀) (K1 := tdCapK1R RT H + KT) (Hout := HR) (LW := tdCapLWK Tb LB Gl R₀ H d KT e) (JB :=
      tdCapJBR Tb LB Gl R₀ H d e)
    (hJBH := dvd_tdCapJBR Tb LB Gl R₀ H d e) (Ω := tdCapΩ Tb LB Gl R₀ H d e)
    (hntok := fun c' y' off ρ a _ => by
      rw [show ((HO (HR)) c' y' off ρ a).1 = (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ ((HR)
        c' y' off ρ a)).1 from rfl,
        ntok_rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁]
      exact ntok_tdHoutLR_le T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀ (eraseDecorated P₀)
        couponOut cl tr trLabel hr couponOutL code xl P₁ hact stripL Or Ir _ caps.2.2.2.2.2.1 c' y' off ρ a)
    (hblkO := hblkO_relift T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS Im lo₀
      table₀ (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code stripL Or Ir y c caps.2.2.2.1
      (dvd_tdCapJBR Tb LB Gl R₀ H d e) hOr caps.2.2.2.2.1 C' hshO)
    (hblkF := hblkF_relift T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS Im lo₀
      table₀ (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code stripL Or Ir (IP) (OP) carriesC isIslandC
        y c
      caps.2.2.2.1 (dvd_tdCapJBR Tb LB Gl R₀ H d e) hOr caps.2.2.2.2.1 C hshF₁ hshF₂)
    (hLW := caps.1) (hJB := caps.2.1) (hKn := caps.2.2.1) ..

end Run

end SymPlGH.Record.Direct
