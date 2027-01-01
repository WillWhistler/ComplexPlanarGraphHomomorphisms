module

public import SymPlGH.Even.Direct.TD.TDLegWalkKR
public import SymPlGH.Even.Direct.LiftSelReliftProg
public import SymPlGH.Even.Direct.RouteCore.RouteCoreRelift
public import SymPlGH.Even.Direct.RouteCore.RouteCoreWalkR

/-!
# The walk facts of the frames of the walk at the lifts from the leaf programs in the relifting algebra

Lemmas 14.36 and 14.37, at the lifts of the letters, read in the
labelled frame of Lemmas 14.24 and 14.34. In the relifting algebra at the typed decorated program
(`liftSelReliftTD`) the frames are moved by the move program of the relifting algebra (`moveRtProgram`) and the outputs of the
leaves are retyped at the right lift (`rtAToksProgram`), so that the output handle is the handle retyping its outputs
(`rtOut Hout`; decision of the leaf outputs). A retyped term has the tokens of the term (`ntok_retypeRef`), and its
references stay at the nodes of the term, so its tokens stay small at a bound of the addresses that is a multiple of
the order of the lifts (`smallToks_retypeRef`). Then the walk facts at an environment hold (`TDLegWalk.ofKRR`): the leaf
functions of the walk (`tdWalkLeavesLKRA` at the move of the relifting algebra), its term operations
(`walkOpsL_liftSelRelift`), the small traces (`traceOpsL_of`), the condition of the walk at the root and the cap.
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

section Trace

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms) (PT : DecoProgram)
  (DT : DecoReading RT) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- **A retyped term has small tokens where the term has**, at a bound of the addresses that is a multiple of the
order of the lifts: a retyped reference is a copy of the node of the reference, whose addresses are below the next
multiple of the order. -/
theorem smallToks_retypeRef {LW JB : ℕ} (hJB : Fintype.card H ∣ JB) :
    ∀ (l : H) (σ : DecoSel RT RT.Perms), SmallToks LW JB σ →
      SmallToks LW JB (retypeRef T readers hreaders un hun act PT DT lo P l σ)
  | l, .lit s, h => by
      simp only [retypeRef, smallToks_lit] at h ⊢
      rw [length_selWord, untypeSel, List.length_map]
      exact h
  | l, .ref a k b, h => by
      unfold retypeRef
      split_ifs with ha
      · exact h
      · rw [smallToks_ref] at h ⊢
        obtain ⟨m, rfl⟩ := hJB
        have hc := Fintype.card_pos (α := H)
        have hi : (a - 1) / Fintype.card H < m := (Nat.div_lt_iff_lt_mul hc).mpr (by
          rw [Nat.mul_comm]
          omega)
        have hl := (Fintype.equivFin H (portLiftAt T lo P ((a - 1) / Fintype.card H) b l)).isLt
        have hm := Nat.mul_le_mul_right (Fintype.card H) (Nat.succ_le_of_lt hi)
        unfold typedAddr
        rw [Nat.succ_mul] at hm
        rw [Nat.mul_comm (Fintype.card H) m]
        omega
  | l, .cat x y, h => by
      rw [smallToks_cat] at h
      simp only [retypeRef, smallToks_cat]
      exact ⟨smallToks_retypeRef hJB l x h.1, smallToks_retypeRef hJB _ y h.2⟩
  | _, .dupRef _ _ _ _, h => h

end Trace

section Moves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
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

local notation "PT" => typedDecoProgram T xl tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS

/-- A move in the relifting algebra keeps the number of tokens. -/
theorem ntok_liftSelReliftTD_move (g : RT.Perms) (l : H) (a : (ART).Sel) : ntok ((ART).move g l a).1 = ntok a.1 := by
  show ntok (retypeRef T readers hreaders un hun act (PT) (DT) xl P₁ l
    (moveTyped T readers hreaders un hun act (PT) (DT) g l a.1)) = _
  rw [ntok_retypeRef, ntok_moveTyped]

/-- A move in the relifting algebra of a term with small tokens has small tokens, at a bound of the addresses that is
a multiple of the order of the lifts. -/
theorem smallToks_liftSelReliftTD_move {LW JB : ℕ} (hJB : Fintype.card H ∣ JB) (g : RT.Perms) (l : H) (a : (ART).Sel)
    (h : SmallToks LW JB a.1) : SmallToks LW JB ((ART).move g l a).1 :=
  smallToks_retypeRef T readers hreaders un hun act (PT) (DT) xl P₁ hJB l _
    (smallToks_moveTyped T readers hreaders un hun act (PT) (DT) g l a.1 h)

end Moves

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

/-- **The walk facts at an environment from the leaf programs of the walk at the lifts in the relifting algebra**
(Lemmas 14.24, 14.34, 14.36 and 14.37): the facts of `TDLegWalk` for the leaf
programs `tdLeafRP`, `tdLeafOPKR`, `islandColTD` with the move program `moveRtProgram` and the outputs retyped at the right
lift (`rtAToksProgram`), the relifting algebra at the typed program of `P₁` and the output handle retyping the outputs of
`Hout` (`rtOut Hout`), under the hypotheses of `TDLegWalk.ofKR` with the outputs of the leaves retyped, `Hout` the word
handle at the word nodes (`hHoutB`, `hHoutW`), the outputs of the first arms of the composites keeping the re-lift
(`hone`, from `compRelifts_tdWalk`) and the bound of the addresses a multiple of the order of the lifts (`hJBH`). -/
def TDLegWalk.ofKRR (K0 K1 Cw ew : ℕ) (y : List (Fin d)) (c : CExpr R₀.signature) (b : EvenProg.TDBase Tb Gl) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a))
    {lo : ℕ → Letter → Fin RT.letters} {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]} {K : ℕ}
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (occH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Fin M.blocks → Tb.Entry)
    (IH : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel → Fin M.blocks → Tb.Entry)
    (rdH : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → Fin M.blocks → Tb.Entry)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → Prop)
    (tabOP : Program (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) (List (Tok RT × (H × H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
    (Hout : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    (rtP : Program (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))))
    (rt : CExpr R₀.signature → H → (ART).Sel → (ART).Sel)
    (htab : TabReads T un (PT) (DT) e.2.1.2)
    (hT : EvenProg.BaseTabsS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout (PT) (DT) (letterCupOf
      lo' hd')
      (letterCapOf lo' hd') hF' Tb couponOut carries leaf letterH lo cl tr tp tin tout Or Ir Gl K e.2.2)
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals)) (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (hvals : ∀ k, (DT).decoVal k = vals.getD k 1)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks (DT) ((PT).word j)) (hks : 1 ≤ Ks)
    (hOr : ∀ off, NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < (PT).length → ∀ b, lastCur (pw (eraseDecorated (PT)) x b) ∈ Gl)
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
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N) (hcl0 : clP.run 0 = cl 0) (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI)
    (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LKi)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LKi) (hact : ∀ g, act 1 g = g)
    (hislLeaf : ∀ s : CExpr R₀.signature, IsLeafC s → isIslandC s = false)
    (hCk : ∀ s q v, EvenProg.SubAt c 0 0 s q v → EvenProg.BlockL carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), C s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        TDLeafOK trLabel s)
    (hHoutB : ∀ s q v, EvenProg.SubAt c 0 0 s q v → EvenProg.BlockL carriesC isIslandC s → IsWordNode s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), C s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        Hout s (EvenProg.yseg y v s) off st.1 ((ART).move st.2.1 (permLift (IP s) st.1) σ) =
          tdHoutL (laws := laws) T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀ (eraseDecorated P₀)
            couponOut cl tr trLabel hr couponOutL code Or Ir s (EvenProg.yseg y v s) off st.1
            ((ART).move st.2.1 (permLift (IP s) st.1) σ))
    (hHoutW : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) →
      ∀ off (ρ : H) (τ : (ART).Sel), C' s (EvenProg.yseg y v s) off ρ τ →
        Hout s (EvenProg.yseg y v s) off ρ τ = tdHoutL (laws := laws) T readers hreaders un hun act (PT) (DT) hunlo hS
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
          (CExpr.table (S :=
          R₀.signature) l a b), v, off, (ρ, 1, t),
            encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO Hout) (.table l a b)
            (EvenProg.yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ).1)
    (hoccC : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel),
      C (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ →
        (occBPL Tb LB Gl R₀ d readers un hun occTP mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
          fun col => occH (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ col)
    (hoccO : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel),
      C (.occ k) (EvenProg.yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ →
        (rtAToksProgram T readers hreaders un hun act).run ((st.1, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers
          hreaders un hun occTP
          mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1))) =
          encTyped T un e.2.1.2 ((HO Hout) (.occ k) (EvenProg.yseg y v (.occ k)) off st.1
            ((ART).move st.2.1 (permLift (IP (.occ k)) st.1) σ)).1)
    (hoccO' : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel),
      C' (.occ k) (EvenProg.yseg y v (.occ k)) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers hreaders
          un hun occTP mI).run
            (e, (5, EvenProg.rootAt q (.occ k), v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 ((HO Hout) (.occ k) (EvenProg.yseg y v (.occ k)) off ρ τ).1)
    (hrdC : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsReaderBlock carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), C s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        rdP.run (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 ((ART).move st.2.1 (permLift (IP s) st.1) σ).1)) =
          fun col => rdH s (EvenProg.yseg y v s) off st.1 ((ART).move st.2.1 (permLift (IP s) st.1) σ) col)
    (hrdO : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsReaderBlock carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), C s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        (rtAToksProgram T readers hreaders un hun act).run ((st.1, e.2.2.1.1.1.2.1), rdOP.run (e, (0, EvenProg.rootAt q s, v,
          off, (st.1, 1, 1),
            encTyped T un e.2.1.2 ((ART).move st.2.1 (permLift (IP s) st.1) σ).1))) =
          encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO Hout) s (EvenProg.yseg y v s) off
            st.1
            ((ART).move st.2.1 (permLift (IP s) st.1) σ)).1)
    (hrdO' : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsReaderBlock carriesC isIslandC s →
      ∀ off (ρ : H) (t : H) (τ : (ART).Sel), C' s (EvenProg.yseg y v s) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), rdOP.run (e, (5, EvenProg.rootAt q s, v,
          off, (ρ, 1, t),
          encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 ((HO Hout) s (EvenProg.yseg y v s) off ρ τ).1)
    (hislP : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ∀ off (ρ : H) (τ : (ART).Sel),
        islP.run (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 τ.1),
            encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO Hout) (.comp f g)
              (EvenProg.yseg y v (.comp f g)) off ρ τ).1)) =
          fun col => IH (.comp f g) (EvenProg.yseg y v (.comp f g)) off ρ τ
            (outOL code act IP OP (eraseDecorated P₀) (ART) (HO Hout) (.comp f g) (EvenProg.yseg y v (.comp f g)) off
              ρ τ)
            col)
    (hone : EvenProg.CompRelifts code act IP OP (eraseDecorated P₀) (ART) (HO Hout) carriesC isIslandC (fun _ => True)
      C C' T.σ)
    {LW JB : ℕ} (hJBH : Fintype.card H ∣ JB) (Ω : ℕ)
    (hntok : ∀ (c' : CExpr R₀.signature) (y' : List (Fin d)) (off : ℕ) (ρ : H) (a : (ART).Sel), IsLeafC c' →
      ntok ((HO Hout) c' y' off ρ a).1 ≤ ntok a.1 + (Ω + 6 * (PT).length + 3))
    (hblkO : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → ∀ off ρ (τ : (ART).Sel), True →
      SmallToks LW JB τ.1 → C' s (EvenProg.yseg y v s) off ρ τ →
      SmallToks LW JB ((HO Hout) s (EvenProg.yseg y v s) off ρ τ).1)
    (hblkF : ∀ s q v, EvenProg.SubAt c 0 0 s q v → EvenProg.BlockL carriesC isIslandC s →
      ∀ off ρ h t (σ : (ART).Sel), True → SmallToks LW JB σ.1 → C s (EvenProg.yseg y v s) off ρ h t σ →
      SmallToks LW JB (outOL code act IP OP (eraseDecorated P₀) (ART) (HO Hout) s (EvenProg.yseg y v s) off ρ
        ((ART).move h (permLift (IP s) ρ) σ)).1)
    (hfl : EvenProg.FlowIL code act IP OP (eraseDecorated P₀) (ART) (HO Hout) carriesC isIslandC C C' T.σ c y 0 1 1 1
      ((ART).lit []))
    (hCw : Cw = walkFoldCL RT Tb LB H K0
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
      (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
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
    (hew : ew = walkFoldEL RT Tb LB H K0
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
    (hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1)
    (hKn : Ω + 6 * (PT).length + 3 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6) :
    TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act
      (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀
        WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers
          hreaders un hun act))
      (tdLeafOPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel occTP mI rdOP (rtAToksProgram T readers hreaders un
        hun act) rtP tabOP)
      (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T readers hreaders un
        hun act)) islandTokProgram carriesC X code
      (moveRtProgram T readers hreaders un hun act)
      (fun _ : Unit => ART) (fun _ σ => σ.1) Cw ew y c P₀ () (fun _ => (HO Hout)) isIslandC e :=
  have hc : e.1.1.1 = c.tokens := by
    rw [← he, EvenProg.envLP_run]
  have htag : ∀ s q v, EvenProg.SubAt c 0 0 s q v →
      (wTagP Tb LB Gl R₀ d).run (e, EvenProg.rootAt q s) = EvenProg.rootTag s := by
    intro s q v hs
    simp only [wTagP, Program.comp_run, EvenProg.elTokAt_run, projectFirst_run, EvenProg.elPosProgram_run]
    rw [hc]
    exact EvenProg.tag_root c hs
  have hinPP : ∀ s q v, EvenProg.SubAt c 0 0 s q v → (INP).run (e, EvenProg.rootAt q s) = IP s := by
    intro s q v hs
    rw [← he]
    exact EvenProg.inELP_root (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
      (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b hs
  have hlay := EvenProg.walkLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b carriesC isIslandC islandTokProgram hisl
  have hmvE : ∀ g l (σ : (ART).Sel),
      (moveRtProgram (LB := LB) T readers hreaders un hun act).run (e, (g, (l, encTyped T un e.2.1.2 σ.1))) =
        encTyped T un e.2.1.2 ((ART).move g l σ).1 := by
    intro g l σ
    rw [moveRtProgram_run, hctx, moveAToks_encTyped T readers hreaders un hun act (PT) (DT) htab g σ.1 l σ.2]
    exact retypeAToks_encTyped xl tl loT P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate htab
      (CompileProg.lensOf_getD _) _ l
      (noDupRef_moveTyped T readers hreaders un hun act (PT) (DT) g l σ.1 σ.2)
  have hHB : ∀ s q v, EvenProg.SubAt c 0 0 s q v → EvenProg.BlockL carriesC isIslandC s → IsWordNode s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), C s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ →
        (rtAToksProgram T readers hreaders un hun act).run ((st.1, e.2.2.1.1.1.2.1), encTyped T un e.2.1.2 (tdHoutL (laws :=
          laws) T readers
          hreaders un hun act (PT) (DT) hunlo hS
          (HC) Im lo₀ table₀ (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code Or Ir s (EvenProg.yseg y v
            s)
            off st.1 ((ART).move st.2.1 (permLift (IP s) st.1) σ)).1) =
          encTyped T un e.2.1.2 ((HO Hout) s (EvenProg.yseg y v s) off st.1
            ((ART).move st.2.1 (permLift (IP s) st.1) σ)).1 := by
    intro s q v hs hb hw off st σ hC
    rw [rtAToksProgram_run, hctx]
    dsimp only
    rw [rtAToks_encTyped xl tl loT P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS (HC) hact htab
      (CompileProg.lensOf_getD _)]
    unfold rtOut
    rw [hHoutB s q v hs hb hw off st σ hC]
  have hHW : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) →
      ∀ off (ρ : H) (τ : (ART).Sel), C' s (EvenProg.yseg y v s) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), encTyped T un e.2.1.2 (tdHoutL (laws :=
          laws) T readers
          hreaders un hun act (PT) (DT) hunlo hS (HC)
          Im lo₀ table₀ (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code Or Ir s (EvenProg.yseg y v s) off
            ρ (rt s ρ τ)).1) =
          encTyped T un e.2.1.2 ((HO Hout) s (EvenProg.yseg y v s) off ρ τ).1 := by
    intro s q v hs hl hw hnt off ρ τ hC
    rw [rtAToksProgram_run, hctx]
    dsimp only
    rw [rtAToks_encTyped xl tl loT P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS (HC) hact htab
      (CompileProg.lensOf_getD _)]
    unfold rtOut
    rw [hHoutW s q v hs hl hw hnt off ρ τ hC]
  have lv := tdWalkLeavesLKRA Tb LB Gl R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) INP leafP LK cupFbP
    capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP (moveRtProgram T readers
      hreaders un hun act) (rtAToksProgram T readers hreaders un hun act) Im lo₀ table₀
    (eraseDecorated P₀) lo' hd' hF' hr Or Ir code couponOutL IP OP carriesC isIslandC c y occH IH rdH C C' e tabOP
    (HO Hout) rtP rt (ART).move (ART).den_move hmvE htag hinPP htab hT hctx hfits hvals hsl hks hOr hG hlast hfbC hfbA
    hleafP hleafW hleafCol hcl hcl0 htrP hgate hid hGw hIw hletP hempP hletW hempW hact hislLeaf hCk hHB hHW hrtP htabO
    hoccC hoccO hoccO' hrdC hrdO hrdO' hislP
  have ops := walkOpsL_liftSelRelift xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS (HO Hout) e.2.1.2
    htab vals hfits
    (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
    (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
    (fun xs k => by
      show (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (xs, k)) = _
      rw [cutATokProgram_run, EvenProg.elBaseProgram_run, EvenProg.elTabProgram_run, hctx])
    (fun xs k => by
      show (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (xs, k)) = _
      rw [cutATokProgram_run, EvenProg.elBaseProgram_run, EvenProg.elTabProgram_run, hctx])
    (fun g l τ => (moveRtProgram (LB := LB) T readers hreaders un hun act).run (e, (g, (l, τ))))
    (lensOf (PT)) (CompileProg.lensOf_getD _)
    (fun g l xs => by rw [moveRtProgram_run, hctx])
    (fun a b => (catAP (RT := RT) (H := H)).run (a, b)) (fun xs ys => catAP_run xs ys)
  have so := EvenProg.traceOpsL_of code act IP OP (eraseDecorated P₀) y c ops hone
    (fun f g q v hs => hlay.inP_comp f g q v hs) (fun f g q v hs => hlay.inP_tensor f g q v hs)
    (fun σ => ntok σ.1) (6 * (PT).length + 2) (Ω + 6 * (PT).length + 3)
    (fun a b => (ntok_liftSelTyped_cat T readers hreaders un hun act (PT) (DT) hunlo hS (HC) a b).le)
    (fun g l a => ntok_liftSelReliftTD_move T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual
      hmate hS g l a)
    (fun k a _ => ntok_liftSelTyped_cut T readers hreaders un hun act (PT) (DT) hunlo hS (HC) k a)
    (fun c' y' off ρ a hc' _ => hntok c' y' off ρ a hc')
    (by omega)
    (fun k a _ h => smallToks_liftSelTyped_take T readers hreaders un hun act (PT) (DT) hunlo hS (HC) k a h)
    (fun k a _ h => smallToks_liftSelTyped_drop T readers hreaders un hun act (PT) (DT) hunlo hS (HC) k a h)
    (fun g l a h => smallToks_liftSelReliftTD_move T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo
      hlo hdual hmate hS hJBH g l a h)
    (fun a b ha hb => smallToks_liftSelTyped_cat T readers hreaders un hun act (PT) (DT) hunlo hS (HC) a b ha hb)
    hblkO hblkF
  { K0 := K0
    K1 := K1
    HL := _
    hisl := hisl
    C := C
    C' := C'
    LW := LW
    JB := JB
    Kn := Ω + 6 * (PT).length + 3
    lv := lv
    ops := ops
    so := so
    hfl := hfl
    hCw := hCw
    hew := hew
    hLW := hLW
    hJB := hJB
    hKn := hKn
    hmv₀ := fun l => liftSelRelift_move_one_of_not_stale T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁
      (untypeSel_den_retypeRef xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual) (act_mul_of hτ.act)
      (act_one_of hτ.act hτ.mul) l _ rfl
    hone := hone }

end Run

end SymPlGH.Record.Direct
