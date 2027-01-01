module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleData
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The walk of the data of an entry at a tuple

See Lemmas 14.36 and 14.37, at the lifts of the letters (Lemma 13.25).

The data of an entry at a tuple (`TDEntryTupleData`) give the walk at the relift at the tuple: the walk
at the conditions of the walk at the typed datum (`TDLegWalk.ofTDWalkC`) on the leaf programs of the walk
(`tdLeafRP`, `tdLeafOPKR`, `islandColTD`), with the relifting algebra at the reading of the tuple and the retyping
handle of the output handle at the lifts of the nodes (`TDEntryTupleData.walk`). It is the walk of the facts of the
entry at the tuple (`TDEntryTupleData.tuple`).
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

section Walk

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders]
  {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (xl : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {Am : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T Am act readers hreaders τ)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a)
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
  (rtP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))))
  (tabOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a)) (rail : Letter → Bool)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt lo₀ hd₀ rail table₀).letterOf x).val)
  (code : RT.Perms ↪ Fin d) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (stripL : ℕ → Bool) (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry)
  (letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a))
  (WL : WordLines M) (Aw : H → Matrix RT.Reg RT.Reg L.K)
  (closeL localL leafL : ℕ → Bool)
  (KT Cw ew : ℕ) (c₀ : Fin M.blocks) (hrL : ∀ a, readers a ≤ d)
  (wsOf : I → WordProgram) (cOf : I → CExpr R₀.signature)
  (x : I) (ys : List (Fin d)) {E : OExpr R₀.signature [] []} {ps : List ℕ} (z : Fin ps.length → Fin d)
  (rec : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E → L.K)

set_option quotPrecheck false
set_option hygiene false

without_info_trees
/-- The expansion of the route, with unread rail caps. -/
local notation "XR" => datumExpansionAt lo₀ hd₀ rail table₀
without_info_trees
/-- The word program of the environment. -/
local notation "WS" => eraseDecorated P₀
without_info_trees
local notation "PT" => typedDecoProgram T xl tl P₁
without_info_trees
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
without_info_trees
local notation "ART" => liftSelReliftTD xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
without_info_trees
local notation "HC" => refCons_typed T un xl tl P₁ (DT) hmate hdual
  (hlo : ∀ x l, (DT).lo (tl x l) = T.lo l (xl x)) hunlo
without_info_trees
local notation "HO" => rtOut xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
without_info_trees
/-- Retyping keeps the untyped selected words at the typed program. -/
local notation "RTD" => untypeSel_den_retypeRef xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual
without_info_trees
/-- The typed terms of the typed decorated program. -/
local notation "AL" => liftSelTyped T readers hreaders un hun act (PT) (DT) hunlo hS (HC)
without_info_trees
/-- The typed terms with the move of the relifting algebra. -/
local notation "AM" => LiftSelAlg.withMove (AL) (ART).move (ART).den_move
without_info_trees
local notation "EL" => WEnvL Tb Gl R₀ H d
without_info_trees
local notation "INP" => EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)
without_info_trees
local notation "IP" => EvenProg.inPC T (XR) (WS)
without_info_trees
local notation "OP" => EvenProg.outPC T (XR) (WS)
without_info_trees
/-- The coupon outputs at the lifts read from the coupon outputs of the typed datum. -/
local notation "OUTL" => couponOutLOf T readers hreaders un hun Im couponOut
without_info_trees
/-- The output handle of the walk at the lifts of the nodes at the typed program of `P₁`. -/
local notation "HR" => tdHoutLR laws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀ (WS)
  couponOut cl tr trLabel hr (OUTL) code xl P₁ stripL Or Ir
without_info_trees
/-- The condition at the nodes outside the island cores: `Qn`, no strip coupons, the table entries transports. -/
local notation "QT" => fun (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) =>
  Qn s y off ρ ∧ isStripT stripL trLabel s = false ∧ TDLeafOK trLabel s
without_info_trees
/-- The condition of the walk at the typed datum at the blocks. -/
local notation "TDW" => TDWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (WS) (OP)
  carriesC isIslandC (QT) Qb Qo
without_info_trees
/-- The inputs of the read caps and the transports at their oracle words. -/
local notation "INW" => InputW T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (IP) Or Ir trLabel
without_info_trees
/-- The condition of the walk at the blocks: `TDWalkC` with the inputs at their oracle words. -/
local notation "CC" => fun (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (t : H)
  (σ : (ART).Sel) => (TDW) s y off ρ h t σ ∧ (INW) s y off ρ h t σ
without_info_trees
/-- The condition of the walk along the outputs of the island cores. -/
local notation "CC'" => TDWalkC' T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (WS) (OP) Qo
without_info_trees
/-- The consistent labellings at the lifts. -/
local notation "CONS" => fun (ρ : H) {_u _v : List (Fin R₀.letters)}
  (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature _u _v) ℓ =>
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ e ℓ
without_info_trees
/-- The line words at the lifts: the letters of the port words are lines at every lift. -/
local notation "LINE" => fun (_ : H) {u v : List (Fin R₀.letters)}
  (_ : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v) =>
    (∀ a ∈ u, ∀ l, M.isLine (T.lo l a)) ∧ ∀ a ∈ v, ∀ l, M.isLine (T.lo l a)
without_info_trees
/-- The selected parts kept at the lifts. -/
local notation "KEEPS" => fun (_ : H) {_u _v : List (Fin R₀.letters)}
  (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature _u _v) => T.KeepsSelL readers hreaders (OUTL) laws mat Aw act e
without_info_trees
/-- The full rows at the lifts, the rows of the walk. -/
local notation "ROWL" => fun ρ {_u _v} e ℓ h s tu tv eu ev c =>
  WL.fullRowOfL T readers hreaders mat Aw hsize ρ e ℓ h s tu tv eu ev c
without_info_trees
/-- The handle of the occurrences of the route. -/
local notation "OCCH" => routeOccH Tb R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) (OUTL) (ROWL)
  (routeOccOK M T readers hreaders (OUTL) mat Aw act) hrep code
without_info_trees
/-- The hook of the island cores of the route at the lifts. -/
local notation "IHL" => routeIHL Tb T readers hreaders act code (IP) (OP) (WS) (AM) Pi Ri closeL localL stripL LH SH PH
without_info_trees
/-- The handle of the readers of the route. -/
local notation "RDH" => routeRdH Tb R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) couponOut carries leaf
  Im (OUTL) (ROWL) (routeOccROK M T readers mat Aw act) hrepR code

/-- **The walk of the data of an entry at a tuple** (Lemmas 13.25, 14.36 and 14.37): the walk at the
relift at the conditions of the walk at the typed datum (`TDLegWalk.ofTDWalkC`), with the relifting algebra at the
reading of the tuple and the retyping handle of the output handle at the lifts of the nodes. -/
def TDEntryTupleData.walk
    (Dt : TDEntryTupleData
    Tb LB Gl R₀ H d T readers hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP
      capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP
      islandTokProgram carriesC eI envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut
      cl tr hr stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL
      KT Cw ew hrL wsOf cOf x ys) :
    TDLegWalk Tb LB Gl R₀ H d T readers hreaders un hun act
      (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act (INP) leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀
        WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers
          hreaders un hun act))
      (tdLeafOPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel occTP mI rdOP (rtAToksProgram T readers hreaders un
        hun act) rtP tabOP)
      (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi (INP) islP (moveRtProgram T readers hreaders un
        hun act)) islandTokProgram carriesC (XR) code
      (moveRtProgram T readers hreaders un hun act)
      (fun _ : Unit => liftSelReliftTD xl tl loT hτ Dt.P₁ Dt.D₀ un hcount Dt.vz Dt.κ hun hunlo hlo hdual hmate hS)
      (fun _ σ => σ.1) Cw ew ys Dt.c Dt.P₀ () (fun _ => rtOut xl tl loT hτ Dt.P₁ Dt.D₀ un hcount Dt.vz Dt.κ hun hunlo
      hlo hdual hmate hS (tdHoutLR laws T readers hreaders un hun act (typedDecoProgram T xl tl Dt.P₁) (tdReading
      Dt.D₀ loT un hcount Dt.vz Dt.P₁ act Dt.κ) hunlo hS (refCons_typed T un xl tl Dt.P₁ (tdReading Dt.D₀ loT un
      hcount Dt.vz Dt.P₁ act Dt.κ) hmate hdual (hlo : ∀ x l, (tdReading Dt.D₀ loT un hcount Dt.vz Dt.P₁ act Dt.κ).lo
      (tl x l) = T.lo l (xl x)) hunlo) Im lo₀ table₀ (eraseDecorated Dt.P₀) couponOut cl tr trLabel hr (OUTL) code xl
      Dt.P₁ stripL Dt.Or Dt.Ir)) Dt.isIslandC Dt.e :=
  TDLegWalk.ofTDWalkC (KT := KT) (Cw := Cw) (ew := ew) (y := ys) (c := Dt.c) (b := Dt.b)
      (e := Dt.e) (he := Dt.he) (lo' := lo') (hd' := hd') (hF' := hF') (lo := Dt.lo) (tp := Dt.tp) (tin := Dt.tin)
      (tout := Dt.tout) (K := Dt.K) (isIslandC := Dt.isIslandC) (hisl := Dt.hisl) (Q := Dt.Qn) (Qb := Dt.Qb)
      (Qo := Dt.Qo) (TL := Dt.TL) (hinP := Dt.hinP) (hC0 := Dt.hC0)
      (couponLettersL := Dt.couponLettersL) (couponLetters := couponLetters) (hX := Dt.hX) (hLWout := Dt.hLWout)
      (hLWls := Dt.hLWls) (hLWtab := Dt.hLWtab) (hLWstrip := Dt.hLWstrip)
      (tabOP := tabOP) (rtP := rtP) (rt := Dt.rt) (htab := Dt.htab)
      (hT := Dt.hT) (hctx := Dt.hctx) (hfits := Dt.hfits) (hvals := Dt.hvals) (hsl := Dt.hsl) (hks := Dt.hks)
      (hOr := Dt.hOr) (hG := Dt.hG) (hlast := Dt.hlast) (hfbC := Dt.hfbC) (hfbA := Dt.hfbA) (hleafP := Dt.hleafP)
      (hleafW := Dt.hleafW) (hleafCol := Dt.hleafCol) (hcl := Dt.hcl) (hcl0 := Dt.hcl0) (htrP := Dt.htrP)
      (hgate := Dt.hgate) (hid := Dt.hid) (hGw := Dt.hGw) (hIw := Dt.hIw) (hletP := Dt.hletP) (hempP := Dt.hempP)
      (hletW := Dt.hletW) (hempW := Dt.hempW) (hact := Dt.hact) (hislLeaf := Dt.hislLeaf) (hHoutW := Dt.hHoutW)
      (hrtP := Dt.hrtP) (htabO := Dt.htabO) (hoccC := Dt.hoccC) (hoccO := Dt.hoccO) (hoccO' := Dt.hoccO')
      (hrdC := Dt.hrdC) (hrdO := Dt.hrdO) (hrdO' := Dt.hrdO') (hislP := Dt.hislP) (hCw := Dt.hCw) (hew := Dt.hew)
      (hturns := Dt.hturns) (P₀ := Dt.P₀) (P₁ := Dt.P₁) (D₀ := Dt.D₀) (vz := Dt.vz) (κ := Dt.κ)
      (Or := Dt.Or) (Ir := Dt.Ir) (vals := Dt.vals)
      (Ks := Dt.Ks) (letterH := Dt.letterH) (letE := letE) (emptyE := emptyE) (leafCol := leafCol) (gateE := gateE)
      (idE := idE) (carries := carries) (leaf := leaf) ..

end Walk

end SymPlGH.Record.Direct
