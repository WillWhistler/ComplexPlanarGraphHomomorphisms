module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOpen
public import SymPlGH.Paper.Section14RecordPlusEntryPrivHPTupleData

/-!
# The premises of the data of an entry at a tuple, the probe hypotheses read at an auxiliary coupon matrix

Lemma 14.37. As `RouteEntryTupleOpen`, with one premise `HPA` in place of the hypotheses of the probe evaluator at the
lifts and the top labels of its leaves (`RouteEntryTupleOpenA`); its data are `TDEntryTupleDataA`
(`RouteEntryTupleOpenA.data`).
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

section Data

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

/-- **The premises of the data of an entry at a tuple, the probe hypotheses at an auxiliary coupon matrix**
(Lemma 14.37): the premises of `RouteEntryTupleOpen`, with `HPA` in place of the hypotheses of the probe evaluator at
the lifts and the top labels of its leaves. -/
def RouteEntryTupleOpenA
    (P₀ : DecoProgram)
    (P₁ : DecoProgram)
    (D₀ : DecoReading R₀)
    (vz : ℕ → RT.Perms)
    (κ : ℕ → H)
    (Or : ℕ → DecoSel RT RT.Perms)
    (Ir : ℕ → DecoSel RT RT.Perms)
    (Qn : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop)
    (Qb : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop)
    (Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop)
    (letterH : Letter → RT.Perms → (decoAlg (PT) (DT)).Sel → Fin M.blocks → Tb.Entry)
    (vals : List RT.Perms)
    (Ks : ℕ)
    (c : CExpr R₀.signature)
    (b : EvenProg.TDBase Tb Gl)
    (henv : envInP.run (x, ys) = (((c, P₀), ys), b))
    (hy : ys.length ≤ nVars c)
    (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T (XR) letterP letter_run code act code₀).run (((c, P₀), ys), b) = e)
    (hexp : CExpr.expandVars (XR) (WS) c = CExpr.expandVars (XR) (wsOf x) (cOf x))
    (isIslandC : CExpr R₀.signature → Bool)
    (hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H) (tu : List (Σ a : Fin
      R₀.letters, Fin (readers a))) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k) (ev :
      (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h tu).map Sigma.fst
      = R₀.signature.output k), routeOccOK M T readers hreaders (OUTL) mat Aw act k g ρ h s tu → ∃ x : Tb.Entry,
      Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g
      h s tu (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h tu) eu ev
      col))
    (hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k) (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv)) (ρ : H)
      (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k) (ev : (T.outSelL readers
      hreaders (OUTL) ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls), routeOccROK M T readers mat Aw act k ls hv ℓ
      ρ tu → ∃ x : Tb.Entry, Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ (occReadExpr k ls hv) ℓ
      1 1 tu (T.outSelL readers hreaders (OUTL) ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hbankT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v) (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT) (eu :
      su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks), RT.ConsistentNode laws e ℓ → KeepsSel laws couponOut e
      → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (WL.fullRowOf hsize e ℓ h su sv
      eu ev c))
    (hleafT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v) (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT) (eu :
      su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks), e.IsLeaf carries → RT.ConsistentNode laws e ℓ →
      LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) → Tb.Represents (leaf e ℓ h su c) (WL.fullRowOf
      hsize e ℓ h su sv eu ev c))
    (hHO : TypedHandleRepOn laws T Im lo₀ hd₀ table₀ (WS) (PT) (DT) Tb couponOut hr code WL Or (fun c ρ off =>
      IsWordNode c ∧ ∃ y h s σ, (CC) c y off ρ h s σ) (fun c ρ off g τ => IsWordNode c ∧ ∃ y h s σ, (CC) c y off ρ h s
      σ ∧ g = 1 ∧ τ = ((ART).move h (permLift ((IP) c) ρ) σ).1) (memoHOS laws T Im lo₀ table₀ (WS) lo' hd' hF' (PT)
      (DT) Tb couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir))
    (ML : MultLines M hsize)
    (tableP : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
    (Qr : CExpr R₀.signature → (decoAlg (PT) (DT)).Sel → Prop)
    (Pi : ProbeTables M hsize Λ val)
    (Ri : ReadTables Pi Tb)
    (KP : ℕ)
    (LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pi.LEntry)
    (SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ → H →
      RT.Perms → H → (AM).Sel → Fin M.blocks → (Fin M.blocks → Pi.Entry) → Pi.Entry)
    (PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AM).Sel → Fin M.blocks → Pi.Entry)
    (HPA : ∃ matP :
        ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K,
      (ProbeHypsL code hr hrL (OP) (WS) (turnCoords (datumExpansionAt lo₀ hd₀ rail tableP) (letterCupOf lo₀ hd₀)
      (WS)) (decoAlg (PT) (DT)) T.σ (AM) Pi (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) LH SH PH
      (datumExpansionAt lo₀ hd₀ rail tableP) Or Qr KP (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ
      (T.passage laws) matP Aw act readers ρ e ℓ) (T.outSelL readers hreaders (OUTL)) (fun w l => T.word w l) (fun tw l
      => T.selWord readers hreaders tw l) (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws matP Aw readers
      hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s) (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord
      readers hreaders tv _ ev) c) (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws matP Aw readers hreaders
      (leftLift T.σ u ρ * s) ρ e ℓ h s))) ∧
      (∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps :
      List ℕ}, CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) → ∀ (ρ : H) (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2), RT.LiftConsistentNode laws T.dim T.σ
      (T.passage laws) matP Aw act readers ρ E.2.2 ℓ → SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1) ∧
      ∀ c' : CExpr R₀.signature, RouteWalkNode carriesC isIslandC c c' →
        IsEvalLeaf carriesC isIslandC c' → isIslandC c' = true →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (XR) (WS) c' = some (E, ps) →
          Bend.CouponsIn (fun k => matP k = mat k) E.2.2)
    (hinPP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars
      (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) → (IP) c = wordPerm T.σ E.1)
    (houtPP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars
      (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) → (OP) c = wordPerm T.σ E.2.1)
    (hK : 1 ≤ KP)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hreadT : ∀ (x : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (c' : Fin M.blocks) (r : Fin Pi.n), InLines Tb.rep
      (M.readRow hsize [x] rfl c' (Pi.rep r)))
    (hmate₀ : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hA : TwistLaws RT Aw act)
    (hTw : TwistsLetters Aw T laws)
    (hR : TwistsReaders Aw T readers hreaders)
    (hact : ∀ g, act 1 g = g)
    (hlet : ∀ (l : H) (g : RT.Perms) (s : H) (x : Σ a : Fin R₀.letters, Fin (readers a)) (c : Fin M.blocks), (∀ l' :
      H, M.isLine (T.lo l' x.1)) → Tb.Represents (letE l g s x c) (WL.idRowL T readers hreaders R₀.signature mat Aw
      hsize l g s [x] c))
    (hemp : ∀ (l : H) (g : RT.Perms) (s : H) (c : Fin M.blocks), Tb.Represents (emptyE l g s c) (WL.idRowL T readers
      hreaders R₀.signature mat Aw hsize l g s [] c))
    (hinI : ∀ (l : H) (g : RT.Perms) (s : H) (tu : TSel readers) (c : Fin M.blocks), (∀ (l' : H), ∀ a ∈ tu.letters,
      M.isLine (T.lo l' a)) → InLines Tb.rep (WL.idRowL T readers hreaders R₀.signature mat Aw hsize l g s tu c))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (XR) (WS) c
      = some (E, ps) → (IP) c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (XR) (WS)
      c = some (E, ps) → (OP) c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List
      ℕ}, CExpr.expandVars (XR) (WS) c = some (E, ps) → ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels
      RT.Perms readers E.2.2), RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ →
      SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    (hcf : ∀ c', RouteWalkNode carriesC isIslandC c c' → IsEvalLeaf carriesC isIslandC c' → CoreFactsL (XR) (WS)
      isIslandC closeL localL stripL leafL c')
    (hbrP : c.TablesAll (fun l s t => tableP l (portWordAt (WS) s) (portWordAt (WS) t) = table₀ l (portWordAt (WS) s)
      (portWordAt (WS) t)))
    (lo : ℕ → Letter → Fin RT.letters)
    (tp : Letter → ℕ → Fin RT.signature.coupons)
    (tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M])
    (tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x])
    (K : ℕ)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (TL : TDWalkLaws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (eraseDecorated P₀) (IP)
      (OP) (HO (HR)) (QT) Qo)
    (hout : ∀ (c : CExpr R₀.signature), IsLeafC c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) → ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms
      readers E.2.2) (y : List (Fin d)) (off : ℕ), RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act
      readers ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y → OracleFits (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS))
      (decoAlg (PT) (DT)) Or Qr c off → Agrees code hrL E.2.2 ℓ (wordCoords (WS) (XR) (turnCoords (XR) (letterCupOf
      lo₀ hd₀) (WS)) c) (oracleTurns hr (decoAlg (PT) (DT)) Or c off) → ∀ (σ : (AL).Sel) (tu : List (Σ a : Fin
      R₀.letters, Fin (readers a))), (AL).den σ = tu → tu.map Sigma.fst = E.1 → (fun s y off ρ σ => TDOutOK T readers
      hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (WS) (OP) (QT) Qo s y off ρ σ) c y off ρ σ →
      (AL).den ((HO (HR)) c y off ρ σ) = T.outSelL readers hreaders (OUTL) ρ E.2.2 ℓ tu)
    (hC0 : TDWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (eraseDecorated P₀) (OP)
      carriesC isIslandC (QT) Qb Qo c ys 0 1 1 1 ((ART).lit []))
    (couponLettersL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k → TSel.letters ((OUTL) ρ k g
      tu) = R₀.signature.output k)
    (hX : (XR).letterOf = lo₀)
    (hLWout : ∀ k, (R₀.signature.output k).length ≤ tdCapLWK Tb LB Gl R₀ H d KT e)
    (hLWtab : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = false → ∀ e', table₀ l
      (portWordAt (eraseDecorated P₀) a) (portWordAt (eraseDecorated P₀) b) = some e' → (portWordAt (eraseDecorated
      P₀) b).length ≤ tdCapLWK Tb LB Gl R₀ H d KT e)
    (hLWstrip : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = true → ∀ off (ρ : H)
      (τ : (ART).Sel), (CC') (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → ∀
      e', table₀ l (portWordAt (eraseDecorated P₀) a) (portWordAt (eraseDecorated P₀) b) = some e' → ∃ x y', Or off =
      .cat x y' ∧ (portWordAt (eraseDecorated P₀) b).length ≤ DecoSel.len (PT) x + DecoSel.len (PT) y' + tdCapLWK Tb
      LB Gl R₀ H d KT e)
    (htab : TabReads T un (PT) (DT) e.2.1.2)
    (hT : EvenProg.BaseTabsS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout (PT) (DT) (letterCupOf
      lo' hd') (letterCapOf lo' hd') hF' Tb couponOut carries leaf letterH lo cl tr tp tin tout Or Ir Gl K e.2.2)
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals))
    (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (hvals : ∀ k, (DT).decoVal k = vals.getD k 1)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks (DT) ((PT).word j))
    (hks : 1 ≤ Ks)
    (hOr : ∀ off, NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl)
    (hlast : ∀ x, x < (PT).length → ∀ b, lastCur (pw (eraseDecorated (PT)) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, EvenProg.Late (PT) j → cupFbP.run (pw (eraseDecorated (PT)) j b, h, DecoSel.den (PT) (DT)
      (cupSel (j, b) g), col) = readCupL lo' (letterCupOf lo' hd') (decoAlg (typedDecoProgram T xl tl P₁) (tdReading
      D₀ loT un hcount vz P₁ act κ)) Tb couponOut carries leaf letterH (pw (eraseDecorated (PT)) j b) h (cupSel (j, b)
      g) col)
    (hfbA : ∀ j b g h col, EvenProg.Late (PT) j → capFbP.run (pw (eraseDecorated (PT)) j b, h, DecoSel.den (PT) (DT)
      (capSel (j, b) (h⁻¹ * g)), DecoSel.den (PT) (DT) (capSel (j, b) g), col) = capFallback lo' (letterCapOf lo' hd')
      hF' (decoAlg (typedDecoProgram T xl tl P₁) (tdReading D₀ loT un hcount vz P₁ act κ)) Tb couponOut carries leaf
      (pw (eraseDecorated (PT)) j b) h (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 :
      RT.Perms) h s col)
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
    (hislLeaf : ∀ s : CExpr R₀.signature, IsLeafC s → isIslandC s = false)
    (hrtP : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) → ∀ off (ρ t
      : H) (τ : (ART).Sel), (CC') s (EvenProg.yseg ys v s) off ρ τ → rtP.run (e, (5, EvenProg.rootAt q s, v, off, (ρ,
      1, t), encTyped T un e.2.1.2 τ.1)) = (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 ((fun
      _ ρ τ => rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ) s ρ τ).1)))
    (hislP : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off (ρ : H) (τ :
      (ART).Sel), islP.run (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 τ.1),
      encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.comp f g) (EvenProg.yseg ys v
      (.comp f g)) off ρ τ).1)) = fun col => (IHL) (.comp f g) (EvenProg.yseg ys v (.comp f g)) off ρ τ (outOL code
      act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.comp f g) (EvenProg.yseg ys v (.comp f g)) off ρ τ) col)
    (hCw : Cw = walkFoldCL RT Tb LB H (tdCapK0 RT R₀) (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un
      hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP
      (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers hreaders un hun act))) (EvenProg.progOutE (tdLeafRP
      Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI
      trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers hreaders
      un hun act))) (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP
      islP (moveRtProgram T readers hreaders un hun act))) (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders
      un hun act letProgram emptyP LKi INP islP (moveRtProgram T readers hreaders un hun act))) * (tdCapK1R RT H + KT + 1 + 1) ^
      walkFoldEL RT Tb LB H (tdCapK0 RT R₀) (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act
      INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram
      T readers hreaders un hun act) (rtAToksProgram T readers hreaders un hun act))) (EvenProg.progOutE (tdLeafRP Tb LB Gl
      R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram
      emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers hreaders un hun act)))
      (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T
      readers hreaders un hun act))) (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram
      emptyP LKi INP islP (moveRtProgram T readers hreaders un hun act))))
    (hew : ew = walkFoldEL RT Tb LB H (tdCapK0 RT R₀) (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un
      hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP
      (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers hreaders un hun act))) (EvenProg.progOutE (tdLeafRP
      Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI
      trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers hreaders
      un hun act))) (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP
      islP (moveRtProgram T readers hreaders un hun act))) (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders
      un hun act letProgram emptyP LKi INP islP (moveRtProgram T readers hreaders un hun act))))
    (hturns : ∀ off, ∃ o, EvenProg.otAt e.2.2.2.2.1 o = (Or off).tokens)
    (hturnsE : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens)
    (hbank : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (XR) (WS)
      c = some (E, ps) → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H) (σ : (ART).Sel), FlowLI code
      act (IP) (OP) (WS) (ART) (HO (HR)) carriesC isIslandC (XR) (LINE) (KEEPS) (CC) (CC') T.σ c y off ρ h s σ → ∀ (ℓ
      : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2) (tu tv : List (Σ a : Fin R₀.letters, Fin
      (readers a))) (eu : tu.map Sigma.fst = E.1) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ → T.KeepsSelL readers
      hreaders (OUTL) laws mat Aw act E.2.2 → tv = T.outSelL readers hreaders (OUTL) ρ E.2.2 ℓ (T.moveSel readers
      hreaders h (leftLift T.σ E.1 ρ) tu) → InLines Tb.rep (WL.fullRowOfL T readers hreaders mat Aw hsize ρ E.2.2 ℓ h
      s tu tv eu ev col))
    (hCwB : ∀ c y off ρ h s σ, IsWordNode c → (CC) c y off ρ h s σ → WordBlockFacts M T (XR) (WS) lo₀ hd₀ table₀ (fun
      c ρ off => IsWordNode c ∧ ∃ y h s σ, (CC) c y off ρ h s σ) c ρ off)
    (ho : CExpr.OccReadOI carriesC isIslandC c)
    (hocc : occTP = routeOccTP Tb LB R₀ d T readers hreaders (OUTL) (ROWL) (routeOccOK M T readers hreaders (OUTL) mat
      Aw act) hrep code mI)
    (hQn : ∀ s y' off ρ, Qn s y' off ρ → ∃ (E' : Σ u v, OExpr R₀.signature u v) (ps' : List ℕ), CExpr.expandVars (XR)
      (WS) s = some (E', ps'))
    (hQo : ∀ s y' off ρ, Qo s y' off ρ → ∃ (E' : Σ u v, OExpr R₀.signature u v) (ps' : List ℕ), CExpr.expandVars (XR)
      (WS) s = some (E', ps'))
    (hmI : ∀ j, (R₀.signature.input j).length ≤ mI)
    (hrdP : rdP = routeRdP Tb LB Gl R₀ d T readers hreaders un hun couponOut carries leaf Im (OUTL) (ROWL)
      (routeOccROK M T readers mat Aw act) hrepR code (couponArity R₀.signature + 1) (couponArity R₀.signature + 1))
    (hrdOP : rdOP = routeRdOP Tb LB Gl R₀ d T readers hreaders un hun (OUTL) code (couponArity R₀.signature + 1)
      (couponArity R₀.signature + 1))
    (hlay : c.LayersLE (couponArity R₀.signature))
    (hntT : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (τ : (ART).Sel), (CC') (.table l a b)
      (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → l ≠ trLabel)
    (stripLP : Program ℕ Bool NB BB)
    (stripOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) (List (Tok RT × (H
      × H))) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT
      H))
    (kfOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) (List (Tok RT × (H ×
      H))) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT
      H))
    (hstripLP : ∀ l, stripLP.run l = stripL l)
    (htabP : tabOP = (tabOPK Tb LB Gl R₀ d T un clP s₀ trLabel stripLP stripOP kfOP).comp (rtFrProgram Tb LB Gl R₀ d T
      readers hreaders un hun act))
    (hstripOT : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel), (CC')
      (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → stripL l = true →
      stripOP.run (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t), encTyped T un
      e.2.1.2 (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ).1)) = encTyped T un e.2.1.2
      (kfOutST laws T (PT) (DT) Im lo₀ table₀ couponOut l (portWordAt (WS) a) (portWordAt (WS) b) ρ (selTurns hr
      (DecoSel.den (PT) (DT) (Or off))) (Or off) (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ
      τ).1))
    (hkfOT : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel), (CC')
      (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → stripL l = false →
      kfOP.run (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t), encTyped T un
      e.2.1.2 (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ).1)) = encTyped T un e.2.1.2
      (kfOutT laws T Im lo₀ table₀ (PT) (DT) couponOut l (portWordAt (WS) a) (portWordAt (WS) b) ρ (selTurns hr
      (DecoSel.den (PT) (DT) (Or off))) (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ).1)) :
      Type 1 :=
  PUnit

/-- **The data of an entry at a tuple from its premises** (`TDEntryTupleDataA` at the parameters of the premises). -/
def RouteEntryTupleOpenA.data
    {P₀ : DecoProgram}
    {P₁ : DecoProgram}
    {D₀ : DecoReading R₀}
    {vz : ℕ → RT.Perms}
    {κ : ℕ → H}
    {Or : ℕ → DecoSel RT RT.Perms}
    {Ir : ℕ → DecoSel RT RT.Perms}
    {Qn : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop}
    {Qb : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop}
    {Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop}
    {letterH : Letter → RT.Perms → (decoAlg (PT) (DT)).Sel → Fin M.blocks → Tb.Entry}
    {vals : List RT.Perms}
    {Ks : ℕ}
    {c : CExpr R₀.signature}
    {b : EvenProg.TDBase Tb Gl}
    {henv : envInP.run (x, ys) = (((c, P₀), ys), b)}
    {hy : ys.length ≤ nVars c}
    {e : EL}
    {he : (EvenProg.envLP Tb LB Gl T (XR) letterP letter_run code act code₀).run (((c, P₀), ys), b) = e}
    {hexp : CExpr.expandVars (XR) (WS) c = CExpr.expandVars (XR) (wsOf x) (cOf x)}
    {isIslandC : CExpr R₀.signature → Bool}
    {hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H) (tu : List (Σ a : Fin
      R₀.letters, Fin (readers a))) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k) (ev :
      (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h tu).map Sigma.fst
      = R₀.signature.output k), routeOccOK M T readers hreaders (OUTL) mat Aw act k g ρ h s tu → ∃ x : Tb.Entry,
      Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g
      h s tu (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h tu) eu ev
      col)}
    {hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k) (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv)) (ρ : H)
      (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k) (ev : (T.outSelL readers
      hreaders (OUTL) ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls), routeOccROK M T readers mat Aw act k ls hv ℓ
      ρ tu → ∃ x : Tb.Entry, Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ (occReadExpr k ls hv) ℓ
      1 1 tu (T.outSelL readers hreaders (OUTL) ρ (occReadExpr k ls hv) ℓ tu) eu ev col)}
    {couponSel : CouponSelL laws couponOut carries M.isLine}
    {hbankT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v) (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT) (eu :
      su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks), RT.ConsistentNode laws e ℓ → KeepsSel laws couponOut e
      → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (WL.fullRowOf hsize e ℓ h su sv
      eu ev c)}
    {hleafT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v) (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT) (eu :
      su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks), e.IsLeaf carries → RT.ConsistentNode laws e ℓ →
      LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) → Tb.Represents (leaf e ℓ h su c) (WL.fullRowOf
      hsize e ℓ h su sv eu ev c)}
    {hHO : TypedHandleRepOn laws T Im lo₀ hd₀ table₀ (WS) (PT) (DT) Tb couponOut hr code WL Or (fun c ρ off =>
      IsWordNode c ∧ ∃ y h s σ, (CC) c y off ρ h s σ) (fun c ρ off g τ => IsWordNode c ∧ ∃ y h s σ, (CC) c y off ρ h s
      σ ∧ g = 1 ∧ τ = ((ART).move h (permLift ((IP) c) ρ) σ).1) (memoHOS laws T Im lo₀ table₀ (WS) lo' hd' hF' (PT)
      (DT) Tb couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir)}
    {ML : MultLines M hsize}
    {tableP : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))}
    {Qr : CExpr R₀.signature → (decoAlg (PT) (DT)).Sel → Prop}
    {Pi : ProbeTables M hsize Λ val}
    {Ri : ReadTables Pi Tb}
    {KP : ℕ}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pi.LEntry}
    {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ → H →
      RT.Perms → H → (AM).Sel → Fin M.blocks → (Fin M.blocks → Pi.Entry) → Pi.Entry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AM).Sel → Fin M.blocks → Pi.Entry}
    {HPA : ∃ matP :
        ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K,
      (ProbeHypsL code hr hrL (OP) (WS) (turnCoords (datumExpansionAt lo₀ hd₀ rail tableP) (letterCupOf lo₀ hd₀)
      (WS)) (decoAlg (PT) (DT)) T.σ (AM) Pi (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) LH SH PH
      (datumExpansionAt lo₀ hd₀ rail tableP) Or Qr KP (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ
      (T.passage laws) matP Aw act readers ρ e ℓ) (T.outSelL readers hreaders (OUTL)) (fun w l => T.word w l) (fun tw l
      => T.selWord readers hreaders tw l) (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws matP Aw readers
      hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s) (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord
      readers hreaders tv _ ev) c) (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws matP Aw readers hreaders
      (leftLift T.σ u ρ * s) ρ e ℓ h s))) ∧
      (∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps :
      List ℕ}, CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) → ∀ (ρ : H) (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2), RT.LiftConsistentNode laws T.dim T.σ
      (T.passage laws) matP Aw act readers ρ E.2.2 ℓ → SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1) ∧
      ∀ c' : CExpr R₀.signature, RouteWalkNode carriesC isIslandC c c' →
        IsEvalLeaf carriesC isIslandC c' → isIslandC c' = true →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (XR) (WS) c' = some (E, ps) →
          Bend.CouponsIn (fun k => matP k = mat k) E.2.2}
    {hinPP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars
      (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) → (IP) c = wordPerm T.σ E.1}
    {houtPP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars
      (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) → (OP) c = wordPerm T.σ E.2.1}
    {hK : 1 ≤ KP}
    {hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false}
    {hreadT : ∀ (x : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (c' : Fin M.blocks) (r : Fin Pi.n), InLines Tb.rep
      (M.readRow hsize [x] rfl c' (Pi.rep r))}
    {hmate₀ : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹}
    {hA : TwistLaws RT Aw act}
    {hTw : TwistsLetters Aw T laws}
    {hR : TwistsReaders Aw T readers hreaders}
    {hact : ∀ g, act 1 g = g}
    {hlet : ∀ (l : H) (g : RT.Perms) (s : H) (x : Σ a : Fin R₀.letters, Fin (readers a)) (c : Fin M.blocks), (∀ l' :
      H, M.isLine (T.lo l' x.1)) → Tb.Represents (letE l g s x c) (WL.idRowL T readers hreaders R₀.signature mat Aw
      hsize l g s [x] c)}
    {hemp : ∀ (l : H) (g : RT.Perms) (s : H) (c : Fin M.blocks), Tb.Represents (emptyE l g s c) (WL.idRowL T readers
      hreaders R₀.signature mat Aw hsize l g s [] c)}
    {hinI : ∀ (l : H) (g : RT.Perms) (s : H) (tu : TSel readers) (c : Fin M.blocks), (∀ (l' : H), ∀ a ∈ tu.letters,
      M.isLine (T.lo l' a)) → InLines Tb.rep (WL.idRowL T readers hreaders R₀.signature mat Aw hsize l g s tu c)}
    {hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (XR) (WS) c
      = some (E, ps) → (IP) c = wordPerm T.σ E.1}
    {houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (XR) (WS)
      c = some (E, ps) → (OP) c = wordPerm T.σ E.2.1}
    {htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List
      ℕ}, CExpr.expandVars (XR) (WS) c = some (E, ps) → ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels
      RT.Perms readers E.2.2), RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ →
      SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1}
    {hcf : ∀ c', RouteWalkNode carriesC isIslandC c c' → IsEvalLeaf carriesC isIslandC c' → CoreFactsL (XR) (WS)
      isIslandC closeL localL stripL leafL c'}
    {hbrP : c.TablesAll (fun l s t => tableP l (portWordAt (WS) s) (portWordAt (WS) t) = table₀ l (portWordAt (WS) s)
      (portWordAt (WS) t))}
    {lo : ℕ → Letter → Fin RT.letters}
    {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]}
    {K : ℕ}
    {hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s}
    {TL : TDWalkLaws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (eraseDecorated P₀) (IP)
      (OP) (HO (HR)) (QT) Qo}
    {hout : ∀ (c : CExpr R₀.signature), IsLeafC c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) → ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms
      readers E.2.2) (y : List (Fin d)) (off : ℕ), RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act
      readers ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y → OracleFits (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS))
      (decoAlg (PT) (DT)) Or Qr c off → Agrees code hrL E.2.2 ℓ (wordCoords (WS) (XR) (turnCoords (XR) (letterCupOf
      lo₀ hd₀) (WS)) c) (oracleTurns hr (decoAlg (PT) (DT)) Or c off) → ∀ (σ : (AL).Sel) (tu : List (Σ a : Fin
      R₀.letters, Fin (readers a))), (AL).den σ = tu → tu.map Sigma.fst = E.1 → (fun s y off ρ σ => TDOutOK T readers
      hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (WS) (OP) (QT) Qo s y off ρ σ) c y off ρ σ →
      (AL).den ((HO (HR)) c y off ρ σ) = T.outSelL readers hreaders (OUTL) ρ E.2.2 ℓ tu}
    {hC0 : TDWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (eraseDecorated P₀) (OP)
      carriesC isIslandC (QT) Qb Qo c ys 0 1 1 1 ((ART).lit [])}
    {couponLettersL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k → TSel.letters ((OUTL) ρ k g
      tu) = R₀.signature.output k}
    {hX : (XR).letterOf = lo₀}
    {hLWout : ∀ k, (R₀.signature.output k).length ≤ tdCapLWK Tb LB Gl R₀ H d KT e}
    {hLWtab : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = false → ∀ e', table₀ l
      (portWordAt (eraseDecorated P₀) a) (portWordAt (eraseDecorated P₀) b) = some e' → (portWordAt (eraseDecorated
      P₀) b).length ≤ tdCapLWK Tb LB Gl R₀ H d KT e}
    {hLWstrip : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = true → ∀ off (ρ : H)
      (τ : (ART).Sel), (CC') (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → ∀
      e', table₀ l (portWordAt (eraseDecorated P₀) a) (portWordAt (eraseDecorated P₀) b) = some e' → ∃ x y', Or off =
      .cat x y' ∧ (portWordAt (eraseDecorated P₀) b).length ≤ DecoSel.len (PT) x + DecoSel.len (PT) y' + tdCapLWK Tb
      LB Gl R₀ H d KT e}
    {htab : TabReads T un (PT) (DT) e.2.1.2}
    {hT : EvenProg.BaseTabsS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout (PT) (DT) (letterCupOf
      lo' hd') (letterCapOf lo' hd') hF' Tb couponOut carries leaf letterH lo cl tr tp tin tout Or Ir Gl K e.2.2}
    {hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals)}
    {hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT)}
    {hvals : ∀ k, (DT).decoVal k = vals.getD k 1}
    {hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks (DT) ((PT).word j)}
    {hks : 1 ≤ Ks}
    {hOr : ∀ off, NoDupRef (Or off)}
    {hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl}
    {hlast : ∀ x, x < (PT).length → ∀ b, lastCur (pw (eraseDecorated (PT)) x b) ∈ Gl}
    {hfbC : ∀ j b g h col, EvenProg.Late (PT) j → cupFbP.run (pw (eraseDecorated (PT)) j b, h, DecoSel.den (PT) (DT)
      (cupSel (j, b) g), col) = readCupL lo' (letterCupOf lo' hd') (decoAlg (typedDecoProgram T xl tl P₁) (tdReading
      D₀ loT un hcount vz P₁ act κ)) Tb couponOut carries leaf letterH (pw (eraseDecorated (PT)) j b) h (cupSel (j, b)
      g) col}
    {hfbA : ∀ j b g h col, EvenProg.Late (PT) j → capFbP.run (pw (eraseDecorated (PT)) j b, h, DecoSel.den (PT) (DT)
      (capSel (j, b) (h⁻¹ * g)), DecoSel.den (PT) (DT) (capSel (j, b) g), col) = capFallback lo' (letterCapOf lo' hd')
      hF' (decoAlg (typedDecoProgram T xl tl P₁) (tdReading D₀ loT un hcount vz P₁ act κ)) Tb couponOut carries leaf
      (pw (eraseDecorated (PT)) j b) h (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col}
    {hleafP : ∀ h s, leafP.run (h, s) = leafCol h s}
    {hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1)}
    {hleafCol : ∀ h s, leafCol h s = fun col => leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 :
      RT.Perms) h s col}
    {hcl : ∀ N, N ∈ Gl → clP.run N = cl N}
    {hcl0 : clP.run 0 = cl 0}
    {htrP : ∀ a N, trProgram.run (a, N) = tr a N}
    {hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h}
    {hid : ∀ s t c, idEP.run (s, t, c) = idE s t c}
    {hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG}
    {hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI}
    {hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x}
    {hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s}
    {hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LKi}
    {hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LKi}
    {hislLeaf : ∀ s : CExpr R₀.signature, IsLeafC s → isIslandC s = false}
    {hrtP : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) → ∀ off (ρ t
      : H) (τ : (ART).Sel), (CC') s (EvenProg.yseg ys v s) off ρ τ → rtP.run (e, (5, EvenProg.rootAt q s, v, off, (ρ,
      1, t), encTyped T un e.2.1.2 τ.1)) = (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 ((fun
      _ ρ τ => rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ) s ρ τ).1))}
    {hislP : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off (ρ : H) (τ :
      (ART).Sel), islP.run (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 τ.1),
      encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.comp f g) (EvenProg.yseg ys v
      (.comp f g)) off ρ τ).1)) = fun col => (IHL) (.comp f g) (EvenProg.yseg ys v (.comp f g)) off ρ τ (outOL code
      act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.comp f g) (EvenProg.yseg ys v (.comp f g)) off ρ τ) col}
    {hCw : Cw = walkFoldCL RT Tb LB H (tdCapK0 RT R₀) (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un
      hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP
      (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers hreaders un hun act))) (EvenProg.progOutE (tdLeafRP
      Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI
      trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers hreaders
      un hun act))) (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP
      islP (moveRtProgram T readers hreaders un hun act))) (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders
      un hun act letProgram emptyP LKi INP islP (moveRtProgram T readers hreaders un hun act))) * (tdCapK1R RT H + KT + 1 + 1) ^
      walkFoldEL RT Tb LB H (tdCapK0 RT R₀) (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act
      INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram
      T readers hreaders un hun act) (rtAToksProgram T readers hreaders un hun act))) (EvenProg.progOutE (tdLeafRP Tb LB Gl
      R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram
      emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers hreaders un hun act)))
      (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP islP (moveRtProgram T
      readers hreaders un hun act))) (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram
      emptyP LKi INP islP (moveRtProgram T readers hreaders un hun act)))}
    {hew : ew = walkFoldEL RT Tb LB H (tdCapK0 RT R₀) (EvenProg.progOutC (tdLeafRP Tb LB Gl R₀ d T readers hreaders un
      hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP
      (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers hreaders un hun act))) (EvenProg.progOutE (tdLeafRP
      Tb LB Gl R₀ d T readers hreaders un hun act INP leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI
      trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers hreaders
      un hun act))) (EvenProg.progOutC (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi INP
      islP (moveRtProgram T readers hreaders un hun act))) (EvenProg.progOutE (islandColTD Tb LB Gl R₀ d T readers hreaders
      un hun act letProgram emptyP LKi INP islP (moveRtProgram T readers hreaders un hun act)))}
    {hturns : ∀ off, ∃ o, EvenProg.otAt e.2.2.2.2.1 o = (Or off).tokens}
    {hturnsE : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens}
    {hbank : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (XR) (WS)
      c = some (E, ps) → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H) (σ : (ART).Sel), FlowLI code
      act (IP) (OP) (WS) (ART) (HO (HR)) carriesC isIslandC (XR) (LINE) (KEEPS) (CC) (CC') T.σ c y off ρ h s σ → ∀ (ℓ
      : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2) (tu tv : List (Σ a : Fin R₀.letters, Fin
      (readers a))) (eu : tu.map Sigma.fst = E.1) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ → T.KeepsSelL readers
      hreaders (OUTL) laws mat Aw act E.2.2 → tv = T.outSelL readers hreaders (OUTL) ρ E.2.2 ℓ (T.moveSel readers
      hreaders h (leftLift T.σ E.1 ρ) tu) → InLines Tb.rep (WL.fullRowOfL T readers hreaders mat Aw hsize ρ E.2.2 ℓ h
      s tu tv eu ev col)}
    {hCwB : ∀ c y off ρ h s σ, IsWordNode c → (CC) c y off ρ h s σ → WordBlockFacts M T (XR) (WS) lo₀ hd₀ table₀ (fun
      c ρ off => IsWordNode c ∧ ∃ y h s σ, (CC) c y off ρ h s σ) c ρ off}
    {ho : CExpr.OccReadOI carriesC isIslandC c}
    {hocc : occTP = routeOccTP Tb LB R₀ d T readers hreaders (OUTL) (ROWL) (routeOccOK M T readers hreaders (OUTL) mat
      Aw act) hrep code mI}
    {hQn : ∀ s y' off ρ, Qn s y' off ρ → ∃ (E' : Σ u v, OExpr R₀.signature u v) (ps' : List ℕ), CExpr.expandVars (XR)
      (WS) s = some (E', ps')}
    {hQo : ∀ s y' off ρ, Qo s y' off ρ → ∃ (E' : Σ u v, OExpr R₀.signature u v) (ps' : List ℕ), CExpr.expandVars (XR)
      (WS) s = some (E', ps')}
    {hmI : ∀ j, (R₀.signature.input j).length ≤ mI}
    {hrdP : rdP = routeRdP Tb LB Gl R₀ d T readers hreaders un hun couponOut carries leaf Im (OUTL) (ROWL)
      (routeOccROK M T readers mat Aw act) hrepR code (couponArity R₀.signature + 1) (couponArity R₀.signature + 1)}
    {hrdOP : rdOP = routeRdOP Tb LB Gl R₀ d T readers hreaders un hun (OUTL) code (couponArity R₀.signature + 1)
      (couponArity R₀.signature + 1)}
    {hlay : c.LayersLE (couponArity R₀.signature)}
    {hntT : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (τ : (ART).Sel), (CC') (.table l a b)
      (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → l ≠ trLabel}
    {stripLP : Program ℕ Bool NB BB}
    {stripOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) (List (Tok RT × (H
      × H))) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT
      H)}
    {kfOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) (List (Tok RT × (H ×
      H))) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT
      H)}
    {hstripLP : ∀ l, stripLP.run l = stripL l}
    {htabP : tabOP = (tabOPK Tb LB Gl R₀ d T un clP s₀ trLabel stripLP stripOP kfOP).comp (rtFrProgram Tb LB Gl R₀ d T
      readers hreaders un hun act)}
    {hstripOT : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel), (CC')
      (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → stripL l = true →
      stripOP.run (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t), encTyped T un
      e.2.1.2 (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ).1)) = encTyped T un e.2.1.2
      (kfOutST laws T (PT) (DT) Im lo₀ table₀ couponOut l (portWordAt (WS) a) (portWordAt (WS) b) ρ (selTurns hr
      (DecoSel.den (PT) (DT) (Or off))) (Or off) (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ
      τ).1)}
    {hkfOT : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel), (CC')
      (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → stripL l = false →
      kfOP.run (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t), encTyped T un
      e.2.1.2 (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ).1)) = encTyped T un e.2.1.2
      (kfOutT laws T Im lo₀ table₀ (PT) (DT) couponOut l (portWordAt (WS) a) (portWordAt (WS) b) ρ (selTurns hr
      (DecoSel.den (PT) (DT) (Or off))) (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ).1)}
    (O : RouteEntryTupleOpenA Tb LB Gl R₀ H d T readers hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate
      hS leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP
      tabOP islandTokProgram carriesC eI envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut cl tr hr
      stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL KT Cw ew hrL wsOf cOf x
      ys P₀ P₁ D₀ vz κ Or Ir Qn Qb Qo letterH vals Ks c b henv hy e he hexp isIslandC hrep hrepR couponSel hbankT hleafT
        hHO ML
      tableP Qr Pi Ri KP LH SH PH HPA hinPP houtPP hK hdisj hreadT hmate₀ hA hTw hR hact hlet hemp hinI hinP
      houtP htop hcf hbrP lo tp tin tout K hisl TL hout hC0 couponLettersL hX hLWout hLWtab hLWstrip htab hT
      hctx hfits hvals hsl hks hOr hG hlast hfbC hfbA hleafP hleafW hleafCol hcl hcl0 htrP hgate hid hGw hIw hletP
      hempP hletW hempW hislLeaf hrtP hislP hCw hew hturns hturnsE hbank hCwB ho hocc hQn hQo hmI hrdP hrdOP hlay hntT
      stripLP stripOP kfOP hstripLP htabP hstripOT hkfOT) :
    TDEntryTupleDataA Tb LB Gl R₀ H d T readers hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP
      LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP
      islandTokProgram carriesC eI envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut cl tr hr stripL
      carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL KT Cw ew hrL wsOf cOf x ys
      where
  P₀ := P₀
  P₁ := P₁
  D₀ := D₀
  vz := vz
  κ := κ
  Or := Or
  Ir := Ir
  Qw := fun c ρ off => IsWordNode c ∧ ∃ y h s σ, (CC) c y off ρ h s σ
  letterH := letterH
  vals := vals
  Ks := Ks
  c := c
  b := b
  henv := henv
  hy := hy
  e := e
  he := he
  hexp := hexp
  isIslandC := isIslandC
  CwH := fun c ρ off g τ => IsWordNode c ∧ ∃ y h s σ, (CC) c y off ρ h s σ ∧ g = 1 ∧ τ = ((ART).move h (permLift ((IP)
    c) ρ) σ).1
  hrep := hrep
  hrepR := hrepR
  couponSel := couponSel
  hbankT := hbankT
  hleafT := hleafT
  hHO := hHO
  ML := ML
  tableP := tableP
  Qr := Qr
  Pi := Pi
  Ri := Ri
  KP := KP
  LH := LH
  SH := SH
  PH := PH
  HPA := HPA
  hinPP := hinPP
  houtPP := houtPP
  hK := hK
  hdisj := hdisj
  hreadT := hreadT
  hmate₀ := hmate₀
  hA := hA
  hTw := hTw
  hR := hR
  hact := hact
  hlet := hlet
  hemp := hemp
  hinI := hinI
  hinP := hinP
  houtP := houtP
  SL := liftedSelLaws_lift T readers hreaders mat (OUTL) couponLettersL
  htop := htop
  hwb := turnCoords_lt (fun _ => rfl)
  hcf := hcf
  hbrP := hbrP
  lo := lo
  tp := tp
  tin := tin
  tout := tout
  K := K
  hisl := hisl
  Qn := Qn
  Qb := Qb
  Qo := Qo
  TL := TL
  OI := fun s y off ρ σ => TDOutOK T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (WS) (OP)
    (QT) Qo s y off ρ σ
  hOIc := fun f g y off ρ σ h => by
    have h' := tdOutOK_comp (code := code) TL h
    exact ⟨h'.1, h'.2.1⟩
  hOIt := fun f g y off ρ σ h => by
    have h' := tdOutOK_tensor (code := code) TL h (topCL code act (IP) (OP) g (y.drop (nVars f)) ρ)
      (permLift ((IP) f) (permLift ((OP) g) ρ))
    exact ⟨h'.1, h'.2.1⟩
  hout := hout
  hC0 := hC0
  couponLettersL := couponLettersL
  hX := hX
  hLWout := hLWout
  hLWls := fun ls q v hs => by have h1 := select_length_le_subAt hs; have h2 : c.tokens = e.1.1.1 :=
                                 (by rw [← he, EvenProg.envLP_run]); have h3 := SymPlGH.length_le_listBitEncodingSize
                                 ctokenBits e.1.1.1; have h4 := EvenProg.envLToks_size_le (LB := LB) e; rw [h2] at h1;
                                 unfold tdCapLWK; omega
  hLWtab := hLWtab
  hLWstrip := hLWstrip
  rt := fun _ ρ τ => rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ
  htab := htab
  hT := hT
  hctx := hctx
  hfits := hfits
  hvals := hvals
  hsl := hsl
  hks := hks
  hOr := hOr
  hG := hG
  hlast := hlast
  hfbC := hfbC
  hfbA := hfbA
  hleafP := hleafP
  hleafW := hleafW
  hleafCol := hleafCol
  hcl := hcl
  hcl0 := hcl0
  htrP := htrP
  hgate := hgate
  hid := hid
  hGw := hGw
  hIw := hIw
  hletP := hletP
  hempP := hempP
  hletW := hletW
  hempW := hempW
  hislLeaf := hislLeaf
  hHoutW := fun s _ v _ _ _ hnt off ρ τ _ => tdHoutLR_of_word T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im
    lo₀ table₀ (WS) couponOut cl tr trLabel hr (OUTL) code xl P₁ stripL Or Ir hnt (EvenProg.yseg ys v s) off ρ τ
  hrtP := hrtP
  htabO := tdEntry_tabO hstripLP htabP he htab hctx hOr hntT hstripOT hkfOT
  hoccC := tdEntry_occC hrep hocc hQn hmI he hctx hfits hsl hks
  hoccO := tdEntry_occO hrep hocc hQn hmI he hctx hfits hsl hks htab
  hoccO' := tdEntry_occO' hrep hocc hQo hmI he hctx hfits hsl hks htab
  hrdC := tdEntry_rdC hrepR hrdP hQn hlay he hctx hfits hsl hks
  hrdO := tdEntry_rdO hrdOP hQn hlay he hctx hfits hsl hks htab
  hrdO' := tdEntry_rdO' hrdOP hQo hlay he hctx hfits hsl hks htab
  hislP := hislP
  hCw := hCw
  hew := hew
  hturns := hturns
  hturnsE := hturnsE
  hbank := hbank
  hflow_oi := fun f g y off ρ h s σ _ _ _ hi hF => (tdWalk_flowOK TL (Bool.or_eq_false_iff.mp hi).1
    (Bool.or_eq_false_iff.mp hi).2 (flowIL_mono code act (IP) (OP) (WS) (ART) (HO (HR)) carriesC isIslandC T.σ (CC)
    (TDW) (CC') (CC') (fun _ _ _ _ _ _ _ hC => hC.1) (fun _ _ _ _ _ hC => hC) _ _ _ _ _ _ _ hF.1)).1
  hOIleaf := fun c y off ρ h s σ _ hF => tdOutOK_move (flowIL_tdOutOK TL c y off ρ h s σ (flowIL_mono code act (IP)
    (OP) (WS) (ART) (HO (HR)) carriesC isIslandC T.σ (CC) (TDW) (CC') (CC') (fun _ _ _ _ _ _ _ hC => hC.1) (fun _ _ _
    _ _ hC => hC) c y off ρ h s σ hF.1)) h _
  hCwB := hCwB
  hCin := fun _ y off ρ h s σ hw hC => ⟨hw, y, h, s, σ, hC, rfl, rfl⟩
  hCL := fun _ _ _ _ _ _ _ _ hC {_E} {_ps} hE => hC.1.2.2 hE
  RL := liftedRowLaws_lift WL hsize T readers hreaders mat (OUTL) couponLettersL hA hTw hR hS
  ho := ho

end Data

end SymPlGH.Record.Direct
