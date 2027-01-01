module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOf
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTD
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The data of an entry at a tuple of the domain at the walk of the route

See Lemmas 14.34, 14.36 and 14.37, at the lifts of the
letters (Section 14).

At a tuple of the domain of an entry, the data of the entry on the leaf programs of the walk at the relift
(`tdLeafRP`, `tdLeafOPKR`, `islandColTD` with the move `moveRtProgram`) are the environment read off the input, the typed
decorated program and its reading, and the facts asked by the walk at the conditions of the walk at the typed datum
(`TDLegWalk.ofTDWalkC`) and by the leaves of the route (`routeEntryTupleOf`): `TDEntryTupleData`. Its walk has the
handle of the leaves of the route as its handle of the blocks (the occurrences `routeOccH`, the island cores
`routeIHL`, the readers `routeRdH`). The data are stated at any tuple `ys`; at a tuple of the domain, with the root
data of the entry there (`TDEntryRootData`: the record of the root and the labelling of the root), they give the facts
of the entry at the tuple (`TDEntryTupleData.tuple`).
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

/-- **The data of an entry at a tuple** `ys` (Lemmas 13.25, 13.27, 14.36 and 14.37):
the decorated program `P₀` read off the input with the expression `c`, the typed decorated program of `P₁` with its
reading, the oracle values `Or`, `Ir` and the condition `Qw` of the word handle, and the facts of the walk at the
conditions of the walk at the typed datum (`TDLegWalk.ofTDWalkC`) and of the leaves of the route
(`routeEntryTupleOf`) at the handle of the leaves of the route. -/
structure TDEntryTupleData : Type 1 where
  (P₀ P₁ : DecoProgram)
  (D₀ : DecoReading R₀)
  (vz : ℕ → RT.Perms)
  (κ : ℕ → H)
  (Or Ir : ℕ → DecoSel RT RT.Perms)
  (Qw : CExpr R₀.signature → H → ℕ → Prop)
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
  (CwH : CExpr R₀.signature → H → ℕ → RT.Perms → (decoAlg (PT) (DT)).Sel → Prop)
  (hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
      (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
      (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h
        tu).map Sigma.fst = R₀.signature.output k), routeOccOK M T readers hreaders (OUTL) mat Aw act k g ρ h s tu →
      ∃ x : Tb.Entry, Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
        (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h tu) eu ev col))
  (hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
      (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (T.outSelL readers hreaders (OUTL) ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
      routeOccROK M T readers mat Aw act k ls hv ℓ ρ tu →
      ∃ x : Tb.Entry, Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ (occReadExpr k ls hv) ℓ 1 1 tu
        (T.outSelL readers hreaders (OUTL) ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
  (couponSel : CouponSelL laws couponOut carries M.isLine)
  (hbankT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
      (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      RT.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (WL.fullRowOf hsize e ℓ h su sv eu ev c))
  (hleafT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
      (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → RT.ConsistentNode laws e ℓ → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
        Tb.Represents (leaf e ℓ h su c) (WL.fullRowOf hsize e ℓ h su sv eu ev c))
  (hHO : TypedHandleRepOn laws T Im lo₀ hd₀ table₀ (WS) (PT) (DT) Tb couponOut hr code WL Or Qw CwH
      (memoHOS laws T Im lo₀ table₀ (WS) lo' hd' hF' (PT) (DT) Tb couponOut carries leaf letterH cl tr trLabel hr Pt
        Rd gateE idE Or Ir))
  (ML : MultLines M hsize)
  (tableP : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (Qr : CExpr R₀.signature → (decoAlg (PT) (DT)).Sel → Prop)
  (Pi : ProbeTables M hsize Λ val)
  (Ri : ReadTables Pi Tb)
  (KP : ℕ)
  (LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pi.LEntry)
  (SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → RT.Perms → H → (AM).Sel → Fin M.blocks → (Fin M.blocks → Pi.Entry) → Pi.Entry)
  (PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AM).Sel → Fin M.blocks → Pi.Entry)
  (HP : ProbeHypsL code hr hrL (OP) (WS) (turnCoords (datumExpansionAt lo₀ hd₀ rail tableP) (letterCupOf lo₀ hd₀) (WS))
      (decoAlg (PT) (DT)) T.σ (AM) Pi (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) LH SH PH
      (datumExpansionAt lo₀ hd₀ rail tableP) Or Qr KP
      (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ e ℓ)
      (T.outSelL readers hreaders (OUTL)) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat Aw readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h
        s) (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat Aw readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)))
  (hinPP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) → (IP) c = wordPerm T.σ E.1)
  (houtPP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) → (OP) c = wordPerm T.σ E.2.1)
  (htopP : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail tableP) (WS) c = some (E, ps) →
        ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2),
          RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ →
            SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
  (hK : 1 ≤ KP)
  (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
  (hreadT : ∀ (x : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (c' : Fin M.blocks) (r : Fin Pi.n),
      InLines Tb.rep (M.readRow hsize [x] rfl c' (Pi.rep r)))
  (hmate₀ : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
  (hA : TwistLaws RT Aw act)
  (hTw : TwistsLetters Aw T laws)
  (hR : TwistsReaders Aw T readers hreaders)
  (hact : ∀ g, act 1 g = g)
  (hlet : ∀ (l : H) (g : RT.Perms) (s : H) (x : Σ a : Fin R₀.letters, Fin (readers a)) (c : Fin M.blocks),
      (∀ l' : H, M.isLine (T.lo l' x.1)) →
      Tb.Represents (letE l g s x c) (WL.idRowL T readers hreaders R₀.signature mat Aw hsize l g s [x] c))
  (hemp : ∀ (l : H) (g : RT.Perms) (s : H) (c : Fin M.blocks),
      Tb.Represents (emptyE l g s c) (WL.idRowL T readers hreaders R₀.signature mat Aw hsize l g s [] c))
  (hinI : ∀ (l : H) (g : RT.Perms) (s : H) (tu : TSel readers) (c : Fin M.blocks),
      (∀ (l' : H), ∀ a ∈ tu.letters, M.isLine (T.lo l' a)) →
      InLines Tb.rep (WL.idRowL T readers hreaders R₀.signature mat Aw hsize l g s tu c))
  (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) → (IP) c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) → (OP) c = wordPerm T.σ E.2.1)
  (SL : LiftedSelLaws T.σ act (T.moveSel readers hreaders)
      (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ e ℓ)
      (T.outSelL readers hreaders (OUTL)))
  (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars (XR) (WS) c = some (E, ps) →
        ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2),
          RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ →
            SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
  (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) →
        ∀ p ∈ turnCoords (XR) (letterCupOf lo₀ hd₀) (WS) c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
  (hcf : ∀ c', RouteWalkNode carriesC isIslandC c c' → IsEvalLeaf carriesC isIslandC c' →
      CoreFactsL (XR) (WS) isIslandC closeL localL stripL leafL c')
  (hbrP : c.TablesAll (fun l s t => tableP l (portWordAt (WS) s) (portWordAt (WS) t) =
    table₀ l (portWordAt (WS) s) (portWordAt (WS) t)))
  (lo : ℕ → Letter → Fin RT.letters)
  (tp : Letter → ℕ → Fin RT.signature.coupons)
  (tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x])
  (K : ℕ)
  (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
  (Qn Qb Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop)
  (TL : TDWalkLaws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (eraseDecorated P₀) (IP) (OP)
      (HO (HR)) (QT) Qo)
  (OI : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → Prop)
  (hOIc : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel),
      OI (.comp f g) y off ρ σ → OI f (y.take (nVars f)) off ρ σ ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act (IP) (OP) (WS) (ART) (HO (HR)) f (y.take (nVars f))
          off ρ σ))
  (hOIt : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel),
      OI (.tensor f g) y off ρ σ →
      OI f (y.take (nVars f)) off (permLift ((OP) g) ρ)
          ((ART).move (topCL code act (IP) (OP) g (y.drop (nVars f)) ρ) (permLift ((IP) f) (permLift ((OP) g) ρ))
            ((ART).take (inLen (WS) f) σ)) ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ ((ART).drop (inLen (WS) f) σ))
  (hout : ∀ (c : CExpr R₀.signature), IsLeafC c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) →
        ∀ (ρ : H) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d))
          (off : ℕ), RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ →
          Agrees code hrL E.2.2 ℓ ps y →
          OracleFits (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)) (decoAlg (PT) (DT)) Or Qr c off →
          Agrees code hrL E.2.2 ℓ (wordCoords (WS) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WS)) c)
            (oracleTurns hr (decoAlg (PT) (DT)) Or c off) →
          ∀ (σ : (AL).Sel) (tu : List (Σ a : Fin R₀.letters, Fin (readers a))), (AL).den σ = tu →
            tu.map Sigma.fst = E.1 → OI c y off ρ σ →
              (AL).den ((HO (HR)) c y off ρ σ) = T.outSelL readers hreaders (OUTL) ρ E.2.2 ℓ tu)
  (hC0 : TDWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (eraseDecorated P₀) (OP)
      carriesC isIslandC (QT) Qb Qo c ys 0 1 1 1 ((ART).lit []))
  (couponLettersL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
      TSel.letters ((OUTL) ρ k g tu) = R₀.signature.output k)
  (hX : (XR).letterOf = lo₀)
  (hLWout : ∀ k, (R₀.signature.output k).length ≤ tdCapLWK Tb LB Gl R₀ H d KT e)
  (hLWls : ∀ ls q v, EvenProg.SubAt c 0 0 (.select ls) q v → ls.length ≤ tdCapLWK Tb LB Gl R₀ H d KT e)
  (hLWtab : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = false → ∀ e',
      table₀ l (portWordAt (eraseDecorated P₀) a) (portWordAt (eraseDecorated P₀) b) = some e' →
        (portWordAt (eraseDecorated P₀) b).length ≤ tdCapLWK Tb LB Gl R₀ H d KT e)
  (hLWstrip : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = true →
      ∀ off (ρ : H) (τ : (ART).Sel), (CC') (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b))
        off ρ τ →
      ∀ e', table₀ l (portWordAt (eraseDecorated P₀) a) (portWordAt (eraseDecorated P₀) b) = some e' →
        ∃ x y', Or off = .cat x y' ∧ (portWordAt (eraseDecorated P₀) b).length ≤
          DecoSel.len (PT) x + DecoSel.len (PT) y' + tdCapLWK Tb LB Gl R₀ H d KT e)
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
  (hislLeaf : ∀ s : CExpr R₀.signature, IsLeafC s → isIslandC s = false)
  (hHoutW : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) →
      ∀ off (ρ : H) (τ : (ART).Sel), (CC') s (EvenProg.yseg ys v s) off ρ τ →
        (HR) s (EvenProg.yseg ys v s) off ρ τ = tdHoutL (laws := laws) T readers hreaders un hun act
            (PT) (DT) hunlo hS
          (HC)
          Im lo₀ table₀ (eraseDecorated P₀) couponOut cl tr trLabel hr (OUTL) code Or Ir s (EvenProg.yseg
              ys v s) off
          ρ (rt s ρ τ))
  (hrtP : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) →
      ∀ off (ρ t : H) (τ : (ART).Sel), (CC') s (EvenProg.yseg ys v s) off ρ τ →
        rtP.run (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1)) =
          (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 (rt s ρ τ).1)))
  (htabO : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel),
      (CC') (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), tabOP.run (e, (5, EvenProg.rootAt q
          (CExpr.table (S :=
          R₀.signature) l a b), v, off, (ρ, 1, t),
            encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.table l a b)
            (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ).1)
  (hoccC : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel),
      (CC) (.occ k) (EvenProg.yseg ys v (.occ k)) off st.1 st.2.1 st.2.2 σ →
        (occBPL Tb LB Gl R₀ d readers un hun occTP mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
          fun col => (OCCH) (.occ k) (EvenProg.yseg ys v (.occ k)) off st.1 st.2.1 st.2.2 σ col)
  (hoccO : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel),
      (CC) (.occ k) (EvenProg.yseg ys v (.occ k)) off st.1 st.2.1 st.2.2 σ →
        (rtAToksProgram T readers hreaders un hun act).run ((st.1, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers
          hreaders un hun occTP
          mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1))) =
          encTyped T un e.2.1.2 ((HO (HR)) (.occ k) (EvenProg.yseg ys v (.occ k)) off st.1
            ((ART).move st.2.1 (permLift (IP (.occ k)) st.1) σ)).1)
  (hoccO' : ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel),
      (CC') (.occ k) (EvenProg.yseg ys v (.occ k)) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers hreaders
          un hun occTP mI).run
            (e, (5, EvenProg.rootAt q (.occ k), v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 ((HO (HR)) (.occ k) (EvenProg.yseg ys v (.occ k)) off ρ τ).1)
  (hrdC : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsReaderBlock carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), (CC) s (EvenProg.yseg ys v s) off st.1 st.2.1
          st.2.2 σ →
        rdP.run (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 ((ART).move st.2.1 (permLift (IP s) st.1) σ).1)) =
          fun col => (RDH) s (EvenProg.yseg ys v s) off st.1 ((ART).move st.2.1 (permLift (IP s) st.1)
              σ) col)
  (hrdO : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsReaderBlock carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), (CC) s (EvenProg.yseg ys v s) off st.1 st.2.1
          st.2.2 σ →
        (rtAToksProgram T readers hreaders un hun act).run ((st.1, e.2.2.1.1.1.2.1), rdOP.run (e, (0, EvenProg.rootAt q s, v,
          off, (st.1, 1, 1),
            encTyped T un e.2.1.2 ((ART).move st.2.1 (permLift (IP s) st.1) σ).1))) =
          encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) s (EvenProg.yseg
              ys v s) off
            st.1
            ((ART).move st.2.1 (permLift (IP s) st.1) σ)).1)
  (hrdO' : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsReaderBlock carriesC isIslandC s →
      ∀ off (ρ : H) (t : H) (τ : (ART).Sel), (CC') s (EvenProg.yseg ys v s) off ρ τ →
        (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), rdOP.run (e, (5, EvenProg.rootAt q s, v,
          off, (ρ, 1, t),
          encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 ((HO (HR)) s (EvenProg.yseg ys v s) off ρ τ).1)
  (hislP : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ∀ off (ρ : H) (τ : (ART).Sel),
        islP.run (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 τ.1),
            encTyped T un e.2.1.2 (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.comp f g)
              (EvenProg.yseg ys v (.comp f g)) off ρ τ).1)) =
          fun col => (IHL) (.comp f g) (EvenProg.yseg ys v (.comp f g)) off ρ τ
            (outOL code act IP OP (eraseDecorated P₀) (ART) (HO (HR)) (.comp f g) (EvenProg.yseg ys v
                (.comp f g)) off
              ρ τ)
            col)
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
  (hturnsE : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens)
  (hbank : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) c = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H) (σ : (ART).Sel),
        FlowLI code act (IP) (OP) (WS) (ART) (HO (HR)) carriesC isIslandC (XR) (LINE) (KEEPS) (CC) (CC') T.σ c y
            off ρ h s σ →
      ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2)
        (tu tv : List (Σ a : Fin R₀.letters, Fin (readers a))) (eu : tu.map Sigma.fst = E.1)
        (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ E.2.2 ℓ →
        T.KeepsSelL readers hreaders (OUTL) laws mat Aw act E.2.2 →
        tv = T.outSelL readers hreaders (OUTL) ρ E.2.2 ℓ (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) tu) →
          InLines Tb.rep (WL.fullRowOfL T readers hreaders mat Aw hsize ρ E.2.2 ℓ h s tu tv eu ev col))
  (hflow_oi : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H)
      (σ : (ART).Sel) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (XR) (WS) (.comp f g) = some (E, ps) →
      (isIslandC (.comp f g) || occReadNode carriesC f g) = false →
      FlowLI code act (IP) (OP) (WS) (ART) (HO (HR)) carriesC isIslandC (XR) (LINE) (KEEPS) (CC) (CC') T.σ
        (.comp f g) y off ρ h s σ →
        OI f (y.take (nVars f)) off ρ ((ART).move h (permLift ((IP) f) ρ) σ))
  (hOIleaf : ∀ c y off ρ h s σ, IsEvalLeaf carriesC isIslandC c →
      FlowLI code act (IP) (OP) (WS) (ART) (HO (HR)) carriesC isIslandC (XR) (LINE) (KEEPS) (CC) (CC') T.σ
        c y off ρ h s σ →
        OI c y off ρ ((ART).move h (permLift ((IP) c) ρ) σ))
  (hCwB : ∀ c y off ρ h s σ, IsWordNode c → (CC) c y off ρ h s σ →
      WordBlockFacts M T (XR) (WS) lo₀ hd₀ table₀ Qw c ρ off)
  (hCin : ∀ c y off ρ h s σ, IsWordNode c → (CC) c y off ρ h s σ →
      CwH c ρ off 1 ((ART).move h (permLift ((IP) c) ρ) σ).1)
  (hCL : ∀ c y off ρ h s σ, IsWordNode c → (CC) c y off ρ h s σ → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars (XR) (WS) c = some (E, ps) → ((ART).den σ).map Sigma.fst = E.1)
  (RL : LiftedRowLaws hsize T.σ act (T.moveSel readers hreaders) (CONS) (LINE) (KEEPS)
      (T.outSelL readers hreaders (OUTL)) (ROWL))
  (ho : CExpr.OccReadOI carriesC isIslandC c)

without_info_trees
/-- The word program of the data at the tuple. -/
local notation "WSD" => eraseDecorated Dt.P₀
without_info_trees
/-- The typed decorated program of the data at the tuple. -/
local notation "PTD" => typedDecoProgram T xl tl Dt.P₁
without_info_trees
/-- The reading at the typed datum of the data at the tuple. -/
local notation "DTD" => tdReading Dt.D₀ loT un hcount Dt.vz Dt.P₁ act Dt.κ

without_info_trees
set_option quotPrecheck false in
/-- The relifting algebra of the data at the tuple. -/
local notation "ARTD" => liftSelReliftTD xl tl loT hτ Dt.P₁ Dt.D₀ un hcount Dt.vz Dt.κ hun hunlo hlo hdual hmate hS
without_info_trees
set_option quotPrecheck false in
/-- The typed references of the data at the tuple. -/
local notation "HCD" => refCons_typed T un xl tl Dt.P₁ (DTD) hmate hdual
  (hlo : ∀ x l, (DTD).lo (tl x l) = T.lo l (xl x)) hunlo
without_info_trees
set_option quotPrecheck false in
/-- The permutations of the input words of the data at the tuple. -/
local notation "IPD" => EvenProg.inPC T (XR) (WSD)
without_info_trees
set_option quotPrecheck false in
/-- The permutations of the output words of the data at the tuple. -/
local notation "OPD" => EvenProg.outPC T (XR) (WSD)
without_info_trees
set_option quotPrecheck false in
/-- The output handle of the walk at the lifts of the nodes of the data at the tuple. -/
local notation "HOD" => rtOut xl tl loT hτ Dt.P₁ Dt.D₀ un hcount Dt.vz Dt.κ hun hunlo hlo hdual hmate hS
  (tdHoutLR laws T readers hreaders un hun act (PTD) (DTD) hunlo hS (HCD) Im lo₀ table₀ (WSD) couponOut cl tr trLabel
    hr (OUTL) code xl Dt.P₁ stripL Dt.Or Dt.Ir)

/-- **The inputs of the walk of an entry at a tuple of the domain whose positions are carried**
(Lemmas 14.23, 14.34 and 14.36): along the walk from the root the read caps and the transports read
as blocks are reached at their oracle words
(`hflIn`, `InputW`). -/
structure TDEntryRootIn (Dt : TDEntryTupleData
    Tb LB Gl R₀ H d T readers hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP
      capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP
      islandTokProgram carriesC eI envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut
      cl tr hr stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL
      KT Cw ew hrL wsOf cOf x (List.ofFn z)) : Prop where
  (hflIn : EvenProg.FlowIL code act (IPD) (OPD) (WSD) (ARTD) (HOD) carriesC Dt.isIslandC
      (InputW T readers hreaders un hun act (PTD) (DTD) hunlo hS (HCD) xl Dt.P₁
        (untypeSel_den_retypeRef xl tl loT hτ Dt.P₁ Dt.D₀ un hcount Dt.vz Dt.κ hun hunlo hlo hdual) (IPD) Dt.Or Dt.Ir
        trLabel)
      (fun _ _ _ _ _ => True) T.σ Dt.c (List.ofFn z) 0 1 1 1 ((ARTD).lit []))

/-- **The root data of an entry at a tuple of the domain** (Lemmas 14.34 and 14.37): on the data `Dt` of the
entry at the tuple, the leaves of the evaluator reached by the walk keep their selected parts with port words of line
letters (`hvis`), the record of the root is the root read of the full row of the root (`hroot`) and is nonzero only at
consistent labellings (`hcons`); a consistent labelling is fixed by its labels at the variables and at the word
coordinates (`huniq`); the oracle fits its condition at the root (`hfit`); the labelling agreeing with the tuple and
with the turns of the oracle exists (`hdef`) and is the one of every labelling with a nonzero record (`hlive`), and the
inputs of the walk are at their oracle words (`inputs`). -/
structure TDEntryRootData (Dt : TDEntryTupleData
    Tb LB Gl R₀ H d T readers hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP
      capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP
      islandTokProgram carriesC eI envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut
      cl tr hr stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL
      KT Cw ew hrL wsOf cOf x (List.ofFn z)) : Prop where
  (hvis : ∀ g, RouteWalkNode carriesC Dt.isIslandC Dt.c g → IsEvalLeaf carriesC Dt.isIslandC g →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {qs : List ℕ}, CExpr.expandVars (XR) (WSD) g = some (E, qs) →
        (CExpr.OccReadOI carriesC Dt.isIslandC g → T.KeepsSelL readers hreaders (OUTL) laws mat Aw act E.2.2) ∧
          (∀ a ∈ E.1, ∀ l, M.isLine (T.lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine (T.lo l a))
  (hroot : ∀ ℓ, RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ →
      rec ℓ = M.rootRead hsize c₀ (WL.fullRowOfL T readers hreaders mat Aw hsize 1 E ℓ 1 1 [] [] rfl rfl c₀))
  (hcons : ∀ ℓ, rec ℓ ≠ 0 → RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ)
  (huniq : ∀ (ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E) (y τ : List (Fin d)),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ →
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ' →
      Agrees code hrL E ℓ ps y → Agrees code hrL E ℓ' ps y →
      Agrees code hrL E ℓ (wordCoords (WSD) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WSD)) Dt.c) τ →
      Agrees code hrL E ℓ' (wordCoords (WSD) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WSD)) Dt.c) τ → ℓ = ℓ')
  (hfit : OracleFits (turnCoords (XR) (letterCupOf lo₀ hd₀) (WSD)) (decoAlg (PTD) (DTD)) Dt.Or Dt.Qr Dt.c 0)
  (hdef : ∃ ℓ, RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ ∧
      Agrees code hrL E ℓ ps (List.ofFn z) ∧
      Agrees code hrL E ℓ (wordCoords (WSD) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WSD)) Dt.c)
        (oracleTurns hr (decoAlg (PTD) (DTD)) Dt.Or Dt.c 0))
  (hlive : ∀ ℓ, RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers 1 E ℓ →
      Agrees code hrL E ℓ ps (List.ofFn z) → rec ℓ ≠ 0 →
      Agrees code hrL E ℓ (wordCoords (WSD) (XR) (turnCoords (XR) (letterCupOf lo₀ hd₀) (WSD)) Dt.c)
        (oracleTurns hr (decoAlg (PTD) (DTD)) Dt.Or Dt.c 0))
  (inputs : TDEntryRootIn
    Tb LB Gl R₀ H d T readers hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP
      capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP
      islandTokProgram carriesC eI envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut
      cl tr hr stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL
      KT Cw ew hrL wsOf cOf x z Dt)

/-- **The facts of an entry at a tuple of the domain from its data and its root data**
(Lemmas 14.34, 14.36 and 14.37): `routeEntryTupleOf` at the walk `TDLegWalk.ofTDWalkC` of the data at the
tuple, whose handle of the blocks is the handle of the leaves of the route by definition. -/
def TDEntryTupleData.tuple
    (Dt : TDEntryTupleData
    Tb LB Gl R₀ H d T readers hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP
      capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP
      islandTokProgram carriesC eI envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut
      cl tr hr stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL
      KT Cw ew hrL wsOf cOf x (List.ofFn z))
    (Dr : TDEntryRootData
    Tb LB Gl R₀ H d T readers hreaders un hun act xl tl loT hτ hcount hunlo hlo hdual hmate hS leafP LK cupFbP
      capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP islP rtP tabOP
      islandTokProgram carriesC eI envInP lo₀ hd₀ rail table₀ letterP letter_run code code₀ Im couponOut
      cl tr hr stripL carries leaf gateE idE leafCol letE emptyE lo' hd' hF' WL Aw closeL localL leafL
      KT Cw ew c₀ hrL wsOf cOf x z rec Dt) :
    TDEntryTuple Tb LB Gl R₀ H d T readers hreaders un hun act
      (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act (INP) leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀
        WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP (moveRtProgram T readers hreaders un hun act) (rtAToksProgram T readers
          hreaders un hun act))
      (tdLeafOPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel occTP mI rdOP (rtAToksProgram T readers hreaders un
        hun act) rtP tabOP)
      (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi (INP) islP (moveRtProgram T readers hreaders un
        hun act)) islandTokProgram carriesC eI envInP (XR) letterP letter_run code code₀
      (moveRtProgram T readers hreaders un hun act) Cw ew c₀ hrL wsOf cOf x z rec :=
  routeEntryTupleOf (x := x) (z := z) (rec := rec) (c := Dt.c) (b := Dt.b) (henv := Dt.henv) (hy := Dt.hy) (e := Dt.e)
    (he := Dt.he) (hexp := Dt.hexp) (isIslandC := Dt.isIslandC) (CwH := Dt.CwH) (hrep := Dt.hrep) (hrepR := Dt.hrepR)
    (couponSel := Dt.couponSel) (hbankT := Dt.hbankT) (hleafT := Dt.hleafT) (hHO := Dt.hHO) (ML := Dt.ML) (Q := Dt.Qr)
    (tableP := Dt.tableP) (Pi := Dt.Pi) (Ri := Dt.Ri) (K := Dt.KP) (LH := Dt.LH) (SH := Dt.SH) (PH := Dt.PH)
    (HP := Dt.HP) (hinPP := Dt.hinPP) (houtPP := Dt.houtPP) (htopP := Dt.htopP) (hK := Dt.hK)
    (hdisj := Dt.hdisj) (hreadT := Dt.hreadT) (hmate₀ := Dt.hmate₀) (hA := Dt.hA) (hT := Dt.hTw) (hR := Dt.hR)
    (hact := Dt.hact) (hlet := Dt.hlet) (hemp := Dt.hemp) (hinI := Dt.hinI) (hinP := Dt.hinP) (houtP := Dt.houtP)
    (SL := Dt.SL) (htop := Dt.htop) (hwb := Dt.hwb) (OI := Dt.OI) (hOIc := Dt.hOIc) (hOIt := Dt.hOIt) (hout := Dt.hout)
    (hflow_oi := Dt.hflow_oi) (hOIleaf := Dt.hOIleaf) (hcf := Dt.hcf) (hbrP := Dt.hbrP)
    (hbank := Dt.hbank)
    (hCw := Dt.hCwB) (hCin := Dt.hCin) (hCL := Dt.hCL) (hvis := Dr.hvis) (RL := Dt.RL) (ho := Dt.ho)
    (hroot := Dr.hroot) (hcons := Dr.hcons) (huniq := Dr.huniq) (hfit := Dr.hfit) (hdef := Dr.hdef)
    (hlive := Dr.hlive)
    (hflE := flowIL_root_inputs (y := List.ofFn z) (c := Dt.c) (isIslandC := Dt.isIslandC) (Q := Dt.Qn)
      (Qb := Dt.Qb) (Qo := Dt.Qo) (TL := Dt.TL) (hC0 := Dt.hC0) (hflIn := Dr.inputs.hflIn) (P₀ := Dt.P₀)
      (P₁ := Dt.P₁) (D₀ := Dt.D₀) (vz := Dt.vz) (κ := Dt.κ) (Or := Dt.Or) (Ir := Dt.Ir) ..) (letE := letE) (emptyE :=
        emptyE) (letterH := Dt.letterH) (HoutL := _) (W :=
    TDLegWalk.ofTDWalkC (KT := KT) (Cw := Cw) (ew := ew) (y := (List.ofFn z)) (c := Dt.c) (b := Dt.b)
      (e := Dt.e) (he := Dt.he) (lo' := lo') (hd' := hd') (hF' := hF') (lo := Dt.lo) (tp := Dt.tp) (tin := Dt.tin)
      (tout := Dt.tout) (K := Dt.K) (isIslandC := Dt.isIslandC) (hisl := Dt.hisl) (Q := Dt.Qn) (Qb := Dt.Qb)
      (Qo := Dt.Qo) (TL := Dt.TL) (hinP := Dt.hinP) (hC0 := Dt.hC0)
      (couponLettersL := Dt.couponLettersL) (couponLetters := couponLetters) (hX := Dt.hX) (hLWout := Dt.hLWout)
      (hLWls := Dt.hLWls) (hLWtab := Dt.hLWtab)
      (hLWstrip := Dt.hLWstrip) (tabOP := tabOP) (rtP := rtP) (rt := Dt.rt) (htab := Dt.htab)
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
      (idE := idE) (carries := carries) (leaf := leaf) ..) (hHL := rfl)
    (P₀ := Dt.P₀) (P₁ := Dt.P₁) (D₀ := Dt.D₀) (vz := Dt.vz) (κ := Dt.κ) (Or := Dt.Or) (Ir := Dt.Ir) (Qw := Dt.Qw)
    (couponLetters := couponLetters) ..

end Data

end SymPlGH.Record.Direct
