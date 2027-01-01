module

public import SymPlGH.Even.Direct.Route.RouteHandleRouteL
public import SymPlGH.Even.Direct.Route.RouteHandleKeys

/-!
# The stored values of the strip program of the route are the decorated strip handles

Lemma 14.37.

At the strip program of the route at the lifts (`stripVPKL` at the gates, the identities and the identities of the
ports at the lifts of the data of the island cores, the letters of the datum, a program of the letters of the strip
words and the bound `keyK` of the ports), read at the windows of the untyped word program decoded from the typed
windows of the environment of an entry, the stored values at the first arm of every word subdivision of a strip are
the decorated strip handle `stripSHKL` (`routeStripVP_routeC`, from `stripVPKL_sub`), when the node words at the ports
of the strip coupons carry names of the datum. This is the condition `hsv` of the open facts of a context, with the
handle `SHZ` the decorated strip handle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (dualWord_eq PB NB BB lensOf WInfo wIsB windowsOf nameLetterProgram
  nameLetterProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef plBits pcolBits svColBits letterBits slotBits permsBits peBits)

section Route

local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e' names dimOf} {TD : EvenDatumCore K' e' (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {TR : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C TD f conj s laws B M rail table TR NT states) (railT : Letter → Bool)

local notation "TL" => routeLiftedL C TD f conj s

variable {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)
  (readers : Fin (C.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLiftedL C TD f conj s).lo l a) = readers a)
  (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))
  (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms)
  (P : DecoProgram) (DR : DecoReading (TD.datum f conj)) (hunlo : ∀ l a, un ((routeLiftedL C TD f conj s).lo l a) = a)
  (hS : (routeLiftedL C TD f conj s).ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : (TD.datum f conj).Perms) (b : Bool), SelWord.letters (DecoSel.den P DR (.ref a m b)) =
    (routeLiftedL C TD f conj s).word ((SelWord.letters (DecoSel.den P DR (.ref a m b))).map un)
      (refLift (routeLiftedL C TD f conj s) un P DR a b))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : (C.datum f conj).Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)
  (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d) (code : (TD.datum f conj).Perms ↪ Fin d)
  (hrL : ∀ a, readers a ≤ d) (wt : Λ → ℕ)
  (Cons : Equiv.Perm V → ∀ {u v : List (Fin (C.datum f conj).letters)} (e : RExpr (C.datum f conj).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e → Prop)
  (lift : Fin (C.datum f conj).letters → Equiv.Perm V)
  (ty : List (Fin (C.datum f conj).letters) → Equiv.Perm V → List (Fin (TD.datum f conj).letters))
  (lmatL : Equiv.Perm V → ∀ {u v : List (Fin (C.datum f conj).letters)} (e : RExpr (C.datum f conj).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e → (TD.datum f conj).Perms →
      Equiv.Perm V → M.LMat)
  (prowL : Equiv.Perm V → ∀ {u v : List (Fin (C.datum f conj).letters)} (e : RExpr (C.datum f conj).signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers e →
    (TD.datum f conj).Perms → Equiv.Perm V → ∀ tv : List (Σ a : Fin (C.datum f conj).letters, Fin (readers a)),
      tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
  (eS : BitEncoding (Σ b : Fin (C.datum f conj).letters, Fin (readers b)))
  (sF sD : (Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) →
    (Σ b : Fin (C.datum f conj).letters, Fin (readers b)))
  (mat : ∀ k, Matrix (WordIdx (routeLiftedL C TD f conj s).dim ((C.datum f conj).signature.output k))
    (WordIdx (routeLiftedL C TD f conj s).dim ((C.datum f conj).signature.input k)) L.K)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K) (ML : MultLines M hsize)
  (gl : ∀ a Q, SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (D.gate a Q))
  (wlP : Program Letter (Fin (C.datum f conj).letters) letterBits (finBitEncoding (C.datum f conj).letters))
  (wl : Letter → Fin (C.datum f conj).letters)

local notation "XR" => C.routeExpansion f conj railT D.keptTable
local notation "KR" => D.keyK railT
local notation "GATE" => gateHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt D.far D.dualL
  D.nextPort D.gate gl KR wt
local notation "IDL" => idLHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt KR wt
local notation "IDP" => idProbeHL (laws := laws) (R₀ := C.datum f conj) TL mat A readers hreaders ML Pt wt
local notation "AL" => liftSelTyped TL readers hreaders un hun act P DR hunlo hS hcons
local notation "UW" => uWinLP Tb LB Gl (C.datum f conj) (Equiv.Perm V) d routeDecProgram KR
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (C.datum f conj) (Equiv.Perm V) d hr Pt code hrL XR wt Cons lift
  ty lmatL (D.locKeysR railT) (D.locTR railT) KR UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl (C.datum f conj) (Equiv.Perm V) d Pt KR TL un act eS lift D.far
  D.dualL (routeLetterFinProgram C) (EvenProg.capPortTabProgram KR (nextCapL D.nextPort KR)) wlP
  (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB KR GATE) (idTabPL Pt LB eS IDP) (idLTabPL Pt LB KR IDL)
  (gateWBL Pt LB KR GATE) (idWBL Pt LB IDP) UW

/-- **The stored values of the strip program of the route are the decorated strip handles** (Lemma 14.37 at the
lifts; `stripVPKL_sub` at the route): at the environment `e` of an entry read by `envLP` at the expansion of the
route at the kept table, whose base holds the windows of the typed program `PT` and its typed table, whose oracle
table holds the base turns `Os`, and whose windows are those of the typed word program, the stored values of the
strip program at the first arm of every word subdivision of a strip of the expression are the decorated strip handle
at the gates, the identities and the identities of the ports at the lifts of the data of the island cores, when the
node words at the ports of the strip coupons carry names of the datum, the letters of the strip words read by the
letter map `wl` of the program `wlP`. The condition `hsv` of the open facts of a context. -/
theorem routeStripVP_routeC (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hwl : ∀ x, wlP.run x = wl x)
    (c : CExpr (C.datum f conj).signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : WEnvL Tb Gl (C.datum f conj)
      (Equiv.Perm V) d)
    (letter_run : ∀ x, (nameLetterProgram names).run x = ((XR).letterOf x).val)
    (he : (EvenProg.envLP Tb LB Gl TL XR (nameLetterProgram names) letter_run code act code₀).run
      (((c, P₀), y), b) = e)
    {PT : DecoProgram} {DT : DecoReading (TD.datum f conj)} {lens : List ℕ} {vals : List (TD.datum f conj).Perms}
    {Ks : ℕ} (hB : EvenProg.BaseOK Tb Gl PT DT lens vals Ks e.2.2) (htab : TabReads TL un PT DT e.2.1.2)
    {wsT : WordProgram} (hwins : e.2.2.2.1 = windowsOf KR wsT)
    (hwords : ∀ j, wsT.word j = (typedProgram TL (XR).letterOf (routeTypedLetter names s) (eraseDecorated P₀)).word j)
    {Os : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms}
    (hturnsS : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Os off).tokens)
    (hnStrip : ∀ f' w₁ C' w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f' (.tensor (.identity w₁) (.tensor C' (.identity w₂)))) q v →
      isStripC D.stripL (.comp f' (.tensor (.identity w₁) (.tensor C' (.identity w₂)))) = true →
      ∀ t ∈ f'.tokens, TokNamed names (eraseDecorated P₀) t)
    {mv : (TD.datum f conj).Perms → Equiv.Perm V → List (Σ a : Fin (C.datum f conj).letters, Fin (readers a)) →
      List (Σ a : Fin (C.datum f conj).letters, Fin (readers a))}
    (AL' : LiftSelAlg (C.datum f conj).letters readers (TD.datum f conj).Perms (Equiv.Perm V) mv)
    (enc : AL'.Sel → List (Tok (TD.datum f conj) × (Equiv.Perm V × Equiv.Perm V))) (Inv : AL'.Sel → Prop) :
    ∀ f' w₁ C' w₂ q v, EvenProg.SubAt c 0 0 (.comp f' (.tensor (.identity w₁) (.tensor C' (.identity w₂)))) q v →
      isLocalC D.closeL D.localL f' = false →
      isStripC D.stripL (.comp f' (.tensor (.identity w₁) (.tensor C' (.identity w₂)))) = true →
      ∀ off (st : LiftSt (Equiv.Perm V) (TD.datum f conj).Perms) σ, Inv σ → ∀ (x : Fin M.blocks → Pt.Entry)
        (col : Fin M.blocks),
        applyVal Pt ((STRP).run (e, (0, EvenProg.rootAt q f', v, off, st, enc σ)) col) x =
          stripSHKL code act (EvenProg.inPC TL XR (eraseDecorated P₀)) (EvenProg.outPC TL XR (eraseDecorated P₀))
            (eraseDecorated P₀) XR AL' Pt PT DT Os lift D.far D.dualL (nextCapL D.nextPort KR) wl sF sD
            (refLift TL un PT DT) GATE IDP IDL KR f' (.identity w₁) C' (.identity w₂)
            (EvenProg.yseg y v (.comp f' (.tensor (.identity w₁) (.tensor C' (.identity w₂))))) off st.1 st.2.1
            st.2.2 σ col x := by
  have htoks : e.1.1.1 = c.tokens := by
    rw [← he, EvenProg.envLP_run]
  have hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0 := by
    rw [← he, EvenProg.envLP_run]
  have hlrecs : e.2.1.1 = EvenProg.liftRecsOf TL XR (eraseDecorated P₀) code act y c 0 := by
    rw [← he, EvenProg.envLP_run]
  have hlenT : e.2.1.2.length = (eraseDecorated P₀).length := by
    rw [← he, EvenProg.envLP_run]
    exact length_wordPermTable TL XR _
  have hag : ∀ t, TokNamed names (eraseDecorated P₀) t →
      EvenProg.PortsAgree KR ((UW).run e) (windowsOf KR (eraseDecorated P₀)) t :=
    portsAgree_routeUWin LB TL (XR).letterOf (routeTypedLetter names s) (routeLifted_σ_lo_dual TD f conj s C mate)
      (routeTypedLetter_dual TD f conj s C mate) hwins hwords hlenT (routeDecProgram_run names s)
  have hKg := fun a Q ρ h s' (hQ : KR < List.length Q) => gateHL_none (laws := laws) TL mat A readers hreaders ML Pt
    D.far D.dualL D.nextPort D.gate gl KR wt a Q ρ h s' hQ
  have hKgL := fun Q ρ h s' (hQ : KR < List.length Q) => idLHL_none (laws := laws) TL mat A readers hreaders ML Pt KR
    wt Q ρ h s' hQ
  exact EvenProg.stripVPKL_sub Tb LB Gl (C.datum f conj) (Equiv.Perm V) d Pt KR TL un act eS lift D.far D.dualL
    (routeLetterFinProgram C) (EvenProg.capPortTabProgram KR (nextCapL D.nextPort KR)) wlP (slotMapProgram eS sF)
    (slotMapProgram eS sD) (gateTabPL Pt LB KR GATE) (idTabPL Pt LB eS IDP) (idLTabPL Pt LB KR IDL) (gateWBL Pt LB KR GATE)
    (idWBL Pt LB IDP) UW code₀ XR code htoks hrecs hlrecs hB htab hturnsS (routeLetterFinProgram_run C)
    (EvenProg.capPortTabProgram_run (nextCapL_long D.nextPort KR)) (nextCapL_length D.nextPort KR) hwl
    (fun _ => rfl) (fun _ => rfl) (gateTabPL_run Pt LB hKg) (fun _ _ _ _ _ => rfl) (idLTabPL_run Pt LB hKgL)
    (plw_le_gateWBL Pt LB hKg) (pew_le_idWBL Pt LB IDP) AL' enc Inv
    (fun f' w₁ C' w₂ q v hs hst t ht => hag t (hnStrip f' w₁ C' w₂ q v hs hst t ht))

end Route

end SymPlGH.Record.Direct
