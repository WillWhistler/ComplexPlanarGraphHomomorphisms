module

public import SymPlGH.Even.Direct.RouteCore.RouteCorePlaces
public import SymPlGH.Even.Direct.Route.RouteHandleRouteL
public import SymPlGH.Even.Direct.Route.RouteAgreeWins
public import SymPlGH.Even.Direct.Route.RouteOracleExt
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHeadReads
public import SymPlGH.Even.Direct.RouteCore.RouteCoreInLetter
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The places of the readings of an island core at the route of the data

Lemmas 14.36 and 14.37, at the lifts of the letters
(Section 14).

At the route, with the untyped expansion of the route (`routeExpansion`), its lifted letters, the typed letters
(`routeTypedLetter`), the labels of the island cores of the route (`closeL`, `localL`, `stripL`, `leafL`), the word
coordinates `routeWP`, the local and leaf keys of the route with one bound `keyK` of the ports (`locKeysR`,
`leafKeysR`) and the decoded windows of the environment (`uWinLP`), the places of the readings of a visited island
core are those of `routeCoreReadPlaces` (`routeCoreLeafReads_routeC`). The tables of the leaves and of the turn slots
are read at key functions `expK`, `coordsK` on the shape keys, which give at the shape key of every subterm its
expansion and the turn coordinates of its word nodes over the word program of the expression; so the labels are fixed
before any input. The keys, their bounds and the coordinates of the table entries are those of the route
(`locKeysR_spec`, `leafKeysR_spec`, `turnCoords_table`), the labels of the route are disjoint (`strip_disj`,
`leaf_disj`), and the windows agree at the tokens of the leaves and of the local coupons where their letters carry
names of the datum and the base holds the windows of the typed program (`portsAgree_envL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB lensOf WInfo wIsB windowsOf nameLetterProgram)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  SmallToks ntok WRes wgRsBits colBits plBits pcolBits svColBits NoDupRef)

section RouteCA

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {nms : List ℕ} {dimOf : ℕ → ℕ} {Vt : Type} [Fintype Vt]
  [DecidableEq Vt] {L : ExactFieldPresentation} [StarRing L.K]
  {Cd : EvenDatumCore K' e' nms dimOf} {TDd : EvenDatumCore K' e' (typedNames Vt nms) (typedDimOf dimOf)}
  {fd : ℂ → L.K} {cj : L.K →+* L.K} {sV : Letter → Equiv.Perm Vt} {laws : (TDd.datum fd cj).Laws}
  {B : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K}
  {M : MoritaLines (TDd.datum fd cj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (Cd.datum fd cj).signature (u.map Cd.lo) (v.map Cd.lo))}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws B M rail table TR NT₀ states) (railT : Letter → Bool)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

without_info_trees
open scoped Notation.RTr_2
without_info_trees
open scoped Notation.R0r_2
without_info_trees
open scoped Notation.HV_2
without_info_trees
open scoped Notation.TL_2
without_info_trees
open scoped Notation.XR_2
without_info_trees
open scoped Notation.KR_2
without_info_trees
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated P₀) P₀
  (turnsZ z) (valZ z) isLeafO c
without_info_trees
open scoped Notation.CUP_2
without_info_trees
set_option hygiene false in
local notation "KmaxR" => RI.leafNVR railT + KT * RI.leafNWR railT + KT + 1
without_info_trees
open scoped Notation.UW_2

variable (hreaders : ∀ l a, (RTr).readerCount ((TL).lo l a) = (R0r).readerCount a)
  (un : Fin (RTr).letters → Fin (R0r).letters) (hun : ∀ x, (RTr).readerCount x = (R0r).readerCount (un x))
  (act : HV → (RTr).Perms → (RTr).Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl (R0r) HV d × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok (RTr) × (HV × HV))))
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr) HV)))
    (wgRsBits (aToksBits (RTr) HV) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (R0r) HV d × (WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))) ×
      List (Tok (RTr) × (HV × HV)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (prodBitEncoding (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr)
      HV))
      (aToksBits (RTr) HV))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin (R0r).signature.coupons → Bool) {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr (R0r).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R0r) (d := d)))
  (code : (RTr).Perms ↪ Fin d) {d₀ : ℕ} (code₀ : (R0r).Perms ↪ Fin d₀) (PT : DecoProgram) {N : ℕ}
  (DZ : (Fin N → Fin d) → DecoReading (RTr)) (hunlo : ∀ l a, un ((TL).lo l a) = a)
  (hS : (TL).ActsOnSorts (R0r).readerCount hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : (RTr).Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    (TL).word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift (TL) un PT (DZ z) a b))
  (mvProgram : ATokMoveEP (TL) (R0r).readerCount hreaders un hun act (wenvLBits Tb LB Gl (R0r) HV d))
  (A : (Fin N → Fin d) → LiftSelAlg (R0r).letters (R0r).readerCount (RTr).Perms HV
    ((TL).moveSel (R0r).readerCount hreaders))
  (tm : (z : Fin N → Fin d) → (A z).Sel → DecoSel (RTr) (RTr).Perms)
  (sliceLP : Program (WEnvL Tb Gl (R0r) HV d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB)
    (listBitEncoding ctokenBits))

without_info_trees
open scoped Notation.EL_2
without_info_trees
open scoped Notation.ALZ
without_info_trees
open scoped Notation.ILF_2
without_info_trees
open scoped Notation.IXF_2

without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run
  (((c, P₀), List.ofFn z), bZ z)


without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => EvenProg.routeShapeProgram Tb LB Gl (R0r) HV d (KmaxR) (RI.leafKOR railT) code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d)

without_info_trees
open scoped Notation.WkR

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    railT) KT KR UW

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR railT) (RI.leafNVR railT) (RI.leafNWR railT) KT (RI.leafKOR railT) KR UW expK coordsK

without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  lift ty lmatL

without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  (A z) prowL KT

without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin (RTr).letters, Fin ((RTr).readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a))

without_info_trees
set_option hygiene false in
local notation "EvR" => routeCoreEval (R0r) d (TL) (R0r).readerCount hreaders Pt WkR RI.closeL RI.localL RI.stripL LHK
    SHZ PHK

without_info_trees
open scoped Notation.E0_2

without_info_trees
set_option hygiene false in
local notation "WS" => withStrips (routeCoreLabelsM Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act
    leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀ mvProgram sliceLP Pt
      locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr KT UNL (termToksProgram (RTr) HV) inLP hr0 hdir (KmaxR) (RI.leafKOR railT)
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead

without_info_trees
open scoped Notation.P0

without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => tokOfBlock carriesC (isLeafC RI.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR RI.leafL nC carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR RI.leafL nC carriesC)
  (coreWidth M.blocks (coreDirN Pt) nC) P0

without_info_trees
open scoped Notation.OUT_2


set_option maxHeartbeats 500000 in
open Classical in
/-- **The core-read facts of a visited island core at the route of the data** (Lemmas 14.36 and 14.37;
`routeCoreReadPlaces` at the route): at the untyped expansion, the lifted and typed letters, the labels, the word
coordinates, the keys and the decoded windows of the route, the typed program and the oracle of the route
(`routeOracleExt`) and the bounds `keyK`, `leafNVR`, `leafNWR`, `leafKOR`, when the tokens of the leaves and of the
local coupons and the port words of the leaves carry names of the datum, the bases hold the windows and the oracle
table of the typed program, the kinds fit at the word nodes, the entries of the table read in runs, and the
coordinates of the local and leaf entries are bounded by `KT`. The bases at the tuples are those of the frames of the
walk at the lifts (`baseOK_of_envL`), and the bound of the core is `coordsLeOff_islandCore`. -/
theorem routeCoreLeafReads_routeC_alg
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
    (KT : ℕ)
    (hrL : ∀ a, (R0r).readerCount a ≤ d)
    (wt : Λ → ℕ)
    (Cons : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e → Prop)
    (lift : Fin (R0r).letters → HV)
    (ty : List (Fin (R0r).letters) → HV → List (Fin (RTr).letters))
    (lmatL : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e → (RTr).Perms → HV → M.LMat)
    (prowL : HV → ∀ {u v : List (Fin (R0r).letters)} (e : RExpr (R0r).signature u v),
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (RTr).Perms (R0r).readerCount e →
      (RTr).Perms → HV → ∀ tv : List (Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a)), tv.map Sigma.fst = v → Fin
        M.blocks →
        M.PRow)
    (inLP : Program (VisitIn (RTr) (EL × ℕ) (List (Tok (RTr) × (HV × HV))) HV) (List (Σ a : Fin (R0r).letters, Fin
      ((R0r).readerCount a)))
      (vilBits (R := RTr) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB) (aToksBits (RTr) HV) HV) (lettersBits
        (R0r).readerCount))
    {r : ℕ}
    (hr0 : 0 < r)
    (hdir : coreDirN Pt + 1 ≤ r)
    (σ₀ : HV)
    (ξIn : CoreShape (KmaxR) (RI.leafKOR railT))
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program I (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))))
    (valsS : List (Fin r))
    (stripLab : (x : I) → ℕ → (Fin N → Fin d) → Fin r)
    (stripQ : Program ((I × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (stripRead : ∀ x p (a : Fin N → Fin d), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)
    (x : I)
    (c : CExpr (R0r).signature)
    (turnsZ : (Fin N → Fin d) → List (ℕ × DecoSel (R0r) ℕ))
    (valZ : (Fin N → Fin d) → ℕ → (RTr).Perms)
    (isLeafO : ℕ → Bool)
    (P₀ : DecoProgram)
    (b₀ : EvenProg.TDBase Tb Gl)
    (henv₀ : envInP.run (x, []) = (((c, P₀), []), b₀))
    {D : (Fin N → Fin d) → Prop}
    (bZ : (Fin N → Fin d) → EvenProg.TDBase Tb Gl)
    (HoutL : (z : Fin N → Fin d) → CExpr (R0r).signature → List (Fin d) → ℕ → HV → (A z).Sel → (A z).Sel)
    (isIslandC : CExpr (R0r).signature → Bool)
    (hisl : ∀ s : CExpr (R0r).signature, islandTokProgram.run s.tokens = isIslandC s)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act leafRP leafOP
      islandColP islandTokProgram
      carriesC eI envInP (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀
        mvProgram PT DZ (A)
        tm Cw ew x (List.ofFn z) c P₀ (bZ z) z HoutL
      isIslandC)
    (v₀ : RowVisit (R0r).signature HV (Fin N → Fin d) (fun z => (A z).Sel) d)
    (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1)
    (hy₀ : ∀ z, v₀.y z = List.ofFn z)
    (hσ₀ : ∀ z, v₀.σ z = (A z).lit [])
    {vR : RowVisit (R0r).signature HV (Fin N → Fin d) (fun z => (A z).Sel) d}
    {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC (TL) (XR) (eraseDecorated P₀)) (EvenProg.outPC (TL) (XR) (eraseDecorated
      P₀))
      (eraseDecorated P₀) (A) HoutL carriesC isIslandC v₀ vR q)
    {cl U : CExpr (R0r).signature}
    (hn : vR.node = .comp cl U)
    (hI : isIslandC (.comp cl U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt q vR.node) = vR.node.tokens)
    (SHZ : (z : Fin N → Fin d) → CExpr (R0r).signature → CExpr (R0r).signature → CExpr (R0r).signature →
      CExpr (R0r).signature → List (Fin d) → ℕ → HV → (RTr).Perms → HV → (A z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    {β nC : ℕ}
    (hcoreK : SymPlGH.Record.Direct.IslandCoreCK RI.closeL RI.localL RI.stripL RI.leafL (.comp cl U))
    (hpw : ProbeWords (eraseDecorated P₀) (isLocalC RI.closeL RI.localL) (isStripC RI.stripL) (.comp cl U))
    (hties : ∀ (s' : CExpr (R0r).signature) (q' v' : ℕ), EvenProg.SubAt c 0 0 s' q' v' → isLeafC RI.leafL s' = true →
      LeafTie (eraseDecorated P₀) s')
    (hwalk : (isLeafC RI.leafL (.comp cl U) || occReadNode carriesC cl U) = false)
    (hPT : PT = typedDecoProgram (TL) (XR).letterOf (routeTypedLetter nms sV) P₀)
    (hlit : ∀ z, tm z ((A z).lit []) = DecoSel.lit (retypeSel (TL) (R0r).readerCount hreaders []))
    (hdenA : ∀ z σ, (A z).den σ = untypeSel (R0r).readerCount un hun (DecoSel.den PT (DZ z) (tm z σ)))
    (hndA : ∀ z σ, NoDupRef (tm z σ))
    (htmT : ∀ z k σ, tm z ((A z).take k σ) = ((ALZ z).take k ⟨tm z σ, hndA z σ⟩).1)
    (htmD : ∀ z k σ, tm z ((A z).drop k σ) = ((ALZ z).drop k ⟨tm z σ, hndA z σ⟩).1)
    (hact : ∀ g, act 1 g = g)
    (hc : ∃ (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated P₀) c = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l))
    (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (hleafL : ∀ l, leafLP.run l = RI.leafL l)
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC RI.closeL RI.localL f = false →
      isStripC RI.stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt HV (RTr).Perms) (σ : (A z).Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt q f, v, off, st, encTyped (TL) un (EZ z).2.1.2 (tm z σ))))
            col) x =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col x)
    (hKn : ∀ z, D z → 6 * PT.length + 3 ≤ 20 * ((wenvLBits Tb LB Gl (R0r) HV d).size (EZ z) + K1) + 6)
    (ok : HV → Fin M.blocks → Prop)
    (hcount : ∀ ξ' : CoreShape (KmaxR) (RI.leafKOR railT), shapeCount (R0r).readerCount d ξ' ≤ r)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : HV)) 0)
    (hlenY : ∀ z, D z → (vR.y z).length = nVars (.comp cl U))
    (hsvR : ∀ z, D z → ((A z).den (OUT z)).length = outLenC (eraseDecorated P₀) (.comp cl U))
    (mate : ∀ x : Letter, sV (x.1, !x.2) = (sV x)⁻¹)
    (hKTloc : RI.locTR railT ≤ KT)
    (loT : Letter → Fin (RTr).letters)
    (hkinds : ∀ z, D z → KindsFitC (TL) (XR) (eraseDecorated P₀) (turnCoords (XR) (CUP) (eraseDecorated P₀))
      (routeTypedLetter nms sV) loT hreaders (turnsZ z) P₀ 1 c 0)
    (hotab : ∀ z, D z → (bZ z).2.2.1 = tdOTabMix (TL) (XR).letterOf hreaders P₀
      ((turnsZ z).map fun p => (p.1, p.2.map (valZ z))) (wordLeftOffsets (TL) (XR) (eraseDecorated P₀) c)
      (wordLeafFlags isLeafO c))
    (htabR : ∀ l u v e, RI.keptTable l u v = some e →
      (isLeafO l = false → ReadsInRunAt (TL) e) ∧ (isLeafO l = true → ∃ Z, LeafReads (TL) (XR).letterOf e Z))
    (hlet : ∀ z, D z → WordNodesFit (TL) (XR) (eraseDecorated P₀) (fun _ J off => NodeLetterFit (XR) (eraseDecorated P₀)
      (turnCoords (XR) (CUP) (eraseDecorated P₀)) (turnsZ z) P₀ J off) 1 c 0)
    (honeL : ∀ z, D z → WordNodesFit (TL) (XR) (eraseDecorated P₀) (fun _ J off => leafFlagOf isLeafO J = true →
      RefsOneLetter P₀ (((turnsZ z).lookup off).getD (.lit []))) 1 c 0)
    (hleafT : ∀ s' q v (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ), EvenProg.SubAt c 0 0 s' q v →
      isLeafC RI.leafL s' = true → LeafTie (eraseDecorated P₀) s' →
        CExpr.expandVars (XR) (eraseDecorated P₀) s' = some (E, ps) → WordCoordsLe (RI.routeWP railT P₀) KT s')
    (hnPW : ∀ s' q v, EvenProg.SubAt c 0 0 s' q v → isLeafC RI.leafL s' = true →
      ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s', (∀ a ∈ p.1, a.1 ∈ nms) ∧ ∀ a ∈ p.2, a.1 ∈ nms)
    (hnTok : ∀ s' q v, EvenProg.SubAt c 0 0 s' q v →
      (isLeafC RI.leafL s' = true ∨ isLocalC RI.closeL RI.localL s' = true) →
      ∀ t ∈ s'.tokens, TokNamed nms (eraseDecorated P₀) t)
    (hwins₀ : b₀.2.1 = windowsOf KR (eraseDecorated (typedDecoProgram (TL) (XR).letterOf (routeTypedLetter nms sV) P₀)))
    (hwinsZ : ∀ z, D z →
      (bZ z).2.1 = windowsOf KR (eraseDecorated (typedDecoProgram (TL) (XR).letterOf (routeTypedLetter nms sV) P₀)))
    (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr (R0r).signature u v) × List ℕ))
    (coordsK : List CToken × List (Word × Word) → List ℕ)
    (hexp : ∀ s : CExpr (R0r).signature,
      expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars (XR) (eraseDecorated P₀) s)
    (hco : ∀ s : CExpr (R0r).signature,
      coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) (XR) (RI.routeWP railT P₀) s) :
    CoreEvalTables WkR EvR D RI.closeL (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) KT s off)
      (coreLTL code hrL (eraseDecorated P₀) (RI.routeWP railT P₀) Pt (XR) wt Cons lift ty lmatL (coreTwistOf code))
      (corePTL code hrL (eraseDecorated P₀) (RI.routeWP railT P₀) Pt (XR) wt Cons prowL (coreTwistOf code)) ∧
    CoreReadPlaces WkR EvR ok D (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL nC carriesC
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) KT s off)
      (fun t => (SHP).run (E0, (t, 1)))
      (fun t => descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U)) t)
      (fun blk col => dirDescPos ((WS).dirP.run x) (EvenProg.rootAt q (.comp cl U)) (TOB blk) col)
      TOB ((WS).readP.run x) (WS).valsProgram.run ((WS).labR x) ((WS).dirP.run x) ((WS).labD x) hdir P0 ∧
    CoreReadShapes WkR EvR D (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL nC carriesC
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) KT s off)
      (fun t => (SHP).run (E0, (t, 1))) TOB (EvenProg.rowCoreVisit WkR vR) cl U (q + cl.tokens.length) β ∧
    (∀ z, D z → oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) KT cl vR.off =
      oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off) ∧
    (∀ w tv st, CoreReachedAt WkR EvR RI.leafL nC carriesC P0 (w, tv, st) →
      coreKind (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL w.row.node = .leaf → ∀ z, D z →
        oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) KT w.row.node w.row.off =
          oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) w.row.node w.row.off) ∧
    (∃ k : Fin ((KmaxR) + 1), (SHP).run (E0, (q + cl.tokens.length - 1, vR.ρ)) = .closure k ∧
      ∀ z, D z → ((vR.y z).take (nVars cl) ++ oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) KT cl vR.off).length = k) ∧
    (ξIn = CoreShape.inLetter →
      inLP = EvenProg.routeInFrLP Tb LB Gl (R0r) HV d (aToksBits (RTr) HV)
        (routeSitesLP Tb LB Gl (R0r) d (TL) un act code₀ locLP stripLP K1) mvProgram
        (R0r).readerCount UNL (RI.leafKOR railT) (termToksProgram (RTr) HV) →
      ∃ dsc, ((WS).readP.run x)[descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U))
        (EvenProg.rootAt q (.comp cl U))]? = some dsc ∧ ∀ z, D z → ∀ s, (A z).den (vR.σ z) = [s] →
          ((WS).labR x dsc z : ℕ) = valueCode (R0r).readerCount d ξIn (coreInValue (d := d) s)) ∧
    ∀ k : Fin ((KmaxR) + 1), (SHP).run (E0, (q + cl.tokens.length - 1, vR.ρ)) = .closure k →
      ∃ dsc, ((WS).readP.run x)[descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U))
        (q + cl.tokens.length - 1)]? = some dsc ∧ ∀ z, D z →
          ((vR.y z).take (nVars cl) ++ oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off).length = k →
          ((WS).labR x dsc z : ℕ) = valueCode (R0r).readerCount d (CoreShape.closure (Omax := RI.leafKOR railT) k)
            (coreClosureValue (EvenProg.rowCoreVisit WkR vR) cl
              (oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off) z) := by
  obtain ⟨hKLE, hKLEW, hKT⟩ := RI.locKeysR_spec railT
  have hBd : ∀ z, D z → EvenProg.BaseOK Tb Gl PT (DZ z) (lensOf PT)
      ((fun z => if h : D z then (frames z h).vals else []) z) ((fun z => if h : D z then (frames z h).K else 1) z)
        (bZ z) := by
    intro z hz
    simp only [hz, ↓reduceDIte]
    have h := EvenProg.baseOK_of_envL Tb Gl (LB := LB) (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
      code₀ (frames z hz).he
      (frames z hz).hctx (frames z hz).hC (frames z hz).hsl (frames z hz).hK
    rwa [show (frames z hz).lens = lensOf PT from (frames z hz).hC.1] at h
  obtain ⟨E0c, ps0c, hE0c⟩ := id hc
  have hcapP : ∀ w, wordPerm (TL).σ ((WordNode.dualWord w ++ w).map (XR).letterOf) = 1 := fun w => by
    rw [List.map_append, wordPerm_append, wordPerm_dualWord (T := (TL)) (lo := (XR).letterOf)
      (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) w, mul_inv_cancel]
  have hturnsD : ∀ z, D z → ∀ off, EvenProg.otAt (bZ z).2.2.1 off = DecoSel.tokens ((OZR) z off) :=
    fun z hz off => by
      rw [hotab z hz]
      exact otAt_oracleExt (otAt_tdOTabMix_route (TL) (XR) (eraseDecorated P₀) _ hreaders P₀ (turnsZ z) (valZ z)
        isLeafO c (wordNodesFit_routeNodeLifts (TL) (XR) (eraseDecorated P₀) P₀ (turnsZ z) (valZ z) isLeafO (CUP)
          (letterCapOf (R := Cd.datum fd cj) Cd.lo (Cd.lo_dual_datum (f := fd) (conj := cj))) railT (fun _ => rfl)
          (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _ a) hcapP htabR c 1
          0 hE0c (hlet z hz) (honeL z hz))) off
  have hfitOD : ∀ z, D z → OracleFits (RI.routeWP railT P₀) (decoAlg PT (DZ z)) ((OZR) z) (fun _ _ => True) c 0 :=
    fun z hz => by
      subst hPT
      exact oracleFits_routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated P₀) P₀ (turnsZ z)
        (valZ z) isLeafO c (DZ z) hE0c (hkinds z hz)
  have hcoreF : IslandCoreC RI.closeL RI.localL RI.stripL RI.leafL (.comp cl U) :=
    EvenProg.islandCoreC_of_islandCoreCK hcoreK
  obtain ⟨vJ, hJ⟩ := hv.subAt
  rw [hv₀, hn] at hJ
  obtain ⟨Ec, psc, hEc⟩ := EvenProg.SubAt.expands hJ hc
  have hwco : CoordsLeOff (RI.routeWP railT P₀) KT RI.stripL (.comp cl U) :=
    coordsLeOff_islandCore (XR) (letterCupOf (R := Cd.datum fd cj) Cd.lo (Cd.lo_dual_datum (f := fd) (conj := cj)))
      (eraseDecorated P₀) (P := fun s' => ∃ q' v', EvenProg.SubAt c 0 0 s' q' v')
      (fun l u v x hl hx => (hKT l hl u v x hx).trans hKTloc)
      (fun s' E ps hP hl ht hx => hP.elim fun q' h => h.elim fun v' hs => hleafT s' q' v' E ps hs hl ht hx)
      RI.strip_disj hcoreF hpw hEc
      (fun s' q' v' h => ⟨_, _, SymPlGH.Evaluation.Odd.Record.subAt_trans hJ
        (SymPlGH.Evaluation.Odd.Record.subAt_place _ _ h)⟩)
  have hKLEK : ∀ k ∈ RI.locKeysR railT, k.2.1.length ≤ KR ∧ k.2.2.length ≤ KR := fun k hk =>
    ⟨(hKLEW k hk).1.trans (RI.locWR_le_keyK railT), (hKLEW k hk).2.trans (RI.locWR_le_keyK railT)⟩
  have hfin : ∀ (s' : CExpr (Cd.datum fd cj).signature) (q' v' : ℕ), EvenProg.SubAt c 0 0 s' q' v' →
      isLeafC RI.leafL s' = true → LeafTie (eraseDecorated P₀) s' →
      ∀ (E : Σ u v, OExpr (Cd.datum fd cj).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated P₀) s' = some (E, ps) →
      shapeKey (eraseDecorated P₀) s' ∈ RI.leafKeysR railT ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s',
        p.1.length ≤ KR ∧ p.2.length ≤ KR) ∧ nVars s' ≤ RI.leafNVR railT ∧ nWord s' ≤ RI.leafNWR railT ∧
          E.2.1.length ≤ RI.leafKOR railT := by
    intro s' q' v' hs hl ht E ps hx
    obtain ⟨h1, h2, h3⟩ := RI.leafKeysR_spec railT (eraseDecorated P₀) s' (hnPW s' q' v' hs hl) hl ht E ps hx
    exact ⟨h1, fun p hp => ⟨(h2 p hp).1.trans (RI.leafWR_le_keyK railT),
      (h2 p hp).2.trans (RI.leafWR_le_keyK railT)⟩, h3⟩
  have hwpT : ∀ l s' t e, (XR).table l (portWordAt (eraseDecorated P₀) s') (portWordAt (eraseDecorated P₀) t) =
      some e → RI.routeWP railT P₀ (.table l s' t) = readSlots e := fun l s' t e he =>
    turnCoords_table l s' t e he
  have hagL : ∀ z, D z → ∀ f' g q' v', EvenProg.SubAt c 0 0 (.comp f' g) q' v' →
      isLocalC RI.closeL RI.localL f' = true → ∀ t ∈ f'.tokens,
        EvenProg.PortsAgree KR ((UW).run (EZ z)) (windowsOf KR (eraseDecorated P₀)) t :=
    fun z hz f' g q' v' hs hl t ht => portsAgree_envL LB (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd)
      code act code₀ (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) (routeTypedLetter_dual TDd fd cj sV Cd mate)
      (hwinsZ z hz) (routeDecProgram_run nms sV) t (hnTok f' q' v' (EvenProg.SubAt.compL hs) (Or.inr hl) t ht)
  have hagF : ∀ z, D z → ∀ s' q' v', EvenProg.SubAt c 0 0 s' q' v' → isLeafC RI.leafL s' = true →
      ∀ t ∈ s'.tokens, EvenProg.PortsAgree KR ((UW).run (EZ z)) (windowsOf KR (eraseDecorated P₀)) t :=
    fun z hz s' q' v' hs hl t ht => portsAgree_envL LB (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd)
      code act code₀ (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) (routeTypedLetter_dual TDd fd cj sV Cd mate)
      (hwinsZ z hz) (routeDecProgram_run nms sV) t (hnTok s' q' v' hs (Or.inl hl) t ht)
  have hag₀ : ∀ s' q' v', EvenProg.SubAt c 0 0 s' q' v' →
      (isLeafC RI.leafL s' = true ∨ isLocalC RI.closeL RI.localL s' = true) →
      ∀ t ∈ s'.tokens, EvenProg.PortsAgree KR ((UW).run E0) (windowsOf KR (eraseDecorated P₀)) t :=
    fun s' q' v' hs h t ht => portsAgree_envL LB (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd)
      code act code₀ (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) (routeTypedLetter_dual TDd fd cj sV Cd mate)
      hwins₀ (routeDecProgram_run nms sV) t (hnTok s' q' v' hs h t ht)
  have H5 := routeCoreLeafReads_alg (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := R0r) (H := HV) (d := d) (T := (TL))
    (readers := (R0r).readerCount) (hreaders := hreaders) (un := un) (hun := hun) (act := act) (leafRP := leafRP)
    (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokProgram) (carriesC := carriesC) (eI := eI)
    (envInP := envInP) (X := (XR)) (letterP := (nameLetterProgram nms)) (letter_run := (routeLetter_val Cd))
    (code := code) (code₀ := code₀) (mvProgram := mvProgram) (PT := PT) (DZ := DZ) (hunlo := hunlo) (hS := hS) (hconsZ := hconsZ)
      (A := A) (tm := tm)
    (sliceLP := sliceLP) (Pt := Pt) (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP) (K0 := K0) (K1 := K1)
    (Cw := Cw) (ew := ew) (stripVPL := stripVPL) (hr := hr) (hrL := hrL) (wt := wt)
    (wp := (RI.routeWP railT P₀)) (Cons := Cons) (lift := lift) (ty := ty) (lmatL := lmatL) (prowL := prowL)
    (KLE := (RI.locKeysR railT)) (KLF := (RI.leafKeysR railT)) (NV := (RI.leafNVR railT)) (NW := (RI.leafNWR railT))
    (KTk := KT) (KO := (RI.leafKOR railT)) (KW := KR) (uW := UW) (inLP := inLP) (hr0 := hr0)
    (hdir := hdir) (Kmax := (KmaxR)) (Omax := (RI.leafKOR railT)) (σ₀ := σ₀) (ξIn := ξIn) (dD := dD) (sP := sP)
    (valsS := valsS) (stripLab := stripLab) (stripQ := stripQ) (stripRead := stripRead) (x := x) (c := c) (P₀ := P₀)
    (b₀ := b₀) (henv₀ := henv₀) (bZ := bZ) (HoutL := HoutL) (isIslandC := isIslandC) (hisl := hisl) (frames := frames)
    (v₀ := v₀) (hv₀ := hv₀) (hoff₀ := hoff₀) (hρ₀ := hρ₀) (hy₀ := hy₀) (hσ₀ := hσ₀) (hv := hv) (hn := hn) (hI := hI)
    (hslice := hslice) (SHZ := SHZ) (hcoreK := hcoreK) (hties := hties) (nC := nC) (β := β)
    (hdisjS := RI.strip_disj) (hwalk := hwalk)
    (valsZ := (fun z => if h : D z then (frames z h).vals else [])) (tl := (routeTypedLetter nms sV)) (hPT := hPT)
    (hmate := (routeLifted_σ_lo_dual TDd fd cj sV Cd mate)) (hdual := (routeTypedLetter_dual TDd fd cj sV Cd mate))
    (KsZ := (fun z => if h : D z then (frames z h).K else 1)) (OZ := (OZR)) (hB := hBd)
    (hturns := hturnsD)
    (hO := (fun z off => noDupRef_routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated P₀) P₀
      (turnsZ z) (valZ z) isLeafO c off))
    (hlit := hlit) (hdenA := hdenA) (hndA := hndA) (htmT := htmT) (htmD := htmD)
    (hact := hact) (hc := hc) (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (hdisjF := RI.leaf_disj)
    (hsv := hsv) (hwpT := hwpT) (expK := expK) (coordsK := coordsK) (hexp := hexp) (hco := hco)
    (hKLE := hKLE) (hKLEK := hKLEK)
    (hKT := fun l hl u v e he => (hKT l hl u v e he).trans hKTloc) (hagL := hagL)
    (hagF := hagF) (hfin := hfin) (hKn := hKn) (ok := ok) (hcount := hcount) (hag₀ := hag₀) (hlen₀ := hlen₀)
    (hlenY := hlenY) (hfitO := hfitOD) (hwco := hwco)
    (hleafK := (fun s' q' v' hs hl ht E ps hE => hleafT s' q' v' E ps hs hl ht hE))
    (hKmax := Nat.le_succ _) (hOmax := le_rfl) (hsvR := hsvR)

  obtain ⟨vJ', vbZ, stZ, σZ, hJ', hpcLt, hII⟩ := routeCoreIslandInputs_alg (Tb := Tb) (LB := LB) (Gl := Gl)
    (R₀ := R0r) (H := HV) (d := d) (T := (TL)) (readers := (R0r).readerCount) (hreaders := hreaders) (un := un)
    (hun := hun) (act := act) (leafRP := leafRP) (leafOP := leafOP) (islandColP := islandColP)
    (islandTokProgram := islandTokProgram) (carriesC := carriesC) (eI := eI) (envInP := envInP) (X := (XR))
    (letterP := (nameLetterProgram nms)) (letter_run := (routeLetter_val Cd)) (code := code) (code₀ := code₀)
    (mvProgram := mvProgram) (PT := PT) (DZ := DZ) (hunlo := hunlo) (hS := hS) (hconsZ := hconsZ) (A := A) (tm := tm)
    (sliceLP := sliceLP) (locLP := locLP) (stripLP := stripLP) (K1 := K1) (Cw := Cw) (ew := ew) (KT := KT)
    (Omax := RI.leafKOR railT) (x := x) (c := c) (P₀ := P₀) (D := D) (bZ := bZ) (HoutL := HoutL)
    (isIslandC := isIslandC) (frames := frames) (v₀ := v₀) (hv₀ := hv₀) (hoff₀ := hoff₀) (hρ₀ := hρ₀) (hy₀ := hy₀)
    (hσ₀ := hσ₀) (vR := vR) (q := q) (hv := hv) (cl := cl) (U := U) (hn := hn) (hI := hI) (hslice := hslice)
    (closeL := RI.closeL) (localL := RI.localL) (stripL := RI.stripL)
    (valsZ := fun z => if h : D z then (frames z h).vals else []) (tl := routeTypedLetter nms sV) (hPT := hPT)
    (hmate := routeLifted_σ_lo_dual TDd fd cj sV Cd mate) (hdual := routeTypedLetter_dual TDd fd cj sV Cd mate)
    (KsZ := fun z => if h : D z then (frames z h).K else 1) (OZ := (OZR)) (hB := hBd) (hturns := hturnsD)
    (hO := fun z off => noDupRef_routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated P₀) P₀
      (turnsZ z) (valZ z) isLeafO c off)
    (hlit := hlit) (hdenA := hdenA) (hndA := hndA) (htmT := htmT) (htmD := htmD) (hc := hc) (hlocL := hlocL)
    (hstripL := hstripL) (hKn := hKn)
  have hLab := routeCoreLabelsM_reads (N := N) (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := R0r) (H := HV) (d := d)
    (T := (TL))
    (readers := (R0r).readerCount) (hreaders := hreaders) (un := un) (hun := hun) (act := act) (leafRP := leafRP)
    (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokProgram) (carriesC := carriesC) (eI := eI)
    (envInP := envInP) (X := (XR)) (letterP := (nameLetterProgram nms)) (letter_run := (routeLetter_val Cd))
    (code := code) (code₀ := code₀) (mvProgram := mvProgram) (sliceLP := sliceLP) Pt locLP stripLP leafLP K0 K1 Cw ew LOCP LEAFP
    stripVPL hr KT UNL (termToksProgram (RTr) HV) inLP hr0 hdir (KmaxR) (RI.leafKOR railT)
    (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT) (RI.locKeysR railT) coordsK)
    (routeWordLenProgram Tb LB Gl (R0r) d) σ₀ ξIn dD x c P₀ b₀ henv₀ isIslandC hisl hlocL hstripL hleafL
  have hyV := EvenProg.rowVisit_mem_visitedCores hv hn hI σ₀
  rw [hv₀, hρ₀] at hyV
  refine ⟨H5.1, H5.2.1, H5.2.2.1, H5.2.2.2.1, H5.2.2.2.2.1, H5.2.2.2.2.2, fun hξ hinL => ?_, fun k hk => ?_⟩
  · subst hξ hinL
    obtain ⟨h1, -, h3⟩ := coreHead_places _ sP valsS stripLab stripQ stripRead x c 1 σ₀ hLab.1 _ hLab.2 hyV _ _
      (mem_coreReadDescs_head _ _ _ _ _ _ _ _).1
    refine ⟨_, h1, fun z hz s hs => ?_⟩
    rw [h3]
    have hmv : mvProgram.run ((EZ z), ((stZ z).2.1, (permLift (EvenProg.inPC (TL) (XR) (eraseDecorated P₀) (.comp cl U))
        (stZ z).1, encTyped (TL) un (EZ z).2.1.2 (tm z (σZ z))))) = encTyped (TL) un (EZ z).2.1.2 (tm z (vR.σ z)) := by
      have h := (frames z hz).ops.mv_enc (stZ z).2.1
        (permLift (EvenProg.inPC (TL) (XR) (eraseDecorated P₀) (.comp cl U)) (stZ z).1) (σZ z) trivial
      beta_reduce at h
      rw [← (frames z hz).he] at h
      rw [← (hII z hz).2.2.2.2]
      exact h
    obtain ⟨s', hs1, hs2⟩ := (hII z hz).2.2.1 (vR.σ z)
    exact EvenProg.routeKqInFr (hr0 := hr0) hpcLt (hII z hz).1 rfl hJ' rfl s
      ⟨s', by first | (rw [hmv]; exact hs1) | (erw [hmv]; exact hs1), by rw [hs2, hs]⟩ (hcount _)
  · obtain ⟨h1, -, h3⟩ := coreHead_places _ sP valsS stripLab stripQ stripRead x c 1 σ₀ hLab.1 _ hLab.2 hyV _ _
      (mem_coreReadDescs_head _ _ _ _ _ _ _ _).2
    dsimp only at h1 h3
    rw [hk] at h1 h3
    refine ⟨_, h1, fun z hz hlen => ?_⟩
    rw [h3]
    cases cl with
    | table l s₁ t₁ =>
        have h := EvenProg.routeKqCl (Wk := WkR) (unL := UNL) (tokP := termToksProgram (RTr) HV)
          (Kmax := (KmaxR)) (Omax := RI.leafKOR railT) (hr0 := hr0) (EvenProg.rowCoreVisit WkR vR) rfl hpcLt
          (hII z hz).1 rfl (hII z hz).2.1 hJ' (by simp only [isLocalC, hcoreK.1, Bool.true_or]) hlocL hstripL hleafL
          (decoAlg PT (DZ z)) ((OZR) z) (hII z hz).2.2.2.1 k (by rw [H5.2.2.2.1 z hz]; exact hlen) (hcount _) inLP
        rw [H5.2.2.2.1 z hz] at h
        exact h
    | _ => exact hcoreK.elim

end RouteCA

section RouteC

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {nms : List ℕ} {dimOf : ℕ → ℕ} {Vt : Type} [Fintype Vt]
  [DecidableEq Vt] {L : ExactFieldPresentation} [StarRing L.K]
  {Cd : EvenDatumCore K' e' nms dimOf} {TDd : EvenDatumCore K' e' (typedNames Vt nms) (typedDimOf dimOf)}
  {fd : ℂ → L.K} {cj : L.K →+* L.K} {sV : Letter → Equiv.Perm Vt} {laws : (TDd.datum fd cj).Laws}
  {B : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K}
  {M : MoritaLines (TDd.datum fd cj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (Cd.datum fd cj).signature (u.map Cd.lo) (v.map Cd.lo))}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws B M rail table TR NT₀ states) (railT : Letter → Bool)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

without_info_trees
open scoped Notation.RTr_2
without_info_trees
open scoped Notation.R0r_2
without_info_trees
open scoped Notation.HV_2
without_info_trees
open scoped Notation.TL_2
without_info_trees
open scoped Notation.XR_2
without_info_trees
open scoped Notation.KR_2
without_info_trees
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated P₀) P₀
  (turnsZ z) (valZ z) isLeafO c
without_info_trees
open scoped Notation.CUP_2
without_info_trees
set_option hygiene false in
local notation "KmaxR" => RI.leafNVR railT + KT * RI.leafNWR railT + KT + 1
without_info_trees
open scoped Notation.UW_3

variable (hreaders : ∀ l a, (RTr).readerCount ((TL).lo l a) = (R0r).readerCount a)
  (un : Fin (RTr).letters → Fin (R0r).letters) (hun : ∀ x, (RTr).readerCount x = (R0r).readerCount (un x))
  (act : HV → (RTr).Perms → (RTr).Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl (R0r) HV d × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok (RTr) × (HV × HV))))
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr) HV)))
    (wgRsBits (aToksBits (RTr) HV) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (R0r) HV d × (WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))) ×
      List (Tok (RTr) × (HV × HV)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (prodBitEncoding (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr)
      HV))
      (aToksBits (RTr) HV))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin (R0r).signature.coupons → Bool) {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr (R0r).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R0r) (d := d)))
  (code : (RTr).Perms ↪ Fin d) {d₀ : ℕ} (code₀ : (R0r).Perms ↪ Fin d₀) (PT : DecoProgram) {N : ℕ}
  (DZ : (Fin N → Fin d) → DecoReading (RTr)) (hunlo : ∀ l a, un ((TL).lo l a) = a)
  (hS : (TL).ActsOnSorts (R0r).readerCount hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : (RTr).Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    (TL).word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift (TL) un PT (DZ z) a b))
  (sliceLP : Program (WEnvL Tb Gl (R0r) HV d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB)
    (listBitEncoding ctokenBits))

without_info_trees
open scoped Notation.EL_3
without_info_trees
open scoped Notation.ALZ_2
without_info_trees
open scoped Notation.ILF_3
without_info_trees
open scoped Notation.IXF_3

without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run
  (((c, P₀), List.ofFn z), bZ z)


without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => EvenProg.routeShapeProgram Tb LB Gl (R0r) HV d (KmaxR) (RI.leafKOR railT) code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d)

without_info_trees
open scoped Notation.WkR_2

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    railT) KT KR UW

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR railT) (RI.leafNVR railT) (RI.leafNWR railT) KT (RI.leafKOR railT) KR UW expK coordsK

without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  lift ty lmatL

without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  (ALZ z) prowL KT

without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin (RTr).letters, Fin ((RTr).readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a))

without_info_trees
set_option hygiene false in
local notation "EvR" => routeCoreEval (R0r) d (TL) (R0r).readerCount hreaders Pt WkR RI.closeL RI.localL RI.stripL LHK
    SHZ PHK

without_info_trees
open scoped Notation.E0_3

without_info_trees
set_option hygiene false in
local notation "WS" => withStrips (routeCoreLabels Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act
    leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀ sliceLP Pt
      locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr KT UNL (termToksProgram (RTr) HV) inLP hr0 hdir (KmaxR) (RI.leafKOR railT)
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead

without_info_trees
open scoped Notation.P0_2

without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => tokOfBlock carriesC (isLeafC RI.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR RI.leafL nC carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR RI.leafL nC carriesC)
  (coreWidth M.blocks (coreDirN Pt) nC) P0

without_info_trees
open scoped Notation.OUT_3


end RouteC

/-! ## At the relifting algebra -/

section RouteCR

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {nms : List ℕ} {dimOf : ℕ → ℕ} {Vt : Type} [Fintype Vt]
  [DecidableEq Vt] {L : ExactFieldPresentation} [StarRing L.K]
  {Cd : EvenDatumCore K' e' nms dimOf} {TDd : EvenDatumCore K' e' (typedNames Vt nms) (typedDimOf dimOf)}
  {fd : ℂ → L.K} {cj : L.K →+* L.K} {sV : Letter → Equiv.Perm Vt} {laws : (TDd.datum fd cj).Laws}
  {B : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K}
  {M : MoritaLines (TDd.datum fd cj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (Cd.datum fd cj).signature (u.map Cd.lo) (v.map Cd.lo))}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws B M rail table TR NT₀ states) (railT : Letter → Bool)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

without_info_trees
open scoped Notation.RTr_2
without_info_trees
open scoped Notation.R0r_2
without_info_trees
open scoped Notation.HV_2
without_info_trees
open scoped Notation.TL_2
without_info_trees
open scoped Notation.XR_2
without_info_trees
open scoped Notation.KR_2
without_info_trees
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated P₀) P₀
  (turnsZ z) (valZ z) isLeafO c
without_info_trees
open scoped Notation.CUP_2
without_info_trees
set_option hygiene false in
local notation "KmaxR" => RI.leafNVR railT + KT * RI.leafNWR railT + KT + 1
without_info_trees
open scoped Notation.UW_4

variable (hreaders : ∀ l a, (RTr).readerCount ((TL).lo l a) = (R0r).readerCount a)
  (un : Fin (RTr).letters → Fin (R0r).letters) (hun : ∀ x, (RTr).readerCount x = (R0r).readerCount (un x))
  (act : HV → (RTr).Perms → (RTr).Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl (R0r) HV d × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok (RTr) × (HV × HV))))
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr) HV)))
    (wgRsBits (aToksBits (RTr) HV) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (R0r) HV d × (WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV))) ×
      List (Tok (RTr) × (HV × HV)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (prodBitEncoding (wgFrBits (liftStBits (RTr) HV) (aToksBits (RTr)
      HV))
      (aToksBits (RTr) HV))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin (R0r).signature.coupons → Bool) {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr (R0r).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R0r) (d := d)))
  (code : (RTr).Perms ↪ Fin d) {d₀ : ℕ} (code₀ : (R0r).Perms ↪ Fin d₀) (loT : Letter → Fin (RTr).letters)
  {Aτ : HV → Matrix (RTr).Reg (RTr).Reg L.K} {τ : HV → Equiv.Perm (Σ t, Fin ((RTr).slots t))}
  (hτ : SlotTwist (TL) Aτ act (R0r).readerCount hreaders τ) {N : ℕ} (D₀Z : (Fin N → Fin d) → DecoReading (R0r))
  (hcountR : ∀ a, (R0r).readerCount (un a) = (RTr).readerCount a) (vZ : (Fin N → Fin d) → ℕ → (RTr).Perms)
  (κ : ℕ → HV) (hunlo : ∀ l a, un ((TL).lo l a) = a)
  (hlo : ∀ x l, loT (routeTypedLetter nms sV x l) = (TL).lo l ((XR).letterOf x))
  (hS : (TL).ActsOnSorts (R0r).readerCount hreaders act) (mate : ∀ x : Letter, sV (x.1, !x.2) = (sV x)⁻¹)
  (sliceLP : Program (WEnvL Tb Gl (R0r) HV d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB)
    (listBitEncoding ctokenBits))

without_info_trees
open scoped Notation.EL_4
without_info_trees
open scoped Notation.PT_2
without_info_trees
open scoped Notation.DZ
without_info_trees
open scoped Notation.HCZ_2
without_info_trees
open scoped Notation.ARZ_2
without_info_trees
open scoped Notation.ILF_4
without_info_trees
open scoped Notation.IXF_4

without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run
  (((c, P₀), List.ofFn z), bZ z)


without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => EvenProg.routeShapeProgram Tb LB Gl (R0r) HV d (KmaxR) (RI.leafKOR railT) code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d)

without_info_trees
open scoped Notation.WkR_3

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    railT) KT KR UW

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR railT) (RI.leafNVR railT) (RI.leafNWR railT) KT (RI.leafKOR railT) KR UW expK coordsK

without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  lift ty lmatL

without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated P₀) (RI.routeWP railT P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  (ARZ z) prowL KT

without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin (RTr).letters, Fin ((RTr).readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a))

without_info_trees
set_option hygiene false in
local notation "EvR" => routeCoreEval (R0r) d (TL) (R0r).readerCount hreaders Pt WkR RI.closeL RI.localL RI.stripL LHK
    SHZ PHK

without_info_trees
open scoped Notation.E0_4

without_info_trees
set_option hygiene false in
local notation "WS" => withStrips (routeCoreLabelsM Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act
    leafRP leafOP
  islandColP islandTokProgram carriesC eI envInP (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀ (moveRtProgram (TL)
    (R0r).readerCount hreaders un hun act) sliceLP Pt
      locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr KT UNL (termToksProgram (RTr) HV) inLP hr0 hdir (KmaxR) (RI.leafKOR railT)
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead

without_info_trees
open scoped Notation.P0_3

without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => tokOfBlock carriesC (isLeafC RI.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR RI.leafL nC carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR RI.leafL nC carriesC)
  (coreWidth M.blocks (coreDirN Pt) nC) P0

without_info_trees
open scoped Notation.OUT_4


end RouteCR

end SymPlGH.Record.Direct
