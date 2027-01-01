module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreReadRouteE
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The core-read facts of the island cores of the route at the walk on the expansion of the route

Lemmas 14.36 and 14.37 (the support at an island core), at the lifts of the
letters (Section 14).

The core-read facts of a visited island core at an entry of the route (`routeCoreLeafReads_routeER`) are stated at the
walk of the cores on the expansion with the leaf entries kept on the words of the leaves. The walk reads the expansion
only through its letters, which the two expansions share, so the facts hold at the walk on the expansion of the route
at its table (`routeCoreLeafReads_routeX`). The shapes of the readings at the tokens do not depend on the lift
(`routeShapeProgram_run_lift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)

section ShapeLift

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Fintype H] [DecidableEq H] {d : ℕ}
  {Kmax Omax : ℕ} {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {locLP stripLP leafLP : Program ℕ Bool NB BB}
  {turnLP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB}
  {wlenP : Program (WEnvL Tb Gl R₀ H d × (ℕ × Bool)) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
    (prodBitEncoding NB BB)) NB}

/-- **The shape of the reading at a token does not depend on the lift.** -/
theorem routeShapeProgram_run_lift (e : WEnvL Tb Gl R₀ H d) (t : ℕ) (ρ ρ' : H) :
    (routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP).run (e, (t, ρ)) =
      (routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP).run (e, (t, ρ')) := by
  simp only [routeShapeProgram, coreShapeProgram_run]

end ShapeLift

end SymPlGH.Evaluation.Odd.Record.EvenProg

namespace SymPlGH.Record.Direct


open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB tableB lensOf WInfo wIsB windowsOf nameLetterProgram)
open SymPlGH.Record.Direct.CutGraph (kPSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  SmallToks ntok WRes wgRsBits colBits plBits pcolBits svColBits NoDupRef letterBits permsBits swBits eBits TDBase)

section RouteX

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
/-- The program of the environment of an entry of the route. -/
local notation "ENVR" => routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL) hreaders (XR)
  (nameLetterProgram nms) (routeLetter_val Cd) (routeTypedLetter nms sV) tlP htl act slot0 loProgram railP hrail leafFlagP
  eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀
without_info_trees
open scoped Notation.FACTS_2
without_info_trees
set_option hygiene false in
/-- The turns of the entry at a tuple. -/
local notation "TZR" => fun z : Fin N → Fin d => entryTurns railP eI exprP PcP phiP sharedP origTP trLabel stripLP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The values of the members of the turns of the entry at a tuple. -/
local notation "VZR" => fun z : Fin N → Fin d => entryVals code (TL) (XR) act railP eI exprP PcP phiP sharedP origTP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The bound of the turn slots of the local and leaf entries of the route. -/
local notation "KTR" => RI.turnKR railT
without_info_trees
set_option hygiene false in
/-- The merged table of the turn slots of the entry at a tuple. -/
local notation "MZR" => fun z : Fin N → Fin d => routeMerged (sharedP.run (x, List.ofFn z)) (PcP.run (x, List.ofFn z))
  (phiP.run (x, List.ofFn z)) railP.run (sharedP.run (x, List.ofFn z)).turns (origTP.run (x, List.ofFn z))
without_info_trees
set_option hygiene false in
/-- The expansion of the route at its table. -/
local notation "XF" => Cd.routeExpansion fd cj railT table
without_info_trees
open scoped Notation.CAP_2
without_info_trees
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated P₀) P₀
  ((TZR) z) ((VZR) z) RI.leafL c
without_info_trees
open scoped Notation.CUP_2
without_info_trees
set_option hygiene false in
local notation "KmaxR" => RI.leafNVR railT + (KTR) * RI.leafNWR railT + (KTR) + 1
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
  (code : (RTr).Perms ↪ Fin d) {d₀ : ℕ} (code₀ : (R0r).Perms ↪ Fin d₀) (loT : Letter → Fin (RTr).letters)
  {Aτ : HV → Matrix (RTr).Reg (RTr).Reg L.K}
  {τ : HV → Equiv.Perm (Σ t, Fin ((RTr).slots t))} (hτ : SlotTwist (TL) Aτ act (R0r).readerCount hreaders τ) {N : ℕ}
  (D₀Z : (Fin N → Fin d) → DecoReading (R0r)) (hcountR : ∀ a, (R0r).readerCount (un a) = (RTr).readerCount a)
  (vZ : (Fin N → Fin d) → ℕ → (RTr).Perms) (κ : ℕ → HV) (hunlo : ∀ l a, un ((TL).lo l a) = a)
  (hS : (TL).ActsOnSorts (R0r).readerCount hreaders act) (mate : ∀ x : Letter, sV (x.1, !x.2) = (sV x)⁻¹)
  (hlo : ∀ x l, loT (routeTypedLetter nms sV x l) = (TL).lo l ((XR).letterOf x))
  (hloF : ∀ x l, loT (routeTypedLetter nms sV x l) = (TL).lo l ((XF).letterOf x))
  (sliceLP : Program (WEnvL Tb Gl (R0r) HV d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB)
    (listBitEncoding ctokenBits))

variable (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program ((RTr).Perms × SelWord (RTr)) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × (RTr).Perms × SelWord (RTr) × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × (RTr).Perms × SelWord (RTr) × SelWord (RTr) × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin (RTr).letters) NB (finBitEncoding (RTr).letters))
  (trFbP : Program (Word × ℕ × (RTr).Perms × SelWord (RTr) × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks : ℕ)
  (tlP : Program (Letter × HV) Letter (prodBitEncoding PB (liftBits HV)) PB)
  (htl : ∀ x l, tlP.run (x, l) = routeTypedLetter nms sV x l)
  (slot0 : (a : Fin (R0r).letters) → Fin ((R0r).readerCount a))
  (loProgram : Program Letter (Fin (R0r).letters) letterBits (finBitEncoding (R0r).letters))
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrail : ∀ a, railP.run (dualLetter a) = railP.run a)
  (leafFlagP : Program ℕ Bool NB BB)
  (exprP : Program (I × List (Fin d)) (CExpr (R0r).signature) (entryInBits eI d) compressBits)
  (PcP : Program (I × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (I × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (I × List (Fin d)) (SharedPositions (R0r)) (entryInBits eI d) (sharedPositionsBits (R0r)))
  (origTP origIP : Program (I × List (Fin d)) (List (ℕ × List (KeyPiece (R0r)))) (entryInBits eI d) (kPSB (R0r)))
  (marksProgram : Program (I × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (c₀ : CExpr (RTr).signature)

without_info_trees
open scoped Notation.EL_2
without_info_trees
open scoped Notation.PT_4
without_info_trees
open scoped Notation.DZ
without_info_trees
open scoped Notation.HCZ_3
without_info_trees
open scoped Notation.ARZ_3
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
set_option hygiene false in
local notation "WkR" => routeCoreWalkR (R0r) d (TL) (R0r).readerCount hreaders un hun act (XF)
  (routeTypedLetter nms sV) loT hτ P₀ D₀Z hcountR vZ κ hunlo hloF
  (routeTypedLetter_dual TDd fd cj sV Cd mate) (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) hS code HoutL

without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    railT) (KTR) KR UW

without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR railT) (RI.leafNVR railT) (RI.leafNWR railT) (KTR) (RI.leafKOR railT) KR UW expK coordsK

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
  (ARZ z) prowL (KTR)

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
  islandColP islandTokProgram carriesC eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀ (moveRtProgram (TL)
    (R0r).readerCount hreaders un hun act) sliceLP Pt
      locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr (KTR) UNL (termToksProgram (RTr) HV) inLP hr0 hdir (KmaxR) (RI.leafKOR railT)
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead

without_info_trees
set_option hygiene false in
local notation "P0" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR vR) cl U, q + cl.tokens.length, β)

without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => tokOfBlock carriesC (isLeafC RI.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR RI.leafL nC carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR RI.leafL nC carriesC)
  (coreWidth M.blocks (coreDirN Pt) nC) P0

without_info_trees
open scoped Notation.OUT_5


open Classical in
/-- **The core-read facts of a visited island core at an entry of the route, at the walk of the cores on the expansion
of the route at its table** (`routeCoreLeafReads_routeER`, whose walk is on the expansion at the kept table): the
permutations of the input and output words of the subterms depend on the expansion only through its letters
(`inPC_congr`, `outPC_congr`), so the walk on the kept expansion is the walk on the expansion of the route. -/
theorem routeCoreLeafReads_routeX
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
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
    (P₀ : DecoProgram)
    (b₀ : EvenProg.TDBase Tb Gl)
    (henv₀ : (ENVR).run (x, []) = (((c, P₀), []), b₀))
    {D : (Fin N → Fin d) → Prop}
    (bZ : (Fin N → Fin d) → EvenProg.TDBase Tb Gl)
    (HoutL : (z : Fin N → Fin d) → CExpr (R0r).signature → List (Fin d) → ℕ → HV → (ARZ z).Sel → (ARZ z).Sel)
    (isIslandC : CExpr (R0r).signature → Bool)
    (hisl : ∀ s : CExpr (R0r).signature, islandTokProgram.run s.tokens = isIslandC s)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act leafRP leafOP
      islandColP islandTokProgram
      carriesC eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀
        (moveRtProgram (TL) (R0r).readerCount hreaders un hun act) PT DZ (ARZ)
        (fun _ σ => σ.1) Cw ew x (List.ofFn z) c P₀ (bZ z) z HoutL
      isIslandC)
    (v₀ : RowVisit (R0r).signature HV (Fin N → Fin d) (fun z => (ARZ z).Sel) d)
    (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1)
    (hy₀ : ∀ z, v₀.y z = List.ofFn z)
    (hσ₀ : ∀ z, v₀.σ z = (ARZ z).lit [])
    {vR : RowVisit (R0r).signature HV (Fin N → Fin d) (fun z => (ARZ z).Sel) d}
    {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC (TL) (XF) (eraseDecorated P₀)) (EvenProg.outPC (TL) (XF) (eraseDecorated
      P₀))
      (eraseDecorated P₀) (ARZ) HoutL carriesC isIslandC v₀ vR q)
    {cl U : CExpr (R0r).signature}
    (hn : vR.node = .comp cl U)
    (hI : isIslandC (.comp cl U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt q vR.node) = vR.node.tokens)
    (SHZ : (z : Fin N → Fin d) → CExpr (R0r).signature → CExpr (R0r).signature → CExpr (R0r).signature →
      CExpr (R0r).signature → List (Fin d) → ℕ → HV → (RTr).Perms → HV → (ARZ z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    {β nC : ℕ}
    (hcoreK : SymPlGH.Record.Direct.IslandCoreCK RI.closeL RI.localL RI.stripL RI.leafL (.comp cl U))
    (hpw : ProbeWords (eraseDecorated P₀) (isLocalC RI.closeL RI.localL) (isStripC RI.stripL) (.comp cl U))
    (hties : ∀ (s' : CExpr (R0r).signature) (q' v' : ℕ), EvenProg.SubAt c 0 0 s' q' v' → isLeafC RI.leafL s' = true →
      LeafTie (eraseDecorated P₀) s')
    (hwalk : (isLeafC RI.leafL (.comp cl U) || occReadNode carriesC cl U) = false)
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
      ∀ off (st : LiftSt HV (RTr).Perms) (σ : (ARZ z).Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt q f, v, off, st, encTyped (TL) un (EZ z).2.1.2 σ.1)))
            col) x =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col x)
    (hKn : ∀ z, D z → 6 * (PT).length + 3 ≤ 20 * ((wenvLBits Tb LB Gl (R0r) HV d).size (EZ z) + K1) + 6)
    (ok : HV → Fin M.blocks → Prop)
    (hcount : ∀ ξ' : CoreShape (KmaxR) (RI.leafKOR railT), shapeCount (R0r).readerCount d ξ' ≤ r)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : HV)) 0)
    (hlenY : ∀ z, D z → (vR.y z).length = nVars (.comp cl U))
    (hsvR : ∀ z, D z → ((ARZ z).den (OUT z)).length = outLenC (eraseDecorated P₀) (.comp cl U))
    (hleafF : ∀ l, leafFlagP.run l = RI.leafL l)
    (hpure : ∀ z, D z → ∀ o ∈ moveOrigins (phiP.run (x, List.ofFn z)) (origTP.run (x, List.ofFn z)), ∀ q ∈ o.2,
      PiecePure P₀ railP.run q)
    (hcN : c.AddrsIn (NamedW nms (eraseDecorated P₀)))
    (htabT : ∀ l u v e, table l u v = some e →
      (RI.leafL l = false → ReadsInRunAt (TL) e) ∧ (RI.leafL l = true → ∃ Z, LeafReads (TL) (XF).letterOf e Z))
    (hletM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated P₀) (fun _ J off => NodeLetterFit (XF) (eraseDecorated
      P₀)
      (turnCoords (XF) (CUP) (eraseDecorated P₀)) ((MZR) z).1 P₀ J off) 1 c 0)
    (hsplit : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated P₀) (fun _ J off =>
      ((wordKinds RI.stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((((MZR) z).1.lookup off).getD (.lit []))) ∧
      ((wordKinds RI.stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds RI.stripL trLabel J).getD 0 0 = 2 →
        MidAligned P₀ ((((MZR) z).1.lookup off).getD (.lit [])))) 1 c 0)
    (honeM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated P₀) (fun _ J off => leafFlagOf RI.leafL J = true →
      RefsOneLetter P₀ ((((MZR) z).1.lookup off).getD (.lit []))) 1 c 0)
    (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr (R0r).signature u v) × List ℕ))
    (coordsK : List CToken × List (Word × Word) → List ℕ)
    (hexp : ∀ s : CExpr (R0r).signature,
      expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars (XR) (eraseDecorated P₀) s)
    (hco : ∀ s : CExpr (R0r).signature,
      coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) (XR) (RI.routeWP railT P₀) s) :
    CoreEvalTables WkR EvR D RI.closeL (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s off)
      (coreLTL code hrL (eraseDecorated P₀) (RI.routeWP railT P₀) Pt (XR) wt Cons lift ty lmatL (coreTwistOf code))
      (corePTL code hrL (eraseDecorated P₀) (RI.routeWP railT P₀) Pt (XR) wt Cons prowL (coreTwistOf code)) ∧
    CoreReadPlaces WkR EvR ok D (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL nC carriesC
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s off)
      (fun t => (SHP).run (E0, (t, 1)))
      (fun t => descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U)) t)
      (fun blk col => dirDescPos ((WS).dirP.run x) (EvenProg.rootAt q (.comp cl U)) (TOB blk) col)
      TOB ((WS).readP.run x) (WS).valsProgram.run ((WS).labR x) ((WS).dirP.run x) ((WS).labD x) hdir P0 ∧
    CoreReadShapes WkR EvR D (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL nC carriesC
      (fun s off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s off)
      (fun s off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s off)
      (fun t => (SHP).run (E0, (t, 1))) TOB (EvenProg.rowCoreVisit WkR vR) cl U (q + cl.tokens.length) β ∧
    (∀ z, D z → oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) cl vR.off =
      oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off) ∧
    (∀ w tv st, CoreReachedAt WkR EvR RI.leafL nC carriesC P0 (w, tv, st) →
      coreKind (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL w.row.node = .leaf → ∀ z, D z →
        oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) w.row.node w.row.off =
          oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) w.row.node w.row.off) ∧
    (∃ k : Fin ((KmaxR) + 1), (SHP).run (E0, (q + cl.tokens.length - 1, vR.ρ)) = .closure k ∧
      ∀ z, D z → ((vR.y z).take (nVars cl) ++
        oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) cl vR.off).length = k) ∧
    (ξIn = CoreShape.inLetter →
      inLP = EvenProg.routeInFrLP Tb LB Gl (R0r) HV d (aToksBits (RTr) HV)
        (routeSitesLP Tb LB Gl (R0r) d (TL) un act code₀ locLP stripLP K1)
        (moveRtProgram (TL) (R0r).readerCount hreaders un hun act) (R0r).readerCount UNL
        (RI.leafKOR railT) (termToksProgram (RTr) HV) →
      ∃ dsc, ((WS).readP.run x)[descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U))
        (EvenProg.rootAt q (.comp cl U))]? = some dsc ∧ ∀ z, D z → ∀ s, (ARZ z).den (vR.σ z) = [s] →
          ((WS).labR x dsc z : ℕ) = valueCode (R0r).readerCount d ξIn (coreInValue (d := d) s)) ∧
    ∀ k : Fin ((KmaxR) + 1), (SHP).run (E0, (q + cl.tokens.length - 1, vR.ρ)) = .closure k →
      ∃ dsc, ((WS).readP.run x)[descPos ((WS).readP.run x) (EvenProg.rootAt q (.comp cl U))
        (q + cl.tokens.length - 1)]? = some dsc ∧ ∀ z, D z →
          ((vR.y z).take (nVars cl) ++ oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off).length = k →
          ((WS).labR x dsc z : ℕ) = valueCode (R0r).readerCount d (CoreShape.closure (Omax := RI.leafKOR railT) k)
            (coreClosureValue (EvenProg.rowCoreVisit WkR vR) cl
              (oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) cl vR.off) z) := by
  have hv' : RowVisitsAt code act (EvenProg.inPC (TL) (XR) (eraseDecorated P₀)) (EvenProg.outPC (TL) (XR)
      (eraseDecorated P₀)) (eraseDecorated P₀) (ARZ) HoutL carriesC isIslandC v₀ vR q := by
    rw [inPC_congr (eraseDecorated P₀) (TL) (X := XR) (X' := XF) rfl,
      outPC_congr (eraseDecorated P₀) (TL) (X := XR) (X' := XF) rfl]
    exact hv
  unfold routeCoreWalkR
  rw [inPC_congr (eraseDecorated P₀) (TL) (X := XF) (X' := XR) rfl,
    outPC_congr (eraseDecorated P₀) (TL) (X := XF) (X' := XR) rfl]
  have h := routeCoreLeafReads_routeER (RI := RI) (railT := railT) (Tb := Tb) (LB := LB) (Gl := Gl) (d := d)
    (hreaders := hreaders) (un := un) (hun := hun) (act := act) (leafRP := leafRP) (leafOP := leafOP)
    (islandColP := islandColP) (islandTokProgram := islandTokProgram) (carriesC := carriesC) (eI := eI) (code := code)
    (code₀ := code₀) (loT := loT) (hlo := hlo) (hτ := hτ)
    (D₀Z := D₀Z) (hcountR := hcountR) (vZ := vZ) (κ := κ) (hunlo := hunlo) (hS := hS)
    (mate := mate) (sliceLP := sliceLP) (trProgram := trProgram) (leafP := leafP) (LK := LK) (cupFbP := cupFbP) (capFbP := capFbP)
    (clP := clP) (trFbP := trFbP) (FbW := FbW) (Ks := Ks) (tlP := tlP) (htl := htl) (slot0 := slot0) (loProgram := loProgram)
    (railP := railP) (hrail := hrail) (leafFlagP := leafFlagP) (exprP := exprP) (PcP := PcP) (phiP := phiP)
    (sharedP := sharedP) (origTP := origTP) (origIP := origIP) (marksProgram := marksProgram) (trLabel := trLabel) (c₀ := c₀)
    (Pt := Pt) (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP) (K0 := K0) (K1 := K1) (Cw := Cw) (ew := ew)
    (stripVPL := stripVPL) (hr := hr) (hrL := hrL) (wt := wt) (Cons := Cons) (lift := lift) (ty := ty)
    (lmatL := lmatL) (prowL := prowL) (inLP := inLP) (r := r) (hr0 := hr0) (hdir := hdir) (σ₀ := σ₀) (ξIn := ξIn)
    (dD := dD) (sP := sP) (valsS := valsS) (stripLab := stripLab) (x := x) (stripQ := stripQ) (stripRead := stripRead)
    (c := c) (P₀ := P₀) (b₀ := b₀) (henv₀ := henv₀) (D := D) (bZ := bZ) (HoutL := HoutL) (isIslandC := isIslandC)
    (hisl := hisl) (frames := frames) (v₀ := v₀) (hv₀ := hv₀) (hoff₀ := hoff₀) (hρ₀ := hρ₀) (hy₀ := hy₀) (hσ₀ := hσ₀)
    (vR := vR) (q := q) (hv := hv') (cl := cl) (U := U) (hn := hn) (hI := hI) (hslice := hslice) (SHZ := SHZ) (β := β)
    (nC := nC) (hcoreK := hcoreK) (hpw := hpw) (hties := hties) (hwalk := hwalk) (hact := hact) (hc := hc)
    (expK := expK) (coordsK := coordsK) (hexp := hexp) (hco := hco)
    (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (hsv := hsv) (hKn := hKn) (ok := ok) (hcount := hcount)
    (hlen₀ := hlen₀) (hlenY := hlenY) (hsvR := hsvR) (hleafF := hleafF) (hpure := hpure) (hcN := hcN) (htabT := htabT)
    (hletM := hletM) (hsplit := hsplit) (honeM := honeM)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2

end RouteX

end SymPlGH.Record.Direct
