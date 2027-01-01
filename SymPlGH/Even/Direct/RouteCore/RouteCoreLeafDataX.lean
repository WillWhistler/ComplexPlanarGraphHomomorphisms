module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafDataR
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafReadsX
public import SymPlGH.Even.Direct.Route.RouteIslandAdapter
public import SymPlGH.Evaluation.Odd.Record.Core.CoreVisitAgree
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteCore.Notation
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The data of the block of an island core of the route at the facts of the route

Lemmas 14.36 and 14.37, at the lifts of the letters (Section 14), with Lemma 12.4.

The data of the block of a visited island core of the route (`routeCoreLeafDataI`) at the datum of the route, its
typed datum, the permutations of its table and the expansion of the route at its table, from the facts of the route:
the tables, the places and the shapes of the readings of the core (`routeCoreLeafReads_routeX`), the read descriptors
and the values of the labels (`routeCoreLabelsM_reads`), the core among the visited cores
(`rowVisit_mem_visitedCores`), and the labels of its input letter and of its closure read off its island inputs
(`route_core_island_inputs_r`, `routeKqInFr`, `routeKqCl`). The input selection of the core is kept by the move by `1` at
the left lift of its input on the domain (`RowVisitsAt.move_one`), so the visit of the walk of the core at the core
and the core read as a visit agree on the domain (`CoreVisit.AgreeOn`), and the places and the shapes of the readings
pass from one to the other (`CoreReadPlaces.congr_agreeOn`, `CoreReadShapes.congr_agreeOn`). The island strips of the
route are the strip labels of its cores (`routeCoreStripL_eq`): `routeCoreLeafDataX`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open SymPlGH.Evaluation.Summation (FoldDefs DenotesAt FoldRel)
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB tableB lensOf WInfo wIsB windowsOf nameLetterProgram)
open SymPlGH.Record.Direct.CutGraph (kPSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  SmallToks ntok WRes wgRsBits colBits plBits pcolBits svColBits NoDupRef letterBits permsBits swBits eBits TDBase)

section RouteXData

without_info_trees
open scoped Notation.CdX
without_info_trees
open scoped Notation.TDX
without_info_trees
open scoped Notation.fdX
without_info_trees
open scoped Notation.cjX
without_info_trees
open scoped Notation.sVX
without_info_trees
open scoped Notation.nmsX
without_info_trees
open scoped Notation.VtX
without_info_trees
open scoped Notation.LX
without_info_trees
open scoped Notation.RLX
without_info_trees
open scoped Notation.TABX
without_info_trees
set_option hygiene false in
/-- The closure of the core. -/
local notation "CL" => CExpr.table (S := ((CdX).datum (fdX) (cjX)).signature) l s t
without_info_trees
open scoped Notation.RTr
without_info_trees
open scoped Notation.R0r
without_info_trees
open scoped Notation.HV
without_info_trees
open scoped Notation.TL
without_info_trees
open scoped Notation.XR
without_info_trees
open scoped Notation.KR
without_info_trees
set_option hygiene false in
/-- The program of the environment of an entry of the route. -/
local notation "ENVR" => routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL) hreaders (XR)
  (nameLetterProgram (nmsX)) (routeLetter_val (CdX)) (routeTypedLetter (nmsX) (sVX)) tlP htl act slot0 loProgram railP hrail
    leafFlagP
  eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀
without_info_trees
open scoped Notation.FACTS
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
local notation "KTR" => RI.turnKR (RLX)
without_info_trees
set_option hygiene false in
/-- The merged table of the turn slots of the entry at a tuple. -/
local notation "MZR" => fun z : Fin N → Fin d => routeMerged (sharedP.run (x, List.ofFn z)) (PcP.run (x, List.ofFn z))
  (phiP.run (x, List.ofFn z)) railP.run (sharedP.run (x, List.ofFn z)).turns (origTP.run (x, List.ofFn z))
without_info_trees
set_option hygiene false in
/-- The expansion of the route at its table. -/
local notation "XF" => (CdX).routeExpansion (fdX) (cjX) (RLX) (TABX)
without_info_trees
open scoped Notation.CAP
without_info_trees
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt (CdX) (fdX) (cjX) (RLX) RI.keptTable (TL) hreaders (eraseDecorated P₀)
  P₀
  ((TZR) z) ((VZR) z) RI.leafL c
without_info_trees
open scoped Notation.CUP
without_info_trees
set_option hygiene false in
local notation "KmaxR" => RI.leafNVR (RLX) + (KTR) * RI.leafNWR (RLX) + (KTR) + 1
without_info_trees
open scoped SymPlGH.Record.Direct.Notation.UW
without_info_trees
open scoped Notation.EL
without_info_trees
open scoped SymPlGH.Record.Direct.Notation.PT
without_info_trees
open scoped Notation.DZ
without_info_trees
open scoped Notation.HCZ
without_info_trees
open scoped Notation.ARZ
without_info_trees
open scoped Notation.ILF
without_info_trees
open scoped Notation.IXF
without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram (nmsX)) (routeLetter_val (CdX)) code act
    code₀).run
  (((c, P₀), List.ofFn z), bZ z)
without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => EvenProg.routeShapeProgram Tb LB Gl (R0r) HV d (KmaxR) (RI.leafKOR (RLX)) code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR (RLX))
      (RI.locKeysR (RLX)) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d)
without_info_trees
set_option hygiene false in
local notation "WkR" => routeCoreWalkR (R0r) d (TL) (R0r).readerCount hreaders un hun act (XF)
  (routeTypedLetter (nmsX) (sVX)) loT hτ P₀ D₀Z hcountR vZ κ hunlo hloF
  (routeTypedLetter_dual (TDX) (fdX) (cjX) (sVX) (CdX) mate) (routeLifted_σ_lo_dual (TDX) (fdX) (cjX) (sVX) (CdX)
    mate) hS code HoutL
without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr
without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    (RLX)) (KTR) KR UW
without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR (RLX)) (RI.leafNVR (RLX)) (RI.leafNWR (RLX)) (KTR) (RI.leafKOR (RLX)) KR UW expK coordsK
without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated P₀) (RI.routeWP (RLX) P₀) (decoAlg PT (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  lift ty lmatL
without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated P₀) (RI.routeWP (RLX) P₀) (decoAlg PT (DZ z)) Pt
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
open scoped Notation.E0
without_info_trees
set_option hygiene false in
/-- The program of the letters of the input of a core. -/
local notation "INLP" => EvenProg.routeInFrLP Tb LB Gl (R0r) HV d (aToksBits (RTr) HV)
  (routeSitesLP Tb LB Gl (R0r) d (TL) un act code₀ locLP stripLP K1)
  (moveRtProgram (TL) (R0r).readerCount hreaders un hun act) (R0r).readerCount UNL (RI.leafKOR (RLX)) (termToksProgram (RTr) HV)
without_info_trees
set_option hygiene false in
local notation "KLX" => (routeCoreLabelsM Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act
    leafRP leafOP
  islandColP islandTokProgram carriesC eI (ENVR) (XR) (nameLetterProgram (nmsX)) (routeLetter_val (CdX)) code code₀ (moveRtProgram
    (TL)
    (R0r).readerCount hreaders un hun act) sliceLP Pt
      locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr (KTR) UNL (termToksProgram (RTr) HV) (INLP) hr0 hdir (KmaxR) (RI.leafKOR (RLX))
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR (RLX))
      (RI.locKeysR (RLX)) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d) 1 σ₀ CoreShape.inLetter dD)
without_info_trees
set_option hygiene false in
local notation "WS" => withStrips (KLX) sP valsS stripLab stripQ stripRead
without_info_trees
set_option hygiene false in
local notation "P0" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR vR) (CL) U, q + (CL).tokens.length, β)
without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => tokOfBlock carriesC (isLeafC RI.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR RI.leafL VC.classes carriesC) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR RI.leafL
    VC.classes carriesC)
  (coreWidth M.blocks (coreDirN Pt) VC.classes) P0
without_info_trees
open scoped Notation.OUT
without_info_trees
set_option hygiene false in
/-- The evaluation of the walk of the cores at the island strips of the route. -/
local notation "EvS" => routeCoreEval (R0r) d (TL) (R0r).readerCount hreaders Pt WkR RI.closeL RI.localL
  (routeStripL X) LHK SHZ PHK
without_info_trees
set_option hygiene false in
/-- The second arm of the core with its first token and the index of its first definition. -/
local notation "P0S" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR vR) (CL) U, q + (CL).tokens.length, β)
without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOBS" => tokOfBlock carriesC (isLeafC RI.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR (EvS) RI.leafL VC.classes carriesC) (CoreVisit.atTL WkR)
  (CoreVisit.atTR WkR (EvS) RI.leafL VC.classes carriesC) (coreWidth M.blocks (coreDirN Pt) VC.classes) (P0S)
without_info_trees
set_option hygiene false in
/-- The first token of the second arm of the core. -/
local notation "TQ" => q + (CL).tokens.length
without_info_trees
set_option hygiene false in
/-- The root token of the core. -/
local notation "PC" => EvenProg.rootAt q (.comp (CL) U)
without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens and the lifts. -/
local notation "SHAPE" => fun t' ρ' => (SHP).run (E0, (t', ρ'))
without_info_trees
set_option hygiene false in
/-- The shapes of the readings of the core: the input letter at its root token. -/
local notation "XIH" => coreHeadShape CoreShape.inLetter (PC) fun t' => (SHP).run (E0, (t', vR.ρ))
without_info_trees
set_option hygiene false in
/-- The local test of the probe evaluator: a closure or local coupon. -/
local notation "LOCL" => fun l' => RI.closeL l' || RI.localL l'
without_info_trees
set_option hygiene false in
/-- The turn tuples of the local maps. -/
local notation "TNL" => fun s' off _ z => oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) s' off
without_info_trees
set_option hygiene false in
/-- The turn tuples of the leaves. -/
local notation "TNP" => fun s' off _ z => oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) s' off
without_info_trees
set_option hygiene false in
/-- The tables of the handles of the local maps. -/
local notation "LHT" => coreLTL code hrL (eraseDecorated P₀) (RI.routeWP (RLX) P₀) Pt (XR) wt Cons lift ty lmatL
  (coreTwistOf code)
without_info_trees
set_option hygiene false in
/-- The tables of the handles of the leaves. -/
local notation "PHT" => corePTL code hrL (eraseDecorated P₀) (RI.routeWP (RLX) P₀) Pt (XR) wt Cons prowL
  (coreTwistOf code)
without_info_trees
set_option hygiene false in
/-- The places of the direction descriptors. -/
local notation "POSD" => fun blk col => dirDescPos ((WS).dirP.run x) (PC) ((TOBS) blk) col

without_info_trees
variable {qr : ℕ} [Nonempty (Fin qr)] {period phasePeriod : ℕ} {Pp : Presentation qr qr} {Rp : ResiduePalette Pp}
  {Dp : FramedProductData Pp Rp}
  {Lc : NativeUniformCodeModel (P := Dp.presentation) Dp.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin qr ↪ Fin qr ⊕ Fin qr) Dp.presentation.field.complexEmbedding}
  {Tc : NativeUniformCodeModel (P := Dp.presentation) Dp.residuePalette true
    (FieldReaderCycle.rightCarryColour qr qr) Dp.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData Lc} {DR : NativeBankShoreData Tc}
  {Cc : Dp.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance Dp DL DR Cc) [Fintype (ClassVariant Dp DL DR Cc)] [DecidableEq (ClassVariant Dp DL DR Cc)]

without_info_trees
variable {laws : ((TDX).datum (fdX) (cjX)).Laws}
  {B : Equiv.Perm (VtX) → Matrix ((TDX).datum (fdX) (cjX)).Reg ((TDX).datum (fdX) (cjX)).Reg (LX).K}
  {M : MoritaLines ((TDX).datum (fdX) (cjX)) laws} {rail : Letter → Bool}
  {TR : ReplayTable (LX).K} {NT₀ : NodeTables ((CdX).datum (fdX) (cjX)).signature} {states : Set MacroState}
  (RI : RouteIslandC (CdX) (TDX) (fdX) (cjX) (sVX) laws B M rail (TABX) TR NT₀ states)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* (LX).Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

without_info_trees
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
  {Aτ : HV → Matrix (RTr).Reg (RTr).Reg (LX).K}
  {τ : HV → Equiv.Perm (Σ t, Fin ((RTr).slots t))} (hτ : SlotTwist (TL) Aτ act (R0r).readerCount hreaders τ) {N : ℕ}
  (D₀Z : (Fin N → Fin d) → DecoReading (R0r)) (hcountR : ∀ a, (R0r).readerCount (un a) = (RTr).readerCount a)
  (vZ : (Fin N → Fin d) → ℕ → (RTr).Perms) (κ : ℕ → HV) (hunlo : ∀ l a, un ((TL).lo l a) = a)
  (hS : (TL).ActsOnSorts (R0r).readerCount hreaders act) (mate : ∀ x : Letter, (sVX) (x.1, !x.2) = ((sVX) x)⁻¹)
  (hlo : ∀ x l, loT (routeTypedLetter (nmsX) (sVX) x l) = (TL).lo l ((XR).letterOf x))
  (hloF : ∀ x l, loT (routeTypedLetter (nmsX) (sVX) x l) = (TL).lo l ((XF).letterOf x))
  (sliceLP : Program (WEnvL Tb Gl (R0r) HV d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) NB)
    (listBitEncoding ctokenBits))

without_info_trees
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
  (htl : ∀ x l, tlP.run (x, l) = routeTypedLetter (nmsX) (sVX) x l)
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



set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
without_info_trees

set_option maxHeartbeats 200000
set_option maxRecDepth 512

end RouteXData

end SymPlGH.Record.Direct
