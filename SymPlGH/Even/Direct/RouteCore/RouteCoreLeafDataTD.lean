module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafReadsT
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteCore.Notation
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The data of the block of an island core of the route on the tuples of the record

Lemmas 14.36 and 14.37, with Lemma 12.4.

At the readings of a visited island core of the route on the tuples of the record (`routeCoreLeafReadsT`), with the
native facts of the pair test, the word tables, the reached output left blocks, the placement of the nested fold and
the block given on the tuples of the record, the data of the block of the core on the tuples of the record follow
(`routeCoreLeafDataI`), at any labels of the descriptors agreeing with the labels at the codes on the domain
(`CoreLeafData.relabel`): `routeCoreLeafDataT`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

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
local notation "KLX" => (routeCoreLabelsM (N := N) Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act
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
set_option hygiene false in
/-- The walk of the cores on the tuples of the record: at the readings of the codes of the tuples. -/
local notation "WkT" => routeCoreWalkR (R0r) d (TL) (R0r).readerCount hreaders un hun act (XF)
  (routeTypedLetter (nmsX) (sVX)) loT hτ P₀ (fun a => D₀Z (φ a)) hcountR (fun a => vZ (φ a)) κ hunlo
  hloF (routeTypedLetter_dual (TDX) (fdX) (cjX) (sVX) (CdX) mate)
  (routeLifted_σ_lo_dual (TDX) (fdX) (cjX) (sVX) (CdX) mate) hS code (fun a => HoutL (φ a))
without_info_trees
set_option hygiene false in
/-- The evaluation of the walk of the cores on the tuples of the record. -/
local notation "EvT" => (EvS).comap (WkR) φ
without_info_trees
set_option hygiene false in
/-- The labels of the readings of the visited cores on the tuples of the record: at the codes read off the tuples. -/
local notation "KLT" => (KLX).comap arity codesP
without_info_trees
set_option hygiene false in
/-- The labels of the readings of the visited cores and of the word subdivisions on the tuples of the record. -/
local notation "WST" => withStrips (KLT) sP valsS (fun x' p a => (comapQueryProgram codesP stripQ).run ((x', p), List.ofFn a))
  (comapQueryProgram codesP stripQ) (fun _ _ _ => rfl)
without_info_trees
set_option hygiene false in
/-- The walk of the cores on the tuples of the record, spelled at the route (`routeRd`, `routeTL`, `routeEx`). -/
local notation "WkL" => routeCoreWalkR (routeRd X) d (routeTL X) (R0r).readerCount hreaders un hun act (routeEx X)
  (routeTypedLetter (nmsX) (sVX)) loT hτ P₀ (fun a => D₀Z (φ a)) hcountR (fun a => vZ (φ a)) κ hunlo
  hloF (routeTypedLetter_dual (TDX) (fdX) (cjX) (sVX) (CdX) mate)
  (routeLifted_σ_lo_dual (TDX) (fdX) (cjX) (sVX) (CdX) mate) hS code (fun a => HoutL (φ a))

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




set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
without_info_trees
open Classical in
/-- **The data of the block of a visited island core of the route on the tuples of the record**
(Lemmas 14.36 and 14.37): the readings of the core computed on the tuples of codes as for `routeCoreLeafDataX`
(`routeCoreLeafReads_routeX`, `routeCoreLabelsM_reads`, `route_core_island_inputs_r`, `routeKqInFr`, `routeKqCl`), read
on the tuples of the record through the codes `φ` read off the tuples by `codesP`, on a domain `Dr` whose tuples
have their codes in the domain `D`: the walk and the evaluator at the readings of the codes, the labels at the codes
read off the tuples (`DescLabels.comap`, `comapQueryProgram`), the tables, the places and the shapes of the readings read
through `φ` (`CoreEvalTables.comap`, `CoreReadPlaces.comap`, `CoreReadShapes.comap`), the facts of the visits from
those on the tuples of codes (`RowVisits.exists_comap`, `CoreReachedAt.exists_comap`), and the native facts of the
pair test, the word tables, the reached output left blocks, the placement of the nested fold, the support and the
block on the tuples of the record: `routeCoreLeafDataI`; at labels `Kd` of the descriptors with the read
descriptors, values and descriptors of the blocks of the labels at the codes and agreeing with them at the codes of the
tuples of the domain, and output classes equivalent to those of the visit (`CoreLeafData.relabel`). -/
def routeCoreLeafDataT
    (l : ℕ) (s t : ℕ × Bool)
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm Dp DL DR Cc X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X
        (routeTyping X))))
    (VC : WordClasses (TL) M)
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
    {r : ℕ}
    (hr0 : 0 < r)
    (hdir : coreDirN Pt + 1 ≤ r)
    (σ₀ : HV)
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program I (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR (RLX)) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR (RLX)))))))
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
      carriesC eI (ENVR) (XR) (nameLetterProgram (nmsX)) (routeLetter_val (CdX)) code code₀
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
    {U : CExpr (R0r).signature}
    (hn : vR.node = .comp (CL) U)
    (hI : isIslandC (.comp (CL) U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt q vR.node) = vR.node.tokens)
    (SHZ : (z : Fin N → Fin d) → CExpr (R0r).signature → CExpr (R0r).signature → CExpr (R0r).signature →
      CExpr (R0r).signature → List (Fin d) → ℕ → HV → (RTr).Perms → HV → (ARZ z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    (β : ℕ)
    (hcoreK : SymPlGH.Record.Direct.IslandCoreCK RI.closeL RI.localL RI.stripL RI.leafL (.comp (CL) U))
    (hpw : ProbeWords (eraseDecorated P₀) (isLocalC RI.closeL RI.localL) (isStripC RI.stripL) (.comp (CL) U))
    (hties : ∀ (s' : CExpr (R0r).signature) (q' v' : ℕ), EvenProg.SubAt c 0 0 s' q' v' → isLeafC RI.leafL s' = true →
      LeafTie (eraseDecorated P₀) s')
    (hwalk : (isLeafC RI.leafL (.comp (CL) U) || occReadNode carriesC (CL) U) = false)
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
    (hcount : ∀ ξ' : CoreShape (KmaxR) (RI.leafKOR (RLX)), shapeCount (R0r).readerCount d ξ' ≤ r)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : HV)) 0)
    (hlenY : ∀ z, D z → (vR.y z).length = nVars (.comp (CL) U))
    (hsvR : ∀ z, D z → ((ARZ z).den (OUT z)).length = outLenC (eraseDecorated P₀) (.comp (CL) U))
    (hleafF : ∀ l, leafFlagP.run l = RI.leafL l)
    (hpure : ∀ z, D z → ∀ o ∈ moveOrigins (phiP.run (x, List.ofFn z)) (origTP.run (x, List.ofFn z)), ∀ q ∈ o.2,
      PiecePure P₀ railP.run q)
    (hcN : c.AddrsIn (NamedW (nmsX) (eraseDecorated P₀)))
    (htabT : ∀ l u v e, (TABX) l u v = some e →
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
    (valsZ : (Fin N → Fin d) → List (RTr).Perms)
    (KsZ : (Fin N → Fin d) → ℕ)
    (hB : ∀ z, D z → EvenProg.BaseOK Tb Gl PT (DZ z) (lensOf PT) (valsZ z) (KsZ z) (bZ z))
    (hturns : ∀ z, D z → ∀ off, EvenProg.otAt (bZ z).2.2.1 off = DecoSel.tokens ((OZR) z off))
    (hO : ∀ z off, NoDupRef ((OZR) z off))
    (hst : RI.stripL = routeStripL X)
    (arity : I → ℕ) {qa : ℕ} (φ : (Fin (arity x) → Fin qa) → Fin N → Fin d)
    (codesP : Program (I × List (Fin qa)) (List (Fin d)) (prodBitEncoding eI (listBitEncoding (finBitEncoding qa)))
      (listBitEncoding (finBitEncoding d)))
    (Dr : (x : I) → (Fin (arity x) → Fin qa) → Prop) (hDr : ∀ a, Dr x a → D (φ a))
    (hcodes : ∀ a, Dr x a → codesP.run (x, List.ofFn a) = List.ofFn (φ a))
    (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr (R0r).signature u v) × List ℕ))
    (coordsK : List CToken × List (Word × Word) → List ℕ)
    (W F : LabelSegment eI qa r arity)
    (Kd : DescLabels eI qa r arity (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR (RLX)))))
      (dirDescBits M.blocks))
    (hKr : Kd.readP.run x = (WS).readP.run x) (hKv : Kd.valsProgram.run = (WS).valsProgram.run)
    (hKdir : Kd.dirP.run x = (WS).dirP.run x)
    (hlabK : ∀ dsc a, Dr x a → Kd.labR x dsc a = (WS).labR x dsc (φ a))
    (hlabDK : ∀ t' a, Dr x a → Kd.labD x t' a = (WS).labD x t' (φ a))
    (pre : FoldDefs r)
    (sv : Fin M.blocks → (Fin (arity x) → Fin qa) → Prop)
    (blk : FoldDefs r)
    (hpre : fibreDefs id (labelsRds W Kd.segment F x) <+: pre)
    (Lb : ℕ)
    (hLb : (fibreDefs id (labelsRds W Kd.segment F x)).length ≤ Lb)
    (Tab : EvenTables M hsize Λ val)
    (Rd : ReadTables (EvS).P Tab)
    {Zs : List Word}
    (h₀ : RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carriesC (fun _ => false)
      v₀ vR)
    (hocc : occReadNode carriesC (.table l s t) U = false)
    (hroot : ∃ E ps, CExpr.expandVars (routeEx X) (WkR).ws v₀.node = some (E, ps))
    (houtP : ∀ (c : CExpr (routeRd X).signature) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ},
      CExpr.expandVars (routeEx X) (WkR).ws c = some (E, ps) → (WkR).outP c = wordPerm (routeTL X).σ E.2.1)
    (hinP : ∀ (c : CExpr (routeRd X).signature) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ},
      CExpr.expandVars (routeEx X) (WkR).ws c = some (E, ps) → (WkR).inProgram c = wordPerm (routeTL X).σ E.1)
    (hcR : ∀ v, RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carriesC (fun _ =>
      false) v₀ v → ∀ f g, v.node =
      .comp f g → ∀ z, D z → v.CompRelift (R0r).readerCount (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws
        (WkR).AL (WkR).HoutL f g z)
    (hTv : ∀ v, RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carriesC (fun _ =>
      false) v₀ v → ∀ f g, v.node =
      .tensor f g → ∀ z, D z → v.TensorMoves (R0r).readerCount (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws
        (WkR).AL f g z)
    (hletv : ∀ v, RowVisits (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL (WkR).HoutL carriesC (fun _ =>
      false) v₀ v → ∀ z, D z → ∀
      {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}, CExpr.expandVars (routeEx X) (WkR).ws v.node = some
        (E,
      ps) → TSel.letters (v.outSel (R0r).readerCount (WkR).code (WkR).act (WkR).inProgram (WkR).outP (WkR).ws (WkR).AL
        (WkR).HoutL z) = E.2.1)
    (hvis : ∀ l c, (routeTL X).Reached M l c → (VC.classOf l c).isSome)
    (hrep : ∀ l c Kc, (routeTL X).Reached M l c → VC.classOf l c = some Kc → (routeTL X).Reached M (VC.rep Kc).1
      (VC.rep Kc).2)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, y.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (hLN : LeafNodesAt RI.leafL Zs (WkR).ws U)
    (hp : ProbeWords (WkR).ws (isLocalC RI.closeL (LOCL)) (isStripC (routeStripL X)) U)
    (hclose : RI.closeL l = true)
    (hdisj : ∀ l, (routeStripL X) l = true → RI.closeL l = false ∧ (LOCL) l = false)
    (hU : EnlargedC (LOCL) (routeStripL X) RI.leafL U)
    (hL : Lb ≤ β)
    (idIdx : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Equiv.Perm (ClassVariant Dp
      DL DR Cc)) → Fin M.blocks → Fin VC.classes → ℕ)
    (wtIdx : CExpr (routeRd X).signature → ℕ → (Equiv.Perm (ClassVariant Dp DL DR Cc)) → (Equiv.Perm (ClassVariant Dp
      DL DR Cc)) → Fin M.blocks → Fin VC.classes → ℕ)
    (repB : Fin VC.classes → Fin M.blocks)
    (op : Fin qa → Fin qa → Fin qa → Fin qa)
    (cls : (Equiv.Perm (ClassVariant Dp DL DR Cc)) → Fin M.blocks → Option (Fin VC.classes))
    (colMap : CoreVisit.Of (WkT) → (Fin (arity x) → Fin qa) → Fin M.blocks → Option (Fin M.blocks))
    (dg : CoreVisit.Of (WkT) → (Fin (arity x) → Fin qa) → Prop)
    (Hn : CoreNative (WkT) (EvT) (fun l c => (routeTL X).Reached M l c) (Dr x) (LOCL) (routeStripL X) RI.leafL carriesC
      op cls colMap dg (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (vR.comap φ)) (.table l s t) U))
    (HW : CoreSegWordTables (WkT) (EvT) (fun l c => (routeTL X).Reached M l c) (Dr x) (LOCL) (routeStripL X) RI.leafL
      VC.classes carriesC (coreOutCls (routeTL X) (R0r).readerCount hreaders VC (WkT) (Dr x) (LOCL) (routeStripL X)
      RI.leafL) (FoldRel (Dr x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre) Lb idIdx wtIdx repB cls colMap
      dg (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (vR.comap φ)) (.table l s t) U, (TQ), β))
    (hreach : ∀ w tv st f g, CoreReachedAt (WkT) (EvT) RI.leafL VC.classes carriesC (CoreVisit.armCR (WkT)
      (CoreVisit.ofRow (WkT) (vR.comap φ)) (.table l s t) U, (TQ), β) (w, tv, st) → w.row.node = .tensor f g → coreKind
      (LOCL) (routeStripL X) RI.leafL (.tensor f g) = .tensor → ∀ col z
      g₂ r', (fun l c => (routeTL X).Reached M l c) w.row.ρ col → Dr x z → CoreVisit.entryOf (WkT) (EvT)
      (CoreVisit.armTR (WkT) w f g) z col = some (some (g₂, r')) → (fun l c => (routeTL X).Reached M l c) (permLift
      ((WkT).outP g) w.row.ρ) ((EvT).P.outLeft r'))
    (hrefs : ∀ i (h : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i)
    (hplace : (pre.drop β).take (walkRels carriesC (isLeafC RI.leafL) (CoreVisit.armCL (WkT)) (CoreVisit.armCR (WkT))
      (CoreVisit.armTL (WkT)) (CoreVisit.armTR (WkT)) M.blocks (coreDirN (EvT).P) VC.classes (CoreVisit.NzF (WkT) (EvT)
      (fun l c => (routeTL X).Reached M l c) (Dr x) (LOCL) (routeStripL X) RI.leafL) (CoreVisit.DrF (WkT) (EvT) (fun l c
      => (routeTL X).Reached M l c) (Dr x) (LOCL) (routeStripL X) RI.leafL) (CoreVisit.OcF (WkT) (LOCL) (routeStripL X)
      RI.leafL (coreOutCls (routeTL X) (R0r).readerCount hreaders VC (WkT) (Dr x) (LOCL) (routeStripL X) RI.leafL)) U
      (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (vR.comap φ)) (.table l s t) U)).length = siteDefs (coreWidth
      M.blocks (coreDirN (EvT).P) VC.classes) (WkT).inProgram (WkT).outP carriesC (isLeafC RI.leafL) (coreBlkC (LOCL)
      (routeStripL X) RI.leafL M.blocks (coreDirN (EvT).P) VC.classes (coreLocSup (R0r).readerCount d (WkT) (EvT)
      ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x) (PC)) (XIH) (TOBS) (LHT))
      (coreLocDir (R0r).readerCount d (WkT) (EvT) ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) (descPos
      (Kd.readP.run x) (PC)) (XIH) (TOBS) (LHT)) wtIdx repB (coreSLab (routeRd X).signature (Equiv.Perm (ClassVariant
      Dp DL DR Cc)) (W.lenP.run x) (Kd.readP.run x).length (POSD)) (coreDCode (WkT) (EvT) hdir)) (coreBlkT (r₀ := r)
      (LOCL) (routeStripL X) RI.leafL M.blocks (coreDirN (EvT).P) VC.classes (fun c' _ ρ _ => tensPairsOf (EvT).P
      ((WkT).act (coreTensTwist (R0r).readerCount d (WkT) c' ρ))) (fun c' _ ρ _ => tensDirOf (EvT).P ((WkT).act
      (coreTensTwist (R0r).readerCount d (WkT) c' ρ))) (coreDirOutLeft (EvT).P) (fun K => (VC.rep K).2)) (coreBlkL (r₀
      := r) (LOCL) (routeStripL X) RI.leafL M.blocks (coreDirN (EvT).P) VC.classes (coreLSup (R0r).readerCount d (WkT)
      (EvT) ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x) (PC)) (XIH) (fun l c =>
      (routeTL X).Reached M l c) (PHT)) (coreLDir (R0r).readerCount d (WkT) (EvT) ((secondFibreBaseProgram W).run x)
      (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x) (PC)) (XIH) (fun l c => (routeTL X).Reached M l c) (PHT))
      (coreLOut (R0r).readerCount d ((secondFibreBaseProgram W).run x) (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x)
      (PC)) (XIH) (fun l c => (routeTL X).Reached M l c) (coreOutT (routeTL X) (R0r).readerCount hreaders VC (WkT)))
      idIdx) U (TQ) ((CoreVisit.ofRow (WkT) (vR.comap φ)).row.off + nWord (CExpr.table (S := (routeRd X).signature) l s
      t)) (CoreVisit.ofRow (WkT) (vR.comap φ)).row.ρ 1 β)
    (hlen : β + (walkRels carriesC (isLeafC RI.leafL) (CoreVisit.armCL (WkT)) (CoreVisit.armCR (WkT)) (CoreVisit.armTL
      (WkT)) (CoreVisit.armTR (WkT)) M.blocks (coreDirN (EvT).P) VC.classes (CoreVisit.NzF (WkT) (EvT) (fun l c =>
      (routeTL X).Reached M l c) (Dr x) (LOCL) (routeStripL X) RI.leafL) (CoreVisit.DrF (WkT) (EvT) (fun l c => (routeTL
      X).Reached M l c) (Dr x) (LOCL) (routeStripL X) RI.leafL) (CoreVisit.OcF (WkT) (LOCL) (routeStripL X) RI.leafL
      (coreOutCls (routeTL X) (R0r).readerCount hreaders VC (WkT) (Dr x) (LOCL) (routeStripL X) RI.leafL)) U
      (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (vR.comap φ)) (.table l s t) U)).length ≤ pre.length)
    (hsvS : ∀ col z, sv col z ↔ (fun l c => (routeTL X).Reached M l c) (CoreVisit.ofRow (WkT) (vR.comap φ)).row.ρ col ∧
      Dr x z ∧ ∃ g r', islandHPL (WkT).code (WkT).act (WkT).inProgram (WkT).outP (WkT).ws (routeTL X).σ ((WkT).AL z) (EvT).P
      Rd ((routeTL X).selWord (R0r).readerCount hreaders) RI.closeL (LOCL) (routeStripL X) ((EvT).LH z) ((EvT).SH z)
      ((EvT).PH z) (.comp (.table l s t) U) ((CoreVisit.ofRow (WkT) (vR.comap φ)).row.y z) (CoreVisit.ofRow (WkT)
      (vR.comap φ)).row.off (CoreVisit.ofRow (WkT) (vR.comap φ)).row.ρ (vR.σ (φ z)) ((CoreVisit.ofRow (WkT) (vR.comap
      φ)).sv z) col = some (some (g, r')))
    (hblk : blk = (coreLeafBlock (r₀ := r) M.blocks (coreDirN (EvT).P) VC.classes (coreTriples (EvT).P Rd (shapeValues
      (R0r).readerCount d ((XIH) ((TQ) - 1))) (coreReadIdx (R0r).readerCount d ((secondFibreBaseProgram W).run x)
      (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x) (PC)) (XIH) ((TQ) - 1)) (fun a => (LHT) (.table l s t)
      (CoreVisit.ofRow (WkT) (vR.comap φ)).row.off (CoreVisit.ofRow (WkT) (vR.comap φ)).row.ρ 1 (a.1, ((WkT).code 1 :
      ℕ), [])) (readerSlotList (R0r).readerCount) (fun s' => coreReadIdx (R0r).readerCount d ((secondFibreBaseProgram W).run
      x) (Kd.segment.rdsProgram.run x) (descPos (Kd.readP.run x) (PC)) (XIH) (PC) (coreInValue s')) (fun x' => typedSlot
      (routeTL X) (R0r).readerCount hreaders (leftLift (routeTL X).σ [x'.1] (CoreVisit.ofRow (WkT) (vR.comap φ)).row.ρ)
      x')) (β + (walkRels carriesC (isLeafC RI.leafL) (CoreVisit.armCL (WkT)) (CoreVisit.armCR (WkT)) (CoreVisit.armTL
      (WkT)) (CoreVisit.armTR (WkT)) M.blocks (coreDirN (EvT).P) VC.classes (CoreVisit.NzF (WkT) (EvT) (fun l c =>
      (routeTL X).Reached M l c) (Dr x) (LOCL) (routeStripL X) RI.leafL) (CoreVisit.DrF (WkT) (EvT) (fun l c => (routeTL
      X).Reached M l c) (Dr x) (LOCL) (routeStripL X) RI.leafL) (CoreVisit.OcF (WkT) (LOCL) (routeStripL X) RI.leafL
      (coreOutCls (routeTL X) (R0r).readerCount hreaders VC (WkT) (Dr x) (LOCL) (routeStripL X) RI.leafL)) U
      (CoreVisit.armCR (WkT) (CoreVisit.ofRow (WkT) (vR.comap φ)) (.table l s t) U)).length - coreWidth M.blocks
      (coreDirN (EvT).P) VC.classes)))
    (s₀ : Σ a : Fin (routeRd X).letters, Fin ((R0r).readerCount a))
    (hone : ∀ a, Dr x a → ∃ s', ((WkR).AL (φ a)).den (vR.σ (φ a)) = [s'])
    (hexp : ∀ s : CExpr (R0r).signature,
      expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars (XR) (eraseDecorated P₀) s)
    (hco : ∀ s : CExpr (R0r).signature,
      coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) (XR) (RI.routeWP (RLX) P₀) s)
    (ovR : Fin M.blocks → Fin VC.classes → (Fin (arity x) → Fin qa) → Prop)
    (hov : ∀ col K a, ovR col K a ↔ (vR.comap φ).outCls (TL) (R0r).readerCount hreaders (WkT).code (WkT).act
      (WkT).inProgram (WkT).outP (WkT).ws (WkT).AL (WkT).HoutL VC (Dr x) col K a) :
    CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := (R0r).letters) (S := (R0r).signature) (H := HV)
      (readers := (R0r).readerCount) (d := d) (mv := (TL).moveSel (R0r).readerCount hreaders) W F Kd Dr x pre
      VC.classes sv ovR blk := by
  have hR := routeCoreLeafReadsT (mate := mate) (loT := loT) (hlo := hlo) (hloF := hloF)
    (l := l) (s := s) (t := t) (hML := hML) (VC := VC) (Pt := Pt) (locLP := locLP) (stripLP := stripLP) (leafLP :=
    leafLP) (K0 := K0) (K1 := K1) (Cw := Cw) (ew := ew) (stripVPL := stripVPL) (hr := hr) (hrL := hrL) (wt := wt)
    (Cons := Cons) (lift := lift) (ty := ty) (lmatL := lmatL) (prowL := prowL) (r := r) (hr0 := hr0) (hdir :=
    hdir) (σ₀ := σ₀) (dD := dD) (sP := sP) (valsS := valsS) (stripLab := stripLab) (stripQ := stripQ) (stripRead
    := stripRead) (x := x) (c := c) (P₀ := P₀) (b₀ := b₀) (henv₀ := henv₀) (D := D) (bZ := bZ) (HoutL := HoutL)
    (isIslandC := isIslandC) (hisl := hisl) (frames := frames) (v₀ := v₀) (hv₀ := hv₀) (hoff₀ := hoff₀) (hρ₀ :=
    hρ₀) (hy₀ := hy₀) (hσ₀ := hσ₀) (vR := vR) (q := q) (hv := hv) (U := U) (hn := hn) (hI := hI) (hslice :=
    hslice) (SHZ := SHZ) (β := β) (hcoreK := hcoreK) (hpw := hpw) (hties := hties) (hwalk := hwalk) (hact := hact)
    (hc := hc) (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (hsv := hsv) (hKn := hKn) (hcount :=
    hcount) (hlen₀ := hlen₀) (hlenY := hlenY) (hsvR := hsvR) (hleafF := hleafF) (hpure := hpure) (hcN := hcN)
    (htabT := htabT) (hletM := hletM) (hsplit := hsplit) (honeM := honeM) (valsZ := valsZ) (KsZ := KsZ) (hB := hB)
    (hturns := hturns) (hO := hO) (hst := hst) (arity := arity) (qa := qa) (φ := φ) (codesP := codesP) (hcodes :=
    hcodes) (Dr := Dr) (hDr := hDr) (Zs := Zs) (h₀ := h₀) (hocc := hocc) (hroot := hroot) (houtP := houtP) (hinP
    := hinP) (hcR := hcR) (hTv := hTv) (hletv := hletv) (hvis := hvis) (hrep := hrep) (hZ := hZ) (hLN := hLN) (hp
    := hp) (hclose := hclose) (hdisj := hdisj) (hU := hU) (s₀ := s₀) (hone := hone) (expK := expK) (coordsK :=
    coordsK) (hexp := hexp) (hco := hco)
  have hv' : RowVisitsAt code act (EvenProg.inPC (TL) (XR) (eraseDecorated P₀)) (EvenProg.outPC (TL) (XR)
      (eraseDecorated P₀)) (eraseDecorated P₀) (ARZ) HoutL carriesC isIslandC v₀ vR q := by
    rw [inPC_congr (eraseDecorated P₀) (TL) (X := XR) (X' := XF) rfl,
      outPC_congr (eraseDecorated P₀) (TL) (X := XR) (X' := XF) rfl]
    exact hv
  have hLab := routeCoreLabelsM_reads (N := N) (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := R0r) (H := HV) (d := d) (T := TL)
    (readers := (R0r).readerCount) (hreaders := hreaders) (un := un) (hun := hun) (act := act) (leafRP := leafRP)
    (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokProgram) (carriesC := carriesC) (eI := eI)
    (envInP := ENVR) (X := XR) (letterP := nameLetterProgram (nmsX)) (letter_run := routeLetter_val (CdX))
    (code := code) (code₀ := code₀) (mvProgram := moveRtProgram (TL) (R0r).readerCount hreaders un hun act) (sliceLP := sliceLP)
    Pt locLP stripLP leafLP K0 K1 Cw ew LOCP LEAFP stripVPL hr (KTR) UNL (termToksProgram (RTr) HV) (INLP) hr0 hdir
    (KmaxR) (RI.leafKOR (RLX))
    (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR (RLX))
      (RI.locKeysR (RLX)) coordsK) (routeWordLenProgram Tb LB Gl (R0r) d) σ₀ CoreShape.inLetter dD x c P₀ b₀ henv₀ isIslandC
    hisl hlocL hstripL hleafL
  have hy := EvenProg.rowVisit_mem_visitedCores hv' hn hI σ₀
  rw [hv₀, hρ₀] at hy
  have hlabT : ∀ dsc a, Dr x a → (WST).labR x dsc a = (WS).labR x dsc (φ a) := by
    intro dsc a ha
    rcases dsc with ⟨d1, d2, d3, _ | p⟩
    · exact DescLabels.comap_labR_of_codes (L := KLX) (arity := arity) (codesP := codesP) (hcodes a ha) _
    · show (comapQueryProgram codesP stripQ).run ((x, p), List.ofFn a) = stripLab x p (φ a)
      rw [comapQueryProgram_run, hcodes a ha]
      exact stripRead x p (φ a)
  have hlabDT : ∀ t' a, Dr x a → (WST).labD x t' a = (WS).labD x t' (φ a) := fun t' a ha =>
    DescLabels.comap_labD_of_codes (L := KLX) (arity := arity) (codesP := codesP) (hcodes a ha) t'
  have eR : (WST).readP.run x = Kd.readP.run x := hKr.symm
  have eV : (WST).valsProgram.run = Kd.valsProgram.run := hKv.symm
  have eD : (WST).dirP.run x = Kd.dirP.run x := hKdir.symm
  have eRK : ∀ dsc a, Dr x a → Kd.labR x dsc a = (WST).labR x dsc a := fun dsc a ha =>
    (hlabK dsc a ha).trans (hlabT dsc a ha).symm
  have eDK : ∀ t' a, Dr x a → Kd.labD x t' a = (WST).labD x t' a := fun t' a ha =>
    (hlabDK t' a ha).trans (hlabDT t' a ha).symm
  have eSeg : (WST).segment.rdsProgram.run x = Kd.segment.rdsProgram.run x := by
    rw [DescLabels.segment_rdsP_run, DescLabels.segment_rdsP_run, eR, eV]
  have eRds : labelsRds W (WST).segment F x = labelsRds W Kd.segment F x := labelsRds_congr_runs rfl rfl rfl eR eV eD
  have eFold : FoldRel (Dr x) (fun _ _ => False) (labelsLab W (WST).segment F x) pre =
      FoldRel (Dr x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre := funext fun i =>
    foldRel_congr_dom (fun _ _ => False) (labelsLab W Kd.segment F x)
      (fun ℓ a ha => labelsLab_congr_desc W F eR eD (fun dsc => (eRK dsc a ha).symm) (fun t' => (eDK t' a ha).symm) ℓ)
      pre i
  have hcRT : ∀ v, RowVisits (WkL).code (WkL).act (WkL).inProgram (WkL).outP (WkL).ws (WkL).AL (WkL).HoutL carriesC
      (fun _ => false) (v₀.comap φ) v → ∀ f g, v.node = .comp f g → ∀ z, Dr x z → v.CompRelift (R0r).readerCount
        (WkL).code (WkL).act (WkL).inProgram (WkL).outP (WkL).ws (WkL).AL (WkL).HoutL f g z := by
    intro v hv f g hn' a ha
    obtain ⟨w, hw, rfl⟩ := RowVisits.exists_comap (AL := (WkR).AL) (HoutL := (WkR).HoutL) φ hv
    exact hcR w hw f g hn' (φ a) (hDr a ha)
  have hTvT : ∀ v, RowVisits (WkL).code (WkL).act (WkL).inProgram (WkL).outP (WkL).ws (WkL).AL (WkL).HoutL carriesC
      (fun _ => false) (v₀.comap φ) v → ∀ f g, v.node = .tensor f g → ∀ z, Dr x z → v.TensorMoves (R0r).readerCount
        (WkL).code (WkL).act (WkL).inProgram (WkL).outP (WkL).ws (WkL).AL f g z := by
    intro v hv f g hn' a ha
    obtain ⟨w, hw, rfl⟩ := RowVisits.exists_comap (AL := (WkR).AL) (HoutL := (WkR).HoutL) φ hv
    exact hTv w hw f g hn' (φ a) (hDr a ha)
  have hletvT : ∀ v, RowVisits (WkL).code (WkL).act (WkL).inProgram (WkL).outP (WkL).ws (WkL).AL (WkL).HoutL carriesC
      (fun _ => false) (v₀.comap φ) v → ∀ z, Dr x z → ∀ {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ},
      CExpr.expandVars (routeEx X) (WkL).ws v.node = some (E, ps) → TSel.letters (v.outSel (R0r).readerCount
        (WkL).code (WkL).act (WkL).inProgram (WkL).outP (WkL).ws (WkL).AL (WkL).HoutL z) = E.2.1 := by
    intro v hv a ha E ps hE'
    obtain ⟨w, hw, rfl⟩ := RowVisits.exists_comap (AL := (WkR).AL) (HoutL := (WkR).HoutL) φ hv
    exact hletv w hw (φ a) (hDr a ha) hE'
  have Dt :=
    routeCoreLeafDataI (X := X) (ML := M) (hML := hML) (hreaders := hreaders) (VC := VC) (Kd₀ := KLT)
      (sP := sP) (valsS := valsS) (stripLab := fun x' p a => (comapQueryProgram codesP stripQ).run ((x', p), List.ofFn a))
      (stripQ := comapQueryProgram codesP stripQ) (stripRead := fun _ _ _ => rfl) (pc := PC)
      (shapeAt := SHAPE) (ρc := vR.ρ) (W := W) (F := F) (D := Dr) (x := x) (pre := pre) (sv := sv)
      (blk := blk) (hpre := by rw [eRds]; exact hpre) (Lb := Lb) (hLb := by rw [eRds]; exact hLb) (un := un)
      (hun := hun) (act := act)
      (tl := routeTypedLetter (nmsX) (sVX)) (loT := loT) (hτ := hτ) (Pw := P₀) (D₀Z := fun a => D₀Z (φ a))
      (hcountR := hcountR) (vZ := fun a => vZ (φ a)) (κ := κ) (hunlo := hunlo)
      (hlo := hloF)
      (hdual := routeTypedLetter_dual (TDX) (fdX) (cjX) (sVX) (CdX) mate)
      (hmate := routeLifted_σ_lo_dual (TDX) (fdX) (cjX) (sVX) (CdX) mate) (hS := hS) (code := code)
      (HoutL := fun a => HoutL (φ a))
      (Ev := EvT) (closeL := RI.closeL) (localL := LOCL) (leafL := RI.leafL) (carries := carriesC) (Tab := Tab)
      (Rd := Rd) (l := l) (s := s) (t := t) (U := U) (vm := vR.comap φ) (hcl := hn) (h₀ := RowVisits.comap φ h₀)
      (hocc := hocc) (hroot := hroot) (houtP := houtP) (hinP := hinP)
      (hcR := hcRT) (hTv := hTvT) (hletv := hletvT)
      (hvis := hvis) (hrep := hrep) (hZ := hZ) (hLN := hLN) (hp := hp) (hclose := hclose)
      (hdisj := fun l' hl' => by
        have h2 := RI.strip_disj l' (by rw [hst]; exact hl')
        exact ⟨h2.1, by simp [h2.1, h2.2]⟩)
      (hU := hU) (tq := TQ) (β := β) (hL := hL) (posD := POSD) (tokOfBlock := TOBS) (hdir := hdir)
      (hcount := hcount) (turnsL := fun s' off ρ a => (TNL) s' off ρ (φ a))
      (turnsProgram := fun s' off ρ a => (TNP) s' off ρ (φ a)) (lhT := LHT) (phT := PHT) (idIdx := idIdx) (wtIdx := wtIdx)
      (repB := repB) (op := op) (cls := cls) (colMap := colMap) (dg := dg) (ξR := fun t' => (SHP).run (E0, (t', 1)))
      (hshR := fun t' ρ' => EvenProg.routeShapeProgram_run_lift _ t' ρ' 1)
      (hpcU := by rw [EvenProg.rootAt_f, EvenProg.tokens_length_comp]; omega)
      (htokB := hR.2.2.2.1)
      (hE := hR.1)
      (hP := hR.2.1)
      (hSh := hR.2.2.1) (Hn := Hn) (HW := by rw [eFold]; exact HW)
      (hreach := hreach) (hrefs := hrefs) (hfib := hfib) (hplace := by rw [eSeg, eR]; exact hplace) (hlen := hlen)
      (σ := fun a => vR.σ (φ a)) (hsv := hsvS) (hblk := by rw [eSeg, eR]; exact hblk)
      (c := c) (ρ₀ := 1) (σ₀ := σ₀) (hread := hLab.1) (hvals := hLab.2) (hy := hy) (s₀ := s₀)
      (hone := hone)
      (hlabIn := hR.2.2.2.2.1)
      (htcl := by
        have := EvenProg.tokens_length_pos U
        rw [EvenProg.rootAt_f, EvenProg.tokens_length_comp]
        omega)
      (k := hR.2.2.2.2.2.choose) (hclk := hR.2.2.2.2.2.choose_spec.1) (hkl := hR.2.2.2.2.2.choose_spec.2.1)
      (hlabCl := hR.2.2.2.2.2.choose_spec.2.2)
  exact Dt.relabel Kd sv ovR hKr hKv hKdir eRK eDK (fun _ _ => Iff.rfl) hov

set_option maxHeartbeats 200000
set_option maxRecDepth 512
end RouteXData

end SymPlGH.Record.Direct
