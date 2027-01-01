module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreAtFam
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafReadsX
public import SymPlGH.Even.Direct.Route.RouteIslandCoreWalk
public import SymPlGH.Evaluation.Odd.Record.Core.CoreShapeCap
public import SymPlGH.Evaluation.Odd.Record.KeyFunctions
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOffsets
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSegTokens
public import SymPlGH.Even.Direct.Route.RouteLegWalkX
public import SymPlGH.Even.Direct.Route.RouteHandleRouteKL
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The facts of a visited island core of a family at the route from the core-read facts of its entry

Lemmas 14.36 and 14.37, at the lifts of the letters
(Section 14), with Lemma 12.4.

At a context of a family of texts on the expansion of the route at its table, the walk of the cores at the relifting
algebra (`routeCoreWalkR`) at the start reading, the values of the shared group words and the twists of the start
marks of the context, with the output handles of the walk, is the walk of the island cores of the context on the
tuples of codes (`routeCoreWalkFam`), and the root of the walk of the text is its root (`routeCoreRootFam`). So the
places and the shapes of the readings of a visited core given by the core-read facts of the entry
(`routeCoreLeafReads_routeX`), at the labels `routeCoreLabelsM` with the readings of the word subdivisions, are those
of the walk of the cores of the context; a range `r` above the range of the shapes (`shapeCap`) bounds the codes of
the shapes and the directions, and an island core is read by the walk (`islandCoreCK_walk`). The facts of the core at
the route follow (`routeCoreAtOfCodes`): `routeCoreAtX`, also from the facts of the context and of the core
(`RouteCoreAtXCtx.toCoreAt`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB tableB lensOf WInfo wIsB windowsOf nameLetterProgram)
open SymPlGH.Record.Direct.CutGraph (kPSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  SmallToks ntok WRes wgRsBits colBits plBits pcolBits svColBits NoDupRef letterBits permsBits swBits eBits TDBase)

section RouteCoreAtX

attribute [local instance] Classical.propDecidable

without_info_trees
set_option hygiene false in
/-- The expansion of the route at its table. -/
local notation "XF" => (Cd.routeExpansion fd cj railT table)
without_info_trees
set_option hygiene false in
/-- The walk at a context. -/
local notation "𝕎" => (routeWalkFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M
    (XF) op hop couponOutL
  carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f
      hEf hlo hdual hmate Hout Qw
  B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup)
without_info_trees
set_option hygiene false in
/-- The cast of the tuples of the record to the tuples of the text at a context. -/
local notation "𝕔" x => (routeCast TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M τ
    (XF)
  (SelAlg.explicit (TDd.datum fd cj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x)
without_info_trees
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => (RouteD TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M τ
    (XF)
  (SelAlg.explicit (TDd.datum fd cj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity x)
without_info_trees
set_option hygiene false in
/-- The typed decorated program at a context. -/
local notation "ℙ𝕋" x => (typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (XF).letterOf (routeTypedLetter nms sV) (Pf
    x))
without_info_trees
set_option hygiene false in
/-- The typed reading of the walk at a context and a tuple of codes. -/
local notation "𝔻𝕋" x => (rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (XF) TDd.lo un hcount
    hτ (Pf x) (cf x) (mkf x)
  (Wsf x) (D₀f x))
without_info_trees
set_option hygiene false in
/-- The typed oracle of the walk at a context and a tuple of codes. -/
local notation "𝕆𝕣" x => (rwOr TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (XF) hreaders₀ hτ (Pf
    x) (cf x) (Tmf x) (Wof x)
  (wpf x))
without_info_trees
set_option hygiene false in
local notation "𝕎ℤ" x => (routeCoreWalkFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd
    hrL M (XF) op hop
  couponOutL carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof
      wpf D₀f hEf hlo hdual
  hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x)
without_info_trees
set_option hygiene false in
local notation "ℝℤ" x => (routeCoreRootFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd
    hrL M (XF) op hop
  couponOutL carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof
      wpf D₀f hEf hlo hdual
  hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x)
without_info_trees
set_option hygiene false in
local notation "𝕫𝕔" x => fun a => (𝕎 x).cz ((𝕔 x) a)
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
local notation "ENVR" => (routeEnvInP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL) hreaders (XR)
  (nameLetterProgram nms) (routeLetter_val Cd) (routeTypedLetter nms sV) tlP htl act slot0 loProgram railP hrail leafFlagP
  eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀)
without_info_trees
open scoped Notation.FACTS_2
without_info_trees
set_option hygiene false in
/-- The turns of the entry at a tuple. -/
local notation "TZR" => fun z : Fin (psf x).length → Fin d => entryTurns railP eI exprP PcP phiP sharedP origTP
    trLabel stripLP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The values of the members of the turns of the entry at a tuple. -/
local notation "VZR" => fun z : Fin (psf x).length → Fin d => entryVals code (TL) (XR) act railP eI exprP PcP phiP
    sharedP origTP
  (x, List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The bound of the turn slots of the local and leaf entries of the route. -/
local notation "KTR" => (RI.turnKR railT)
without_info_trees
set_option hygiene false in
/-- The merged table of the turn slots of the entry at a tuple. -/
local notation "MZR" => fun z : Fin (psf x).length → Fin d => routeMerged (sharedP.run (x, List.ofFn z)) (PcP.run (x,
    List.ofFn z))
  (phiP.run (x, List.ofFn z)) railP.run (sharedP.run (x, List.ofFn z)).turns (origTP.run (x, List.ofFn z))
without_info_trees
open scoped Notation.CAP_2
without_info_trees
set_option hygiene false in
local notation "OZR" => fun z => routeOracleExt Cd fd cj railT RI.keptTable (TL) hreaders (eraseDecorated (Pf x)) (Pf x)
  ((TZR) z) ((VZR) z) RI.leafL (cf x)
without_info_trees
open scoped Notation.CUP_2
without_info_trees
set_option hygiene false in
/-- The expansions at the shape keys over the compressed programs of the contexts. -/
local notation "EXK" => (expOfKeyU (XR) (fun ξ => eraseDecorated (Pf ξ)))
without_info_trees
set_option hygiene false in
/-- The turn coordinates at the shape keys over the compressed programs of the contexts. -/
local notation "COK" => (coordsOfKeyU (XR) (fun ξ => eraseDecorated (Pf ξ)) (fun ξ => RI.routeWP railT (Pf ξ)))
without_info_trees
set_option hygiene false in
local notation "KmaxR" => (RI.leafNVR railT + (KTR) * RI.leafNWR railT + (KTR) + 1)
without_info_trees
open scoped Notation.UW_2
without_info_trees
set_option hygiene false in
/-- The start reading of a context at a tuple of codes. -/
local notation "𝐃₀ℤ" => fun z : Fin (psf x).length → Fin d => D₀f x (List.ofFn z)
without_info_trees
set_option hygiene false in
/-- The values of the shared group words of a context at the leaves of a tuple of codes. -/
local notation "𝐯ℤ" => fun (z : Fin (psf x).length → Fin d) (h : ℕ) => (pairValue hτ.act hτ.mul (Wsf x)
  (liftLeaf (routeLiftedU TDd fd cj sV Cd) code (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (XF)
    (eraseDecorated (Pf x))) (cf x) (List.ofFn z)) h).left
without_info_trees
set_option hygiene false in
/-- The twists of the decorations of a context from the typing table of its start marks. -/
local notation "𝛋ℤ" => (routeKappaL (routeLiftedU TDd fd cj sV Cd) (XF) (eraseDecorated (Pf x)) (cf x) (mkf x) (Wsf x)
  (Pf x))
without_info_trees
set_option hygiene false in
/-- The output handles of the walk of a context at a tuple of codes, retyping their outputs. -/
local notation "𝐇ℤ" => fun z : Fin (psf x).length → Fin d => rwHO TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount
  hreaders code (XF) (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hτ (Pf x) (cf x) (mkf x) (Wsf x) (D₀f x)
  hlo hdual hmate (List.ofFn z) (Hout x (List.ofFn z))
without_info_trees
open scoped Notation.LOT
without_info_trees
open scoped Notation.HLT
without_info_trees
open scoped Notation.HLF
without_info_trees
open scoped Notation.EL_2
without_info_trees
open scoped Notation.PT_3
without_info_trees
set_option hygiene false in
local notation "DZ" => fun z => tdReading (𝐃₀ℤ z) (LOT) un hcount (𝐯ℤ z) (Pf x) act 𝛋ℤ
without_info_trees
set_option hygiene false in
local notation "HCZ" z => (refCons_typed (TL) un (XR).letterOf (routeTypedLetter nms sV) (Pf x) (DZ z)
  (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) (routeTypedLetter_dual TDd fd cj sV Cd mate)
  (HLT) hunlo)
without_info_trees
set_option hygiene false in
local notation "ARZ" => fun z => liftSelReliftTD (XR).letterOf (routeTypedLetter nms sV) (LOT) hτ (Pf x) (𝐃₀ℤ z) un
    hcount
  (𝐯ℤ z) 𝛋ℤ hun hunlo (HLT) (routeTypedLetter_dual TDd fd cj sV Cd mate)
  (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) hS
without_info_trees
open scoped Notation.ILF_2
without_info_trees
open scoped Notation.IXF_2
without_info_trees
set_option hygiene false in
/-- The environment of the walk at the lifts of the expression at a tuple. -/
local notation "EZ" z => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run
  ((((cf x), (Pf x)), List.ofFn z), bZ z)
without_info_trees
set_option hygiene false in
/-- The shapes of the readings at the tokens, on the environment of the walk at the lifts. -/
local notation "SHP" => (EvenProg.routeShapeProgram Tb LB Gl (R0r) HV d (KmaxR) (RI.leafKOR railT) code₀ locLP stripLP leafLP
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) (COK)) (routeWordLenProgram Tb LB Gl (R0r) d))
without_info_trees
set_option hygiene false in
local notation "WkR" => (routeCoreWalkR (R0r) d (TL) (R0r).readerCount hreaders un hun act (XF)
  (routeTypedLetter nms sV) (LOT) hτ (Pf x) 𝐃₀ℤ hcount 𝐯ℤ 𝛋ℤ hunlo (HLF)
  (routeTypedLetter_dual TDd fd cj sV Cd mate) (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) hS code 𝐇ℤ)
without_info_trees
local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr
without_info_trees
set_option hygiene false in
/-- The keyed handle program of the local maps at the lifts. -/
local notation "LOCP" => (EvenProg.locHPKL Tb LB Gl (R0r) HV d hr Pt code hrL (XR) wt Cons lift ty lmatL (RI.locKeysR
    railT) (KTR) KR UW)
without_info_trees
set_option hygiene false in
/-- The keyed handle program of the leaves at the lifts. -/
local notation "LEAFP" => (EvenProg.leafHPKU Tb LB Gl (R0r) HV d hr Pt code hrL un hun wt Cons
  prowL (RI.leafKeysR railT) (RI.leafNVR railT) (RI.leafNWR railT) (KTR) (RI.leafKOR railT) KR UW (EXK) (COK))
without_info_trees
set_option hygiene false in
/-- The keyed handles of the local maps at the tuples. -/
local notation "LHK" => fun z => localHKL code hr hrL (eraseDecorated (Pf x)) (RI.routeWP railT (Pf x)) (decoAlg PT
    (DZ z)) Pt
    (XR) ((OZR) z) wt Cons
  lift ty lmatL
without_info_trees
set_option hygiene false in
/-- The keyed handles of the leaves at the tuples. -/
local notation "PHK" => fun z => leafHKL code hr hrL (eraseDecorated (Pf x)) (RI.routeWP railT (Pf x)) (decoAlg PT (DZ
    z)) Pt
    (XR) ((OZR) z) wt Cons
  (ARZ z) prowL (KTR)
without_info_trees
set_option hygiene false in
/-- The untyping of the letters. -/
local notation "UNL" => fun x : (Σ a : Fin (RTr).letters, Fin ((RTr).readerCount a)) =>
  (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin (R0r).letters, Fin ((R0r).readerCount a))
without_info_trees
set_option hygiene false in
local notation "EvR" => (routeCoreEval (R0r) d (TL) (R0r).readerCount hreaders Pt WkR RI.closeL RI.localL RI.stripL LHK
    SHZ PHK)
without_info_trees
open scoped Notation.E0_5
without_info_trees
set_option hygiene false in
local notation "WS" => (withStrips (routeCoreLabelsM Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act
    leafRP leafOP
  islandColP islandTokProgram carries eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀ (moveRtProgram (TL)
    (R0r).readerCount hreaders un hun act) sliceLP Pt
      locLP stripLP leafLP K0 K1 Cw ew
  LOCP LEAFP stripVPL hr (KTR) UNL (termToksProgram (RTr) HV) inLP (pos_of_shapeCap_le hcap) (lt_of_shapeCap_le hcap)
      (KmaxR) (RI.leafKOR railT)
  (routeTurnLU Tb LB Gl (R0r) HV d KR UW (RI.leafKeysR railT)
      (RI.locKeysR railT) (COK)) (routeWordLenProgram Tb LB Gl (R0r) d) 1 σ₀ ξIn dD) sP
  valsS stripLab stripQ stripRead)
without_info_trees
set_option hygiene false in
local notation "P0" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR vR) cl U, tq + cl.tokens.length, β)
without_info_trees
set_option hygiene false in
/-- The blocks of the first arms of the composites of the walk of the core, at the root tokens of the composites. -/
local notation "TOB" => (tokOfBlock carries (isLeafC RI.leafL) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.1.row.node)
  (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of WkR × ℕ × ℕ => p.2.2) (CoreVisit.atCL WkR)
  (CoreVisit.atCR WkR EvR RI.leafL nC carries) (CoreVisit.atTL WkR) (CoreVisit.atTR WkR EvR RI.leafL nC carries)
  (coreWidth M.blocks (coreDirN Pt) nC) P0)
without_info_trees
set_option hygiene false in
local notation "OUT" => fun z => outOL code act (EvenProg.inPC (TL) (XR) (eraseDecorated (Pf x)))
  (EvenProg.outPC (TL) (XR) (eraseDecorated (Pf x))) (eraseDecorated (Pf x)) (ARZ z) (𝐇ℤ z) vR.node (vR.y z) vR.off vR.ρ
      (vR.σ z)

without_info_trees
variable {Vt : Type} [Fintype Vt] [DecidableEq Vt] {K' : Type} [Field K'] {e' : K' →+* ℂ} {nms : List ℕ}
  {dimOf : ℕ → ℕ}
  (TDd : EvenDatumCore K' e' (typedNames Vt nms) (typedDimOf dimOf)) {L : ExactFieldPresentation} [StarRing L.K] (fd :
      ℂ → L.K)
  (cj : L.K →+* L.K) (sV : Letter → Equiv.Perm Vt) (laws : (TDd.datum fd cj).Laws)
  (Cd : EvenDatumCore K' e' nms dimOf)
  (railT : Letter → Bool)
  {table : ℕ → (u v : Word) → Option (OExpr (Cd.datum fd cj).signature (u.map Cd.lo) (v.map Cd.lo))}

without_info_trees
variable
  (A : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K)
  (act : Equiv.Perm Vt → (TDd.datum fd cj).Perms → (TDd.datum fd cj).Perms)
  (hreaders : ∀ l a, (TDd.datum fd cj).readerCount ((routeLiftedU TDd fd cj sV Cd).lo l a) = (Cd.datum fd
      cj).readerCount a)
  {q : ℕ} (hq : (TDd.datum fd cj).slotWidth ≤ q)
  {d : ℕ} (code : (TDd.datum fd cj).Perms ↪ Fin d) (hrd : ∀ a, (TDd.datum fd cj).readerCount a ≤ d)
  (hrL : ∀ a, (Cd.datum fd cj).readerCount a ≤ d) (M : MoritaLines (TDd.datum fd cj) laws)
  {τ : Equiv.Perm Vt → Equiv.Perm (Σ t, Fin ((TDd.datum fd cj).slots t))}
  (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((TDd.datum fd cj).sortFrame hq Finset.univ) op)
  (couponOutL : Equiv.Perm Vt → Fin (Cd.datum fd cj).signature.coupons → (TDd.datum fd cj).Perms → TSel (Cd.datum fd
      cj).readerCount →
    TSel (Cd.datum fd cj).readerCount)
  (carries : Fin (Cd.datum fd cj).signature.coupons → Bool) (island : CExpr (Cd.datum fd cj).signature → Bool)
  (un : Fin (TDd.datum fd cj).letters → Fin (Cd.datum fd cj).letters)
  (hun : ∀ x, (TDd.datum fd cj).readerCount x = (Cd.datum fd cj).readerCount (un x))
  (hunlo : ∀ l a, un ((routeLiftedU TDd fd cj sV Cd).lo l a) = a)
  (hS : (routeLiftedU TDd fd cj sV Cd).ActsOnSorts (Cd.datum fd cj).readerCount hreaders act)
  (hcount : ∀ a, (Cd.datum fd cj).readerCount (un a) = (TDd.datum fd cj).readerCount a)
  (hreaders₀ : ∀ l a, (TDd.datum fd cj).readerCount ((routeLiftedU TDd fd cj sV Cd).lo l a) =
    (Cd.datum fd cj).readerCount a)
  (hτ : SlotTwist (routeLiftedU TDd fd cj sV Cd) A act (Cd.datum fd cj).readerCount hreaders τ)
  {Ctx : Type} (Pf : Ctx → DecoProgram) (cf : Ctx → CExpr (Cd.datum fd cj).signature) (mkf : Ctx → StartMarks)
  (Tmf : Ctx → List (ℕ × DecoSel (Cd.datum fd cj) ℕ)) (Wsf Wof : Ctx → List GroupWordNode)
  (wpf : Ctx → CExpr (Cd.datum fd cj).signature → List ℕ)
  (D₀f : Ctx → List (Fin d) → DecoReading (Cd.datum fd cj))
  {e₀f : Ctx → OExpr (Cd.datum fd cj).signature [] []} {psf : Ctx → List ℕ}
  (hEf : ∀ ξ, CExpr.expandVars (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) (cf ξ) = some (⟨[], [],
      e₀f ξ⟩, psf ξ))

without_info_trees
variable
  (hlo : ∀ x l, TDd.lo ((routeTypedLetter nms sV) x l) = (routeLiftedU TDd fd cj sV Cd).lo l ((Cd.routeExpansion fd cj
      railT table).letterOf x))
  (hdual : ∀ x l, (routeTypedLetter nms sV) (dualLetter x) ((routeLiftedU TDd fd cj sV Cd).σ ((Cd.routeExpansion fd cj
      railT table).letterOf x) * l) = dualLetter ((routeTypedLetter nms sV) x l))
  (hmate : ∀ x, (routeLiftedU TDd fd cj sV Cd).σ ((Cd.routeExpansion fd cj railT table).letterOf (dualLetter x)) =
    ((routeLiftedU TDd fd cj sV Cd).σ ((Cd.routeExpansion fd cj railT table).letterOf x))⁻¹)
  (Hout : ∀ ξ, (Y : List (Fin d)) → CExpr (Cd.datum fd cj).signature → List (Fin d) → ℕ → Equiv.Perm Vt →
      (rwAL TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
          (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ)
        (D₀f ξ) hlo hdual hmate Y).Sel →
      (rwAL TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
          (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ)
        (D₀f ξ) hlo hdual hmate Y).Sel)
  (Qw : Ctx → CExpr (Cd.datum fd cj).signature → SelWord (TDd.datum fd cj) → Prop)
  (B : ∀ ξ, RouteWalkLeafFacts TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders code hrd hrL M
      (Cd.routeExpansion fd cj railT table) couponOutL carries island (routeTypedLetter nms sV)
    TDd.lo
    un hun hunlo hS hcount hreaders₀ hτ (Pf ξ) (cf ξ) (mkf ξ) (Tmf ξ) (Wsf ξ) (Wof ξ) (wpf ξ) (D₀f ξ) hlo hdual hmate
      (fun Y => rwHO TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT
          table) (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hτ (Pf ξ) (cf ξ) (mkf ξ)
        (Wsf ξ) (D₀f ξ) hlo hdual hmate Y (Hout ξ Y)) (Qw ξ))
  (dflt : ∀ ξ, (r : Fin (Fintype.card ((routeLiftedU TDd fd cj sV Cd).RdVar (e₀f ξ) (CExpr.selectOf (Cd.routeExpansion
      fd cj railT table) (eraseDecorated
    (Pf ξ)) (hEf ξ))))) →
    Fin ((TDd.datum fd cj).slots ((TDd.datum fd cj).sortFrameSort Finset.univ
      ((TDd.datum fd cj).sortFrameCode Finset.univ ((TDd.datum fd cj).letterSort
        ((routeLiftedU TDd fd cj sV Cd).rdLetter (e₀f ξ) (CExpr.selectOf (Cd.routeExpansion fd cj railT table)
            (eraseDecorated (Pf ξ)) (hEf ξ)) r))
        (Finset.mem_univ _)))))
  (refOff : Ctx → ℕ × DecoLetter → Bool)
  (hclosed : ∀ ξ, hop.Closed ((routeLiftedU TDd fd cj sV Cd).textLayout laws hq (e₀f ξ) (CExpr.selectOf
      (Cd.routeExpansion fd cj railT table)
    (eraseDecorated (Pf ξ)) (hEf ξ))
    Finset.univ τ (occTwist (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ))
      (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)))
          (hEf ξ) M)
    (rwPi TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders M (Cd.routeExpansion fd cj railT table) hτ
        (Pf ξ) (cf ξ) (hEf ξ))
    (rwPi_spec TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders M (Cd.routeExpansion fd cj railT
        table) hτ (Pf ξ) (cf ξ) (hEf ξ))
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (occPermitted (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ))
      (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)))
          (hEf ξ) M (routeMat Cd fd cj) A (Cd.datum fd cj).readerCount
        hreaders)
    (fun _ => Finset.mem_univ _) []))
  (hD : ∀ ξ, PreservesRelation op (rwD TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq M
      (Cd.routeExpansion fd cj railT table) hτ (Pf ξ) (cf ξ) (hEf ξ)))
  (hRD : ∀ ξ, ∀ z, rwD TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq M (Cd.routeExpansion fd cj
      railT table) hτ (Pf ξ) (cf ξ) (hEf ξ) z →
    RouteDom (Cd.datum fd cj).readerCount code (fun k ρ => (TDd.datum fd cj).LiftNatural laws
      (routeLiftedU TDd fd cj sV Cd).dim (routeLiftedU TDd fd cj sV Cd).σ ((routeLiftedU TDd fd cj sV Cd).passage laws)
      (routeMat Cd fd cj) A ρ k) (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table)
          (eraseDecorated (Pf ξ))) (cf ξ)
      (rwY TDd fd cj sV laws Cd hq code (Cd.routeExpansion fd cj railT table) (Pf ξ) (cf ξ) (hEf ξ) z))
  (hwb : ∀ ξ, ∀ g : CExpr (Cd.datum fd cj).signature, IsWordNode g →
    ∀ {E : Σ u v, OExpr (Cd.datum fd cj).signature u v} {ps' : List ℕ},
    CExpr.expandVars (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) g = some (E, ps') →
      ∀ p ∈ (wpf ξ) g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
  (hwn : ∀ ξ, ∀ g : CExpr (Cd.datum fd cj).signature, IsWordNode g → ((wpf ξ) g).Nodup)
  (hpos : ∀ a, 0 < (Cd.datum fd cj).readerCount a)
  (htvY : ∀ ξ, ∀ Y, (RouteDom (Cd.datum fd cj).readerCount code (fun k ρ => (TDd.datum fd cj).LiftNatural laws
      (routeLiftedU TDd fd cj sV Cd).dim (routeLiftedU TDd fd cj sV Cd).σ ((routeLiftedU TDd fd cj sV Cd).passage laws)
      (routeMat Cd fd cj) A ρ k) (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table)
          (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    TurnValuesAtK (TurnRefOK (refOff ξ)
        (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV) (Cd.routeExpansion fd cj railT table)
            (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf ξ) (wpf
          ξ)))
      (fun j => ((routeLiftedU TDd fd cj sV Cd).liftKinds 1 (e₀f ξ)).getD j .unit) (wordCoords (eraseDecorated (Pf ξ))
          (Cd.routeExpansion fd cj railT table)
        (wpf ξ) (cf ξ)) (psf ξ)
      (turnStartVar (mkf ξ).1 (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV)
          (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) hreaders₀ (cf
        ξ) (Tmf ξ) (Pf ξ) (wpf ξ)))
      (turnValue (Equiv.Perm Vt) τ (Wof ξ) (Pf ξ)
        (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV) (Cd.routeExpansion fd cj railT table)
            (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf ξ) (wpf
          ξ))
        (liftLeaf (routeLiftedU TDd fd cj sV Cd) code
          (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf
              ξ))) (cf ξ) Y))
      (turnLit (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV) (Cd.routeExpansion fd cj railT
          table) (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf
        ξ) (wpf ξ))) Y
      (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT
          table).letterOf (routeTypedLetter nms sV) (Pf ξ))
          (rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
              TDd.lo un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
        (rwOr TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
            hreaders₀ hτ (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf ξ)
          0))
  (hrailY : ∀ ξ, ∀ m (_hm : m < (wordCoords (eraseDecorated (Pf ξ)) (Cd.routeExpansion fd cj railT table) (wpf ξ) (cf
      ξ)).length),
    turnLit (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV) (Cd.routeExpansion fd cj railT
        table) (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf ξ)
      (wpf ξ)) m = none →
    ¬ TurnRefOK (refOff ξ) (routeTurnData (routeLiftedU TDd fd cj sV Cd) (routeTypedLetter nms sV) (Cd.routeExpansion
        fd cj railT table) (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ)
      (Tmf ξ) (Pf ξ) (wpf ξ)) m →
    ∃ (w : FreeGroup ℕ) (s₀ : Σ t, Fin ((TDd.datum fd cj).slots t)), ∀ Y, (RouteDom (Cd.datum fd cj).readerCount code
      (fun k ρ => (TDd.datum fd cj).LiftNatural laws (routeLiftedU TDd fd cj sV Cd).dim (routeLiftedU TDd fd cj sV Cd).σ
        ((routeLiftedU TDd fd cj sV Cd).passage laws) (routeMat Cd fd cj) A ρ k)
      (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)))
          (cf ξ) Y) →
      ∀ (t : Fin d) (x : Fin (TDd.datum fd cj).letters) (i : Fin ((TDd.datum fd cj).readerCount x)),
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT
            table).letterOf (routeTypedLetter nms sV) (Pf ξ))
            (rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT
                table) TDd.lo un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
          (rwOr TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
              hreaders₀ hτ (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf
            ξ) 0)[m]? = some t →
        (routeLiftedU TDd fd cj sV Cd).kindAt 1 (e₀f ξ) (wordCoords (eraseDecorated (Pf ξ)) (Cd.routeExpansion fd cj
            railT table) (wpf ξ) (cf ξ))[m] =
          .reader x →
        t.val = i.val →
          (⟨(TDd.datum fd cj).letterSort x, i⟩ : Σ sV, Fin ((TDd.datum fd cj).slots sV)) =
            FreeGroup.lift (fun j => twSlotList τ (liftLeaf (routeLiftedU TDd fd cj sV Cd) code
              (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf
                  ξ))) (cf ξ) Y j).1
                (liftLeaf (routeLiftedU TDd fd cj sV Cd) code
                  (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated
                      (Pf ξ))) (cf ξ) Y j).2) w s₀)
  (hfitY : ∀ ξ, ∀ Y, (RouteDom (Cd.datum fd cj).readerCount code (fun k ρ => (TDd.datum fd cj).LiftNatural laws
      (routeLiftedU TDd fd cj sV Cd).dim (routeLiftedU TDd fd cj sV Cd).σ ((routeLiftedU TDd fd cj sV Cd).passage laws)
      (routeMat Cd fd cj) A ρ k) (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table)
          (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    OracleFits (wpf ξ) (decoAlg (typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT
        table).letterOf (routeTypedLetter nms sV) (Pf ξ))
        (rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
            TDd.lo un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
      (rwOr TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
          hreaders₀ hτ (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y)
      (fun g σ => (Qw ξ) g (DecoSel.den (typedDecoProgram (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj
          railT table).letterOf (routeTypedLetter nms sV) (Pf ξ))
        (rwDT TDd fd cj sV Cd A act (Cd.datum fd cj).readerCount hreaders code (Cd.routeExpansion fd cj railT table)
            TDd.lo un hcount hτ (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y)
          σ)) (cf ξ) 0)
  (hcover₀ : ∀ ξ, ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity (e₀f ξ) →
    (j ∈ (psf ξ) ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) (Cd.routeExpansion fd cj railT table) (wpf ξ) (cf ξ)) ∨
      (routeLiftedU TDd fd cj sV Cd).FreeCoord laws (routeMat Cd fd cj) A 1 (e₀f ξ) j)
  (hcover : ∀ ξ, ∀ (g : CExpr (Cd.datum fd cj).signature) (ρ : Equiv.Perm Vt)
      {E : Σ u v, OExpr (Cd.datum fd cj).signature u v} {qs : List ℕ},
      CExpr.expandVars (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) g = some (E, qs) →
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ qs ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) (Cd.routeExpansion fd cj railT table) (wpf ξ) g) ∨
        (routeLiftedU TDd fd cj sV Cd).FreeCoord laws (routeMat Cd fd cj) A ρ E.2.2 j)
  (hcoup : ∀ ξ, ∀ (ρ : Equiv.Perm Vt) (k : Fin (Cd.datum fd cj).signature.coupons)
    (ℓ : (Fin (∑ j, LiftedLetters.textWidth (routeLiftedU TDd fd cj sV Cd) laws hq (e₀f ξ)
      (CExpr.selectOf (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) (hEf ξ)) j) → Fin q) →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (TDd.datum fd cj).Perms (Cd.datum fd cj).readerCount
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (Cd.datum fd cj).signature) k)),
    CExpr.CouponOccurs (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)) (cf ξ) k →
    PosNodes (routeLiftedU TDd fd cj sV Cd) hreaders couponOutL τ
      (fun z => liftLeaf (routeLiftedU TDd fd cj sV Cd) code
        (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ)))
            (cf ξ)
        (rwY TDd fd cj sV laws Cd hq code (Cd.routeExpansion fd cj railT table) (Pf ξ) (cf ξ) (hEf ξ) z))
      (LiftedLetters.textStart (routeLiftedU TDd fd cj sV Cd) laws hq (e₀f ξ) (CExpr.selectOf (Cd.routeExpansion fd cj
          railT table) (eraseDecorated (Pf ξ))
        (hEf ξ))
        Finset.univ τ (occTwist (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated
            (Pf ξ))
          (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf
              ξ))) (hEf ξ) M)
        (rwPi TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders M (Cd.routeExpansion fd cj railT table)
            hτ (Pf ξ) (cf ξ) (hEf ξ))
        (rwPi_spec TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders M (Cd.routeExpansion fd cj railT
            table) hτ (Pf ξ) (cf ξ) (hEf ξ))
        (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
        (occPermitted (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf ξ))
          (EvenProg.outPC (routeLiftedU TDd fd cj sV Cd) (Cd.routeExpansion fd cj railT table) (eraseDecorated (Pf
              ξ))) (hEf ξ) M (routeMat Cd fd cj) A
            (Cd.datum fd cj).readerCount
          hreaders)
        (fun _ => Finset.mem_univ _) [] (dflt ξ))
      (rwD TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq M (Cd.routeExpansion fd cj railT table)
          hτ (Pf ξ) (cf ξ) (hEf ξ)) ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ)

without_info_trees
variable {arity : Ctx → ℕ}
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU TDd fd cj sV Cd) laws hq (routeWalkFam TDd fd cj
      sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M (Cd.routeExpansion fd cj railT table)
      op hop couponOutL carries island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf
      Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY
      hcover₀ hcover hcoup x).e₀
    (CExpr.selectOf (Cd.routeExpansion fd cj railT table) (routeWalkFam TDd fd cj sV laws Cd A act (Cd.datum fd
        cj).readerCount hreaders hq code hrd hrL M (Cd.routeExpansion fd cj railT table) op hop couponOutL carries
        island (routeTypedLetter nms sV) TDd.lo un hun hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf
        hlo hdual hmate Hout Qw B dflt refOff hclosed hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x).ws
        (routeWalkFam TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M
        (Cd.routeExpansion fd cj railT table) op hop couponOutL carries island (routeTypedLetter nms sV) TDd.lo un hun
        hunlo hS hcount hreaders₀ hτ Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw B dflt refOff hclosed
        hD hRD hwb hwn hpos htvY hrailY hfitY hcover₀ hcover hcoup x).hE) j)

without_info_trees
variable {Bm : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K} {rail : Letter → Bool}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws Bm M rail table TR NT₀ states)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ)

without_info_trees
variable
  (leafRP leafOP : Program (WEnvL Tb Gl (Cd.datum fd cj) (Equiv.Perm Vt) d × WFrame (LiftSt (Equiv.Perm Vt) (TDd.datum
      fd cj).Perms) (List (Tok (TDd.datum fd cj) × ((Equiv.Perm Vt) × (Equiv.Perm Vt)))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok (TDd.datum fd cj) × ((Equiv.Perm Vt) × (Equiv.Perm Vt)))))
    (prodBitEncoding (wenvLBits Tb LB Gl (Cd.datum fd cj) (Equiv.Perm Vt) d) (wgFrBits (liftStBits (TDd.datum fd cj)
        (Equiv.Perm Vt)) (aToksBits (TDd.datum fd cj) (Equiv.Perm Vt))))
    (wgRsBits (aToksBits (TDd.datum fd cj) (Equiv.Perm Vt)) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (Cd.datum fd cj) (Equiv.Perm Vt) d × (WFrame (LiftSt (Equiv.Perm Vt) (TDd.datum
      fd cj).Perms) (List (Tok (TDd.datum fd cj) × ((Equiv.Perm Vt) × (Equiv.Perm Vt)))) ×
      List (Tok (TDd.datum fd cj) × ((Equiv.Perm Vt) × (Equiv.Perm Vt))))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (Cd.datum fd cj) (Equiv.Perm Vt) d) (prodBitEncoding (wgFrBits (liftStBits
        (TDd.datum fd cj) (Equiv.Perm Vt)) (aToksBits (TDd.datum fd cj)
      (Equiv.Perm Vt)))
      (aToksBits (TDd.datum fd cj) (Equiv.Perm Vt)))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (eI : BitEncoding Ctx) {d₀ : ℕ} (code₀ : (Cd.datum fd cj).Perms ↪ Fin d₀)
  (mate : ∀ x : Letter, sV (x.1, !x.2) = (sV x)⁻¹)
  (sliceLP : Program (WEnvL Tb Gl (Cd.datum fd cj) (Equiv.Perm Vt) d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb
      LB Gl (Cd.datum fd cj) (Equiv.Perm Vt) d) NB)
    (listBitEncoding ctokenBits))

without_info_trees
variable (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program ((TDd.datum fd cj).Perms × SelWord (TDd.datum fd cj)) (Fin M.blocks → Tb.Entry) (prodBitEncoding
      permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × (TDd.datum fd cj).Perms × SelWord (TDd.datum fd cj) × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × (TDd.datum fd cj).Perms × SelWord (TDd.datum fd cj) × SelWord (TDd.datum fd cj) × Fin
      M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin (TDd.datum fd cj).letters) NB (finBitEncoding (TDd.datum fd cj).letters))
  (trFbP : Program (Word × ℕ × (TDd.datum fd cj).Perms × SelWord (TDd.datum fd cj) × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks : ℕ)
  (tlP : Program (Letter × (Equiv.Perm Vt)) Letter (prodBitEncoding PB (liftBits (Equiv.Perm Vt))) PB)
  (htl : ∀ x l, tlP.run (x, l) = routeTypedLetter nms sV x l)
  (slot0 : (a : Fin (Cd.datum fd cj).letters) → Fin ((Cd.datum fd cj).readerCount a))
  (loProgram : Program Letter (Fin (Cd.datum fd cj).letters) letterBits (finBitEncoding (Cd.datum fd cj).letters))
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrail : ∀ a, railP.run (dualLetter a) = railP.run a)
  (leafFlagP : Program ℕ Bool NB BB)
  (exprP : Program (Ctx × List (Fin d)) (CExpr (Cd.datum fd cj).signature) (entryInBits eI d) compressBits)
  (PcP : Program (Ctx × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (Ctx × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (Ctx × List (Fin d)) (SharedPositions (Cd.datum fd cj)) (entryInBits eI d) (sharedPositionsBits
      (Cd.datum fd cj)))
  (origTP origIP : Program (Ctx × List (Fin d)) (List (ℕ × List (KeyPiece (Cd.datum fd cj)))) (entryInBits eI d) (kPSB
      (Cd.datum fd cj)))
  (marksProgram : Program (Ctx × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (c₀ : CExpr (TDd.datum fd cj).signature)

without_info_trees
/-- The datum letter of a letter, as a letter of the typed datum. -/
def routeLoAt : Letter → Fin (RTr).letters := TDd.lo

without_info_trees
/-- The datum letter of a typed letter of the route is the lifted letter of its datum letter at the kept table. -/
theorem routeLoAt_lift : ∀ x l, routeLoAt (TDd := TDd) (fd := fd) (cj := cj) (routeTypedLetter nms sV x l) =
    (TL).lo l ((XR).letterOf x) :=
  lo_routeTypedLetter TDd fd cj sV Cd

omit [StarRing L.K] in
without_info_trees
/-- The datum letter of a typed letter of the route is the lifted letter of its datum letter at the table. -/
theorem routeLoAt_liftF : ∀ x l, routeLoAt (TDd := TDd) (fd := fd) (cj := cj) (routeTypedLetter nms sV x l) =
    (TL).lo l ((XF).letterOf x) :=
  lo_routeTypedLetter TDd fd cj sV Cd

without_info_trees
/-- **The facts of a visited core of a family at the route from the core-read facts of its entry**
(Lemmas 14.36 and 14.37): at a context `x` of a family on the expansion of the route at its table, whose environment
at the empty tuple is the expression and the compressed program of the context, a core reached by the walk of the
cores at the relifting algebra of the context from the root of its text, with the premises of
`routeCoreLeafReads_routeX`, a range `r` above the range of the shapes, labels `Kd` with the read descriptors, the
descriptors of the blocks and the values of the labels `routeCoreLabelsM` with the readings of the word subdivisions
and agreeing with them on the domain at the codes of the cast tuples, the island oracle below the word nodes of the
text being the typed oracle of the walk, the leaf turn tuples read off the first slots, the kinds of the tokens of
the reached visits and the labels of the input letter and of the closure: the facts of the core at the route
(`routeCoreAtOfCodes`). -/
def routeCoreAtX (x : Ctx)
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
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
    (hcap : shapeCap (R0r).readerCount d (KmaxR) (RI.leafKOR railT) (coreDirN Pt) ≤ r)
    (σ₀ : HV)
    (ξIn : CoreShape (KmaxR) (RI.leafKOR railT))
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program Ctx (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))))
    (valsS : List (Fin r))
    (stripLab : (x' : Ctx) → ℕ → (Fin (psf x).length → Fin d) → Fin r)
    (stripQ : Program ((Ctx × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (stripRead : ∀ x' p (a : Fin (psf x).length → Fin d), stripQ.run ((x', p), List.ofFn a) = stripLab x' p a)
    (b₀ : EvenProg.TDBase Tb Gl)
    (henv₀ : (ENVR).run (x, []) = ((((cf x), (Pf x)), []), b₀))
    (D : (Fin (psf x).length → Fin d) → Prop)
    (bZ : (Fin (psf x).length → Fin d) → EvenProg.TDBase Tb Gl)
    (hisl : ∀ s : CExpr (R0r).signature, islandTokProgram.run s.tokens = island s)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act leafRP leafOP
      islandColP islandTokProgram
      carries eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀
        (moveRtProgram (TL) (R0r).readerCount hreaders un hun act) PT DZ (ARZ)
        (fun _ σ => σ.1) Cw ew x (List.ofFn z) (cf x) (Pf x) (bZ z) z 𝐇ℤ
      island)
    {vR : RowVisit (R0r).signature HV (Fin (psf x).length → Fin d) (fun z => (ARZ z).Sel) d}
    {tq : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC (TL) (XF) (eraseDecorated (Pf x))) (EvenProg.outPC (TL) (XF)
        (eraseDecorated
      (Pf x)))
      (eraseDecorated (Pf x)) (ARZ) 𝐇ℤ carries island (ℝℤ x) vR tq)
    {cl U : CExpr (R0r).signature}
    (hn : vR.node = .comp cl U)
    (hI : island (.comp cl U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt tq vR.node) = vR.node.tokens)
    (SHZ : (z : Fin (psf x).length → Fin d) → CExpr (R0r).signature → CExpr (R0r).signature → CExpr (R0r).signature →
      CExpr (R0r).signature → List (Fin d) → ℕ → HV → (RTr).Perms → HV → (ARZ z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    {β nC : ℕ}
    (hcoreK : SymPlGH.Record.Direct.IslandCoreCK RI.closeL RI.localL RI.stripL RI.leafL (.comp cl U))
    (hpw : ProbeWords (eraseDecorated (Pf x)) (isLocalC RI.closeL RI.localL) (isStripC RI.stripL) (.comp cl U))
    (hties : ∀ (s' : CExpr (R0r).signature) (q' v' : ℕ), EvenProg.SubAt (cf x) 0 0 s' q' v' → isLeafC RI.leafL s' =
        true →
      LeafTie (eraseDecorated (Pf x)) s')
    (hact : ∀ g, act 1 g = g)
    (hc : ∃ (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated (Pf x)) (cf x) = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l))
    (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (hleafL : ∀ l, leafLP.run l = RI.leafL l)
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ tq v,
      EvenProg.SubAt (cf x) 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) tq v →
      isLocalC RI.closeL RI.localL f = false →
      isStripC RI.stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt HV (RTr).Perms) (σ : (ARZ z).Sel), True → ∀ (ent : Fin M.blocks → Pt.Entry) (col : Fin
          M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt tq f, v, off, st, encTyped (TL) un (EZ z).2.1.2 σ.1)))
            col) ent =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col ent)
    (hKn : ∀ z, D z → 6 * (PT).length + 3 ≤ 20 * ((wenvLBits Tb LB Gl (R0r) HV d).size (EZ z) + K1) + 6)
    (ok : HV → Fin M.blocks → Prop)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated (Pf x)) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : HV)) 0)
    (hlenY : ∀ z, D z → (vR.y z).length = nVars (.comp cl U))
    (hsvR : ∀ z, D z → ((ARZ z).den (OUT z)).length = outLenC (eraseDecorated (Pf x)) (.comp cl U))
    (hleafF : ∀ l, leafFlagP.run l = RI.leafL l)
    (hpure : ∀ z, D z → ∀ o ∈ moveOrigins (phiP.run (x, List.ofFn z)) (origTP.run (x, List.ofFn z)), ∀ tq ∈ o.2,
      PiecePure (Pf x) railP.run tq)
    (hcN : (cf x).AddrsIn (NamedW nms (eraseDecorated (Pf x))))
    (htabT : ∀ l u v e, table l u v = some e →
      (RI.leafL l = false → ReadsInRunAt (TL) e) ∧ (RI.leafL l = true → ∃ Z, LeafReads (TL) (XF).letterOf e Z))
    (hletM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => NodeLetterFit (XF)
        (eraseDecorated
      (Pf x))
      (turnCoords (XF) (CUP) (eraseDecorated (Pf x))) ((MZR) z).1 (Pf x) J off) 1 (cf x) 0)
    (hsplit : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off =>
      ((wordKinds RI.stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((((MZR) z).1.lookup off).getD (.lit []))) ∧
      ((wordKinds RI.stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds RI.stripL trLabel J).getD 0 0 = 2 →
        MidAligned (Pf x) ((((MZR) z).1.lookup off).getD (.lit [])))) 1 (cf x) 0)
    (honeM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => leafFlagOf RI.leafL J = true →
      RefsOneLetter (Pf x) ((((MZR) z).1.lookup off).getD (.lit []))) 1 (cf x) 0)
    {kindAt : ℕ → ℕ} {y : ℕ × CExpr (Cd.datum fd cj).signature × ℕ × Equiv.Perm Vt}
    (hy : y = (EvenProg.rootAt tq vR.node, U, tq + cl.tokens.length, vR.ρ))
    (Kd : DescLabels eI q r arity (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))
      (dirDescBits M.blocks))
    (hKr : Kd.readP.run x = (WS).readP.run x) (hKv : Kd.valsProgram.run = (WS).valsProgram.run)
    (hKdir : Kd.dirP.run x = (WS).dirP.run x)
    (hlab : ∀ dsc a, (𝔻 x) a → Kd.labR x dsc a = (WS).labR x dsc ((𝕫𝕔 x) a))
    (hlabD : ∀ t' a, (𝔻 x) a → Kd.labD x t' a = (WS).labD x t' ((𝕫𝕔 x) a))
    (hOr : ∀ z k, k < nWord (cf x) → (OZR) z k = (𝕆𝕣 x) (List.ofFn z) k)
    (hDz : ∀ a, (𝔻 x) a → D ((𝕫𝕔 x) a))
    (hKP : ∀ w tv st, CoreReachedAt (𝕎ℤ x) (EvR) RI.leafL nC carries
        (CoreVisit.armCR (𝕎ℤ x) (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U, tq + cl.tokens.length, β) (w, tv, st) →
      coreKind (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL w.row.node = .leaf → ∀ z, D z →
        oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) w.row.node w.row.off =
          oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) w.row.node w.row.off)
    (hkind : ∀ p, CoreReachedAt (𝕎ℤ x) (EvR) RI.leafL nC carries
        (CoreVisit.armCR (𝕎ℤ x) (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U, tq + cl.tokens.length, β) p →
      (kindAt (EvenProg.rootAt p.2.1 p.1.row.node) = 0 →
        coreKind (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL p.1.row.node = .leaf) ∧
      (kindAt (EvenProg.rootAt p.2.1 p.1.row.node) = 1 → ∃ f₁ g₁, p.1.row.node = .comp f₁ g₁ ∧
        coreKind (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL (.comp f₁ g₁) = .local ∧
        (TOB) (coreArmBlock (𝕎ℤ x) (EvR) RI.leafL nC carries p.2.2 f₁) = EvenProg.rootAt p.2.1 p.1.row.node))
    (hin : ∃ inL : (Fin (arity x) → Fin q) → Σ a : Fin (Cd.datum fd cj).letters, Fin ((Cd.datum fd cj).readerCount a),
      (∀ a, (𝔻 x) a → ((𝕎ℤ x).AL ((𝕫𝕔 x) a)).den (vR.σ ((𝕫𝕔 x) a)) = [inL a]) ∧
      ∃ dsc, (Kd.readP.run x)[descPos (Kd.readP.run x) y.1 y.1]? = some dsc ∧
        ∀ a, (𝔻 x) a → (Kd.labR x dsc a : ℕ) =
          valueCode (Cd.datum fd cj).readerCount d (CoreShape.inLetter (Kmax := KmaxR) (Omax := RI.leafKOR railT))
            (coreInValue (d := d) (inL a)))
    (hcl : ∃ dsc, (Kd.readP.run x)[descPos (Kd.readP.run x) y.1 (y.2.2.1 - 1)]? = some dsc ∧
      ∃ k : Fin ((KmaxR) + 1),
        (∀ a, (𝔻 x) a → ((vR.y ((𝕫𝕔 x) a)).take (nVars cl) ++
          oracleTurns hrd (SelAlg.explicit (TDd.datum fd cj)) ((𝕎 x).O ((𝕔 x) a)) cl vR.off).length = k) ∧
        ∀ a, (𝔻 x) a → (Kd.labR x dsc a : ℕ) = valueCode (Cd.datum fd cj).readerCount d
          (CoreShape.closure (Omax := RI.leafKOR railT) k)
          (coreClosureValue (EvenProg.rowCoreVisit ((𝕎ℤ x).comap (𝕫𝕔 x)) (vR.comap (𝕫𝕔 x))) cl
            (oracleTurns hrd (SelAlg.explicit (TDd.datum fd cj)) ((𝕎 x).O ((𝕔 x) a)) cl vR.off) a)) :
    RouteCoreAt TDd fd cj sV laws Cd A act (Cd.datum fd cj).readerCount hreaders hq code hrd hrL M τ (XF)
      (SelAlg.explicit (TDd.datum fd cj)) Finset.univ [] op hop couponOutL carries island arity 𝕎 harity Kd M hsize Λ
      val x RI.leafL carries kindAt y := by
  have H := routeCoreLeafReads_routeX (RI := RI) (railT := railT) (Tb := Tb) (LB := LB) (Gl := Gl) (d := d)
    (hreaders := hreaders) (un := un) (hun := hun) (act := act) (leafRP := leafRP) (leafOP := leafOP)
    (islandColP := islandColP) (islandTokProgram := islandTokProgram) (carriesC := carries) (eI := eI) (code := code)
    (code₀ := code₀) (loT := LOT) (hlo := HLT)
    (hloF := HLF) (hτ := hτ) (D₀Z := 𝐃₀ℤ) (hcountR := hcount) (vZ := 𝐯ℤ)
    (κ := 𝛋ℤ) (hunlo := hunlo) (hS := hS)
    (mate := mate) (sliceLP := sliceLP) (trProgram := trProgram) (leafP := leafP) (LK := LK) (cupFbP := cupFbP) (capFbP := capFbP)
    (clP := clP) (trFbP := trFbP) (FbW := FbW) (Ks := Ks) (tlP := tlP) (htl := htl) (slot0 := slot0) (loProgram := loProgram)
    (railP := railP) (hrail := hrail) (leafFlagP := leafFlagP) (exprP := exprP) (PcP := PcP) (phiP := phiP)
    (sharedP := sharedP) (origTP := origTP) (origIP := origIP) (marksProgram := marksProgram) (trLabel := trLabel) (c₀ := c₀)
    (Pt := Pt) (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP) (K0 := K0) (K1 := K1) (Cw := Cw) (ew := ew)
    (stripVPL := stripVPL) (hr := hr) (hrL := hrL) (wt := wt) (Cons := Cons) (lift := lift) (ty := ty)
    (lmatL := lmatL) (prowL := prowL) (inLP := inLP) (r := r) (hr0 := pos_of_shapeCap_le hcap)
    (hdir := lt_of_shapeCap_le hcap) (σ₀ := σ₀) (ξIn := ξIn) (dD := dD) (sP := sP) (valsS := valsS)
    (stripLab := stripLab) (x := x) (stripQ := stripQ) (stripRead := stripRead) (c := cf x) (P₀ := Pf x) (b₀ := b₀)
    (henv₀ := henv₀) (D := D) (bZ := bZ) (HoutL := 𝐇ℤ) (isIslandC := island) (hisl := hisl) (frames := frames)
    (v₀ := ℝℤ x) (hv₀ := rfl) (hoff₀ := rfl) (hρ₀ := rfl) (hy₀ := fun _ => rfl) (hσ₀ := fun _ => rfl) (vR := vR)
    (q := tq) (hv := hv) (cl := cl) (U := U) (hn := hn) (hI := hI) (hslice := hslice) (SHZ := SHZ) (β := β)
    (nC := nC) (hcoreK := hcoreK) (hpw := hpw) (hties := hties) (hwalk := islandCoreCK_walk carries hcoreK)
    (hact := hact) (hc := hc) (expK := EXK) (coordsK := COK)
    (hexp := expOfKeyU_shapeKey (XR) (fun ξ => eraseDecorated (Pf ξ)) x)
    (hco := coordsOfKeyU_shapeKey (XR) (fun ξ => eraseDecorated (Pf ξ)) (fun ξ => RI.routeWP railT (Pf ξ))
      (turnCoords_hwpU (XR) (CUP) (fun ξ => eraseDecorated (Pf ξ))) x)
    (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (hsv := hsv) (hKn := hKn)
    (ok := ok) (hcount := fun ξ' => shapeCount_le_of_shapeCap_le hcap ξ') (hlen₀ := hlen₀) (hlenY := hlenY)
    (hsvR := hsvR) (hleafF := hleafF) (hpure := hpure) (hcN := hcN) (htabT := htabT) (hletM := hletM)
    (hsplit := hsplit) (honeM := honeM)
  have hy1 : y.1 = EvenProg.rootAt tq (.comp cl U) :=
    (congrArg Prod.fst hy).trans (congrArg (EvenProg.rootAt tq) hn)
  refine routeCoreAtOfCodes (C := TDd) (f := fd) (conj := cj) (s := sV) (laws := laws) (C₀ := Cd) (A := A)
    (act := act) (readers := (Cd.datum fd cj).readerCount) (hreaders := hreaders) (hq := hq) (code := code)
    (hrd := hrd) (hrL := hrL) (M := M) (X := XF) (op := op) (hop := hop) (couponOutL := couponOutL)
    (carries := carries) (island := island) (tl := routeTypedLetter nms sV) (loT := TDd.lo) (un := un) (hun := hun)
    (hunlo := hunlo) (hS := hS) (hcount := hcount) (hreaders₀ := hreaders₀) (hτ := hτ) (Pf := Pf) (cf := cf)
    (mkf := mkf) (Tmf := Tmf) (Wsf := Wsf) (Wof := Wof) (wpf := wpf) (D₀f := D₀f) (hEf := hEf) (hlo := hlo)
    (hdual := hdual) (hmate := hmate) (Hout := Hout) (Qw := Qw) (B := B) (dflt := dflt) (refOff := refOff)
    (hclosed := hclosed) (hD := hD) (hRD := hRD) (hwb := hwb) (hwn := hwn) (hpos := hpos) (htvY := htvY)
    (hrailY := hrailY) (hfitY := hfitY) (hcover₀ := hcover₀) (hcover := hcover) (hcoup := hcoup) (harity := harity)
    (Kd := Kd) (ME := M) (hsizeE := hsize) (Λ := Λ) (val := val) (x := x) (leafL := RI.leafL) (carriesC := carries)
    (kindAt := kindAt) (y := y) (t := tq) (vR := vR) (hvz := hv) (cl := cl) (U := U) (hn := hn) (hy := hy) (β := β)
    (Ev := EvR) (ok := ok) (localL := fun l => RI.closeL l || RI.localL l) (stripL := RI.stripL) (nC := nC)
    (ξ := fun t => (SHP).run (E0, (t, 1)))
    (posD := fun blk col => dirDescPos ((WS).dirP.run x) (EvenProg.rootAt tq (.comp cl U)) ((TOB) blk) col)
    (tokOfBlock := TOB) (hdir := lt_of_shapeCap_le hcap) (hr := hr) (KT := KTR) (OZ := OZR) (hOr := hOr) (Dz := D)
    (hDz := hDz) (labZ := (WS).labR x) (labDZ := (WS).labD x) (hlab := hlab) (hlabD := hlabD) (HPz := ?_)
    (HSz := H.2.2.1) (hKP := hKP) (hkind := hkind) (hin := hin) (hcl := hcl)
  rw [hKr, hKv, hKdir, hy1]
  exact H.2.1

without_info_trees
/-- **The data of the island cores shared by the contexts of a family at the route** (Lemmas 14.36 and 14.37): the
probe tables, the label programs of the local, strip and leaf labels with their facts, the reading programs and
bounds of the cores, the start of the walk of the cores, the readings of the word subdivisions and the program of
their labels; the labels of the read descriptors (`routeCoreLabelsM`) are taken at these data for every context. -/
structure RouteCoreShared {r : ℕ} : Type 1 where
  ofShared ::
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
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
    (hcap : shapeCap (R0r).readerCount d (KmaxR) (RI.leafKOR railT) (coreDirN Pt) ≤ r)
    (σ₀ : HV)
    (ξIn : CoreShape (KmaxR) (RI.leafKOR railT))
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program Ctx (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))))
    (valsS : List (Fin r))
    (stripQ : Program ((Ctx × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l))
    (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (hleafL : ∀ l, leafLP.run l = RI.leafL l)
    (ok : HV → Fin M.blocks → Prop)

without_info_trees
/-- **The facts of a context of a family at the route for its visited cores** (Lemmas 14.36 and 14.37): the
arguments of `routeCoreAtX` at a context `x` that do not depend on the visited core, over the shared data of the
cores (`RouteCoreShared`): the labels of the strips at the context, the environment of the context and its walk
facts at the tuples of the domain. -/
structure RouteCoreAtXCtx (x : Ctx) {r : ℕ}
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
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
    (hcap : shapeCap (R0r).readerCount d (KmaxR) (RI.leafKOR railT) (coreDirN Pt) ≤ r)
    (σ₀ : HV)
    (ξIn : CoreShape (KmaxR) (RI.leafKOR railT))
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program Ctx (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))))
    (valsS : List (Fin r))
    (stripQ : Program ((Ctx × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l))
    (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (hleafL : ∀ l, leafLP.run l = RI.leafL l)
    (ok : HV → Fin M.blocks → Prop)
    (Kd : DescLabels eI q r arity (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))
      (dirDescBits M.blocks)) : Type 1 where
  ofData ::
    (stripLab : (x' : Ctx) → ℕ → (Fin (psf x).length → Fin d) → Fin r)
    (stripRead : ∀ x' p (a : Fin (psf x).length → Fin d), stripQ.run ((x', p), List.ofFn a) = stripLab x' p a)
    (b₀ : EvenProg.TDBase Tb Gl)
    (henv₀ : (ENVR).run (x, []) = ((((cf x), (Pf x)), []), b₀))
    (D : (Fin (psf x).length → Fin d) → Prop)
    (bZ : (Fin (psf x).length → Fin d) → EvenProg.TDBase Tb Gl)
    (hisl : ∀ s : CExpr (R0r).signature, islandTokProgram.run s.tokens = island s)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act leafRP leafOP
      islandColP islandTokProgram
      carries eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀
        (moveRtProgram (TL) (R0r).readerCount hreaders un hun act) PT DZ (ARZ)
        (fun _ σ => σ.1) Cw ew x (List.ofFn z) (cf x) (Pf x) (bZ z) z 𝐇ℤ
      island)
    (SHZ : (z : Fin (psf x).length → Fin d) → CExpr (R0r).signature → CExpr (R0r).signature → CExpr (R0r).signature →
      CExpr (R0r).signature → List (Fin d) → ℕ → HV → (RTr).Perms → HV → (ARZ z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    (hties : ∀ (s' : CExpr (R0r).signature) (q' v' : ℕ), EvenProg.SubAt (cf x) 0 0 s' q' v' → isLeafC RI.leafL s' =
        true →
      LeafTie (eraseDecorated (Pf x)) s')
    (hact : ∀ g, act 1 g = g)
    (hc : ∃ (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated (Pf x)) (cf x) = some (E, ps))
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ tq v,
      EvenProg.SubAt (cf x) 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) tq v →
      isLocalC RI.closeL RI.localL f = false →
      isStripC RI.stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt HV (RTr).Perms) (σ : (ARZ z).Sel), True → ∀ (ent : Fin M.blocks → Pt.Entry) (col : Fin
          M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt tq f, v, off, st, encTyped (TL) un (EZ z).2.1.2 σ.1)))
            col) ent =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col ent)
    (hKn : ∀ z, D z → 6 * (PT).length + 3 ≤ 20 * ((wenvLBits Tb LB Gl (R0r) HV d).size (EZ z) + K1) + 6)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated (Pf x)) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : HV)) 0)
    (hleafF : ∀ l, leafFlagP.run l = RI.leafL l)
    (hpure : ∀ z, D z → ∀ o ∈ moveOrigins (phiP.run (x, List.ofFn z)) (origTP.run (x, List.ofFn z)), ∀ tq ∈ o.2,
      PiecePure (Pf x) railP.run tq)
    (hcN : (cf x).AddrsIn (NamedW nms (eraseDecorated (Pf x))))
    (htabT : ∀ l u v e, table l u v = some e →
      (RI.leafL l = false → ReadsInRunAt (TL) e) ∧ (RI.leafL l = true → ∃ Z, LeafReads (TL) (XF).letterOf e Z))
    (hletM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => NodeLetterFit (XF)
        (eraseDecorated
      (Pf x))
      (turnCoords (XF) (CUP) (eraseDecorated (Pf x))) ((MZR) z).1 (Pf x) J off) 1 (cf x) 0)
    (hsplit : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off =>
      ((wordKinds RI.stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((((MZR) z).1.lookup off).getD (.lit []))) ∧
      ((wordKinds RI.stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds RI.stripL trLabel J).getD 0 0 = 2 →
        MidAligned (Pf x) ((((MZR) z).1.lookup off).getD (.lit [])))) 1 (cf x) 0)
    (honeM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => leafFlagOf RI.leafL J = true →
      RefsOneLetter (Pf x) ((((MZR) z).1.lookup off).getD (.lit []))) 1 (cf x) 0)
    (hKr : Kd.readP.run x = (WS).readP.run x)
    (hKv : Kd.valsProgram.run = (WS).valsProgram.run)
    (hKdir : Kd.dirP.run x = (WS).dirP.run x)
    (hlab : ∀ dsc a, (𝔻 x) a → Kd.labR x dsc a = (WS).labR x dsc ((𝕫𝕔 x) a))
    (hlabD : ∀ t' a, (𝔻 x) a → Kd.labD x t' a = (WS).labD x t' ((𝕫𝕔 x) a))
    (hOr : ∀ z k, k < nWord (cf x) → (OZR) z k = (𝕆𝕣 x) (List.ofFn z) k)
    (hDz : ∀ a, (𝔻 x) a → D ((𝕫𝕔 x) a))

without_info_trees
/-- **The facts of a context besides its domain, bases, frames and labels** (Lemmas 14.36 and 14.37):
the fields of `RouteCoreAtXCtx` other than the labels of the strips, the environment of the context, the domain
`D`, the bases `bZ` at the tuples of codes, the frames and the agreement of the labels. -/
structure RouteCoreCtxRest (x : Ctx) {r : ℕ}
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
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
    (hcap : shapeCap (R0r).readerCount d (KmaxR) (RI.leafKOR railT) (coreDirN Pt) ≤ r)
    (σ₀ : HV)
    (ξIn : CoreShape (KmaxR) (RI.leafKOR railT))
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program Ctx (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))))
    (valsS : List (Fin r))
    (stripQ : Program ((Ctx × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l))
    (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (hleafL : ∀ l, leafLP.run l = RI.leafL l)
    (ok : HV → Fin M.blocks → Prop)
    (b₀ : EvenProg.TDBase Tb Gl)
    (D : (Fin (psf x).length → Fin d) → Prop)
    (bZ : (Fin (psf x).length → Fin d) → EvenProg.TDBase Tb Gl) : Type 1 where
  ofRest ::
    (hisl : ∀ s : CExpr (R0r).signature, islandTokProgram.run s.tokens = island s)
    (SHZ : (z : Fin (psf x).length → Fin d) → CExpr (R0r).signature → CExpr (R0r).signature → CExpr (R0r).signature →
      CExpr (R0r).signature → List (Fin d) → ℕ → HV → (RTr).Perms → HV → (ARZ z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    (hties : ∀ (s' : CExpr (R0r).signature) (q' v' : ℕ), EvenProg.SubAt (cf x) 0 0 s' q' v' → isLeafC RI.leafL s' =
        true →
      LeafTie (eraseDecorated (Pf x)) s')
    (hact : ∀ g, act 1 g = g)
    (hc : ∃ (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated (Pf x)) (cf x) = some (E, ps))
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ tq v,
      EvenProg.SubAt (cf x) 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) tq v →
      isLocalC RI.closeL RI.localL f = false →
      isStripC RI.stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt HV (RTr).Perms) (σ : (ARZ z).Sel), True → ∀ (ent : Fin M.blocks → Pt.Entry) (col : Fin
          M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt tq f, v, off, st, encTyped (TL) un (EZ z).2.1.2 σ.1)))
            col) ent =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col ent)
    (hKn : ∀ z, D z → 6 * (PT).length + 3 ≤ 20 * ((wenvLBits Tb LB Gl (R0r) HV d).size (EZ z) + K1) + 6)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated (Pf x)) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : HV)) 0)
    (hleafF : ∀ l, leafFlagP.run l = RI.leafL l)
    (hpure : ∀ z, D z → ∀ o ∈ moveOrigins (phiP.run (x, List.ofFn z)) (origTP.run (x, List.ofFn z)), ∀ tq ∈ o.2,
      PiecePure (Pf x) railP.run tq)
    (hcN : (cf x).AddrsIn (NamedW nms (eraseDecorated (Pf x))))
    (htabT : ∀ l u v e, table l u v = some e →
      (RI.leafL l = false → ReadsInRunAt (TL) e) ∧ (RI.leafL l = true → ∃ Z, LeafReads (TL) (XF).letterOf e Z))
    (hletM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => NodeLetterFit (XF)
        (eraseDecorated
      (Pf x))
      (turnCoords (XF) (CUP) (eraseDecorated (Pf x))) ((MZR) z).1 (Pf x) J off) 1 (cf x) 0)
    (hsplit : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off =>
      ((wordKinds RI.stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((((MZR) z).1.lookup off).getD (.lit []))) ∧
      ((wordKinds RI.stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds RI.stripL trLabel J).getD 0 0 = 2 →
        MidAligned (Pf x) ((((MZR) z).1.lookup off).getD (.lit [])))) 1 (cf x) 0)
    (honeM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => leafFlagOf RI.leafL J = true →
      RefsOneLetter (Pf x) ((((MZR) z).1.lookup off).getD (.lit []))) 1 (cf x) 0)
    (hOr : ∀ z k, k < nWord (cf x) → (OZR) z k = (𝕆𝕣 x) (List.ofFn z) k)
    (hDz : ∀ a, (𝔻 x) a → D ((𝕫𝕔 x) a))

without_info_trees
/-- **The open facts of a context**: the fields of `RouteCoreCtxRest` other than the island test of the tokens,
the ties of the leaves, the action of the unit, the expansion of the text, the lengths of the port words, the leaf
flags, the names of the addresses, the pieces of the moves and the facts of the word nodes. -/
structure RouteCoreCtxOpen (x : Ctx) {r : ℕ}
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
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
    (hcap : shapeCap (R0r).readerCount d (KmaxR) (RI.leafKOR railT) (coreDirN Pt) ≤ r)
    (σ₀ : HV)
    (ξIn : CoreShape (KmaxR) (RI.leafKOR railT))
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program Ctx (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))))
    (valsS : List (Fin r))
    (stripQ : Program ((Ctx × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l))
    (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (hleafL : ∀ l, leafLP.run l = RI.leafL l)
    (ok : HV → Fin M.blocks → Prop)
    (b₀ : EvenProg.TDBase Tb Gl)
    (D : (Fin (psf x).length → Fin d) → Prop)
    (bZ : (Fin (psf x).length → Fin d) → EvenProg.TDBase Tb Gl) : Type 1 where
  ofOpen ::
    (SHZ : (z : Fin (psf x).length → Fin d) → CExpr (R0r).signature → CExpr (R0r).signature → CExpr (R0r).signature →
      CExpr (R0r).signature → List (Fin d) → ℕ → HV → (RTr).Perms → HV → (ARZ z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ tq v,
      EvenProg.SubAt (cf x) 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) tq v →
      isLocalC RI.closeL RI.localL f = false →
      isStripC RI.stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt HV (RTr).Perms) (σ : (ARZ z).Sel), True → ∀ (ent : Fin M.blocks → Pt.Entry) (col : Fin
          M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt tq f, v, off, st, encTyped (TL) un (EZ z).2.1.2 σ.1)))
            col) ent =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col ent)
    (hKn : ∀ z, D z → 6 * (PT).length + 3 ≤ 20 * ((wenvLBits Tb LB Gl (R0r) HV d).size (EZ z) + K1) + 6)
    (htabT : ∀ l u v e, table l u v = some e →
      (RI.leafL l = false → ReadsInRunAt (TL) e) ∧ (RI.leafL l = true → ∃ Z, LeafReads (TL) (XF).letterOf e Z))
    (hOr : ∀ z k, k < nWord (cf x) → (OZR) z k = (𝕆𝕣 x) (List.ofFn z) k)
    (hDz : ∀ a, (𝔻 x) a → D ((𝕫𝕔 x) a))

without_info_trees
/-- **The other facts of a context from its open facts** and the island test of the tokens, the ties of the leaves,
the action of the unit, the lengths of the port words, the leaf flags and the names of the addresses. -/
def RouteCoreCtxRest.ofOpen (x : Ctx) {r : ℕ}
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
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
    (hcap : shapeCap (R0r).readerCount d (KmaxR) (RI.leafKOR railT) (coreDirN Pt) ≤ r)
    (σ₀ : HV)
    (ξIn : CoreShape (KmaxR) (RI.leafKOR railT))
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program Ctx (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))))
    (valsS : List (Fin r))
    (stripQ : Program ((Ctx × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l))
    (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (hleafL : ∀ l, leafLP.run l = RI.leafL l)
    (ok : HV → Fin M.blocks → Prop)
    (b₀ : EvenProg.TDBase Tb Gl)
    (D : (Fin (psf x).length → Fin d) → Prop)
    (bZ : (Fin (psf x).length → Fin d) → EvenProg.TDBase Tb Gl)
    (Op : RouteCoreCtxOpen (TDd := TDd) (fd := fd) (cj := cj) (sV := sV) (laws := laws) (Cd := Cd) (railT := railT) (A
      := A) (act := act) (hreaders := hreaders) (hq := hq) (code := code) (hrd := hrd) (hrL := hrL) (M := M) (op :=
      op) (hop := hop) (couponOutL := couponOutL) (carries := carries) (island := island) (un := un) (hun := hun)
      (hunlo := hunlo) (hS := hS) (hcount := hcount) (hreaders₀ := hreaders₀) (hτ := hτ) (Pf := Pf) (cf := cf) (mkf :=
      mkf) (Tmf := Tmf) (Wsf := Wsf) (Wof := Wof) (wpf := wpf) (D₀f := D₀f) (hEf := hEf) (hlo := hlo) (hdual := hdual)
      (hmate := hmate) (Hout := Hout) (Qw := Qw) (B := B) (dflt := dflt) (refOff := refOff) (hclosed := hclosed) (hD
      := hD) (hRD := hRD) (hwb := hwb) (hwn := hwn) (hpos := hpos) (htvY := htvY) (hrailY := hrailY) (hfitY := hfitY)
      (hcover₀ := hcover₀) (hcover := hcover) (hcoup := hcoup) (harity := harity) (RI := RI) (Tb := Tb) (LB := LB) (Gl
      := Gl) (eI := eI) (code₀ := code₀) (mate := mate) (railP := railP) (exprP := exprP) (PcP := PcP) (phiP := phiP)
      (sharedP := sharedP) (origTP := origTP) (trLabel := trLabel) (x := x) (Pt := Pt) (locLP := locLP) (stripLP :=
      stripLP) (leafLP := leafLP) (K0 := K0) (K1 := K1) (Cw := Cw) (ew := ew) (stripVPL := stripVPL) (hr := hr) (wt :=
      wt) (Cons := Cons) (lift := lift) (ty := ty) (lmatL := lmatL) (prowL := prowL) (inLP := inLP) (hcap := hcap) (σ₀
      := σ₀) (ξIn := ξIn) (dD := dD) (sP := sP) (valsS := valsS) (stripQ := stripQ) (hlocL := hlocL) (hstripL :=
      hstripL) (hleafL := hleafL) (ok := ok) (b₀ := b₀) (D := D) (bZ := bZ))
    (hisl : ∀ s : CExpr (R0r).signature, islandTokProgram.run s.tokens = island s)
    (hties : ∀ (s' : CExpr (R0r).signature) (q' v' : ℕ), EvenProg.SubAt (cf x) 0 0 s' q' v' → isLeafC RI.leafL s' =
        true →
      LeafTie (eraseDecorated (Pf x)) s')
    (hact : ∀ g, act 1 g = g)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated (Pf x)) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : HV)) 0)
    (hleafF : ∀ l, leafFlagP.run l = RI.leafL l)
    (hcN : (cf x).AddrsIn (NamedW nms (eraseDecorated (Pf x))))
    (hc : ∃ (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated (Pf x)) (cf x) = some (E, ps))
    (hpure : ∀ z, D z → ∀ o ∈ moveOrigins (phiP.run (x, List.ofFn z)) (origTP.run (x, List.ofFn z)), ∀ tq ∈ o.2,
      PiecePure (Pf x) railP.run tq)
    (hletM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => NodeLetterFit (XF)
        (eraseDecorated
      (Pf x))
      (turnCoords (XF) (CUP) (eraseDecorated (Pf x))) ((MZR) z).1 (Pf x) J off) 1 (cf x) 0)
    (hsplit : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off =>
      ((wordKinds RI.stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((((MZR) z).1.lookup off).getD (.lit []))) ∧
      ((wordKinds RI.stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds RI.stripL trLabel J).getD 0 0 = 2 →
        MidAligned (Pf x) ((((MZR) z).1.lookup off).getD (.lit [])))) 1 (cf x) 0)
    (honeM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => leafFlagOf RI.leafL J = true →
      RefsOneLetter (Pf x) ((((MZR) z).1.lookup off).getD (.lit []))) 1 (cf x) 0) :
    RouteCoreCtxRest (TDd := TDd) (fd := fd) (cj := cj) (sV := sV) (laws := laws) (Cd := Cd) (railT := railT) (A := A)
      (act := act) (hreaders := hreaders) (hq := hq) (code := code) (hrd := hrd) (hrL := hrL) (M := M) (op := op) (hop
      := hop) (couponOutL := couponOutL) (carries := carries) (island := island) (un := un) (hun := hun) (hunlo :=
      hunlo) (hS := hS) (hcount := hcount) (hreaders₀ := hreaders₀) (hτ := hτ) (Pf := Pf) (cf := cf) (mkf := mkf) (Tmf
      := Tmf) (Wsf := Wsf) (Wof := Wof) (wpf := wpf) (D₀f := D₀f) (hEf := hEf) (hlo := hlo) (hdual := hdual) (hmate :=
      hmate) (Hout := Hout) (Qw := Qw) (B := B) (dflt := dflt) (refOff := refOff) (hclosed := hclosed) (hD := hD) (hRD
      := hRD) (hwb := hwb) (hwn := hwn) (hpos := hpos) (htvY := htvY) (hrailY := hrailY) (hfitY := hfitY) (hcover₀ :=
      hcover₀) (hcover := hcover) (hcoup := hcoup) (harity := harity) (RI := RI) (Tb := Tb) (LB := LB) (Gl := Gl)
      (islandTokProgram := islandTokProgram) (eI := eI) (code₀ := code₀) (mate := mate) (railP := railP) (leafFlagP := leafFlagP)
      (exprP := exprP) (PcP := PcP) (phiP := phiP) (sharedP := sharedP) (origTP := origTP) (trLabel := trLabel) (x :=
      x) (Pt := Pt) (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP) (K0 := K0) (K1 := K1) (Cw := Cw) (ew :=
      ew) (stripVPL := stripVPL) (hr := hr) (wt := wt) (Cons := Cons) (lift := lift) (ty := ty) (lmatL := lmatL)
      (prowL := prowL) (inLP := inLP) (hcap := hcap) (σ₀ := σ₀) (ξIn := ξIn) (dD := dD) (sP := sP) (valsS := valsS)
      (stripQ := stripQ) (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (ok := ok) (b₀ := b₀) (D := D) (bZ
      := bZ) :=
  ⟨hisl, Op.SHZ, hties, hact, hc, Op.hsv, Op.hKn, hlen₀, hleafF, hpure, hcN, Op.htabT, hletM, hsplit,
    honeM, Op.hOr, Op.hDz⟩

without_info_trees
set_option maxHeartbeats 800000 in
/-- **The facts of a visited core of a context at the route** (Lemmas 14.36 and 14.37): the arguments of
`routeCoreAtX` at the visited core, over the facts of the context. -/
structure RouteCoreAtXCore (x : Ctx)
    (Pt : ProbeTables M hsize Λ val)
    (locLP stripLP leafLP : Program ℕ Bool NB BB)
    (K0 K1 Cw ew : ℕ)
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hr : ∀ a, (RTr).readerCount a ≤ d)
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
    (hcap : shapeCap (R0r).readerCount d (KmaxR) (RI.leafKOR railT) (coreDirN Pt) ≤ r)
    (σ₀ : HV)
    (ξIn : CoreShape (KmaxR) (RI.leafKOR railT))
    (dD : ℕ × ℕ × Fin M.blocks)
    (sP : Program Ctx (List (ℕ × ℕ × (CoreShape (KmaxR) (RI.leafKOR railT) × Option ℕ))) eI
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))))
    (valsS : List (Fin r))
    (stripLab : (x' : Ctx) → ℕ → (Fin (psf x).length → Fin d) → Fin r)
    (stripQ : Program ((Ctx × ℕ) × List (Fin d)) (Fin r) (labelQueryBits eI d) (finBitEncoding r))
    (stripRead : ∀ x' p (a : Fin (psf x).length → Fin d), stripQ.run ((x', p), List.ofFn a) = stripLab x' p a)
    (b₀ : EvenProg.TDBase Tb Gl)
    (henv₀ : (ENVR).run (x, []) = ((((cf x), (Pf x)), []), b₀))
    (D : (Fin (psf x).length → Fin d) → Prop)
    (bZ : (Fin (psf x).length → Fin d) → EvenProg.TDBase Tb Gl)
    (hisl : ∀ s : CExpr (R0r).signature, islandTokProgram.run s.tokens = island s)
    (frames : ∀ z, D z → TDLegFrames Tb LB Gl (R0r) HV d (TL) (R0r).readerCount hreaders un hun act leafRP leafOP
      islandColP islandTokProgram
      carries eI (ENVR) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code code₀
        (moveRtProgram (TL) (R0r).readerCount hreaders un hun act) PT DZ (ARZ)
        (fun _ σ => σ.1) Cw ew x (List.ofFn z) (cf x) (Pf x) (bZ z) z 𝐇ℤ
      island)
    (SHZ : (z : Fin (psf x).length → Fin d) → CExpr (R0r).signature → CExpr (R0r).signature → CExpr (R0r).signature →
      CExpr (R0r).signature → List (Fin d) → ℕ → HV → (RTr).Perms → HV → (ARZ z).Sel → Fin M.blocks →
        (Fin M.blocks → Pt.Entry) → Pt.Entry)
    (hties : ∀ (s' : CExpr (R0r).signature) (q' v' : ℕ), EvenProg.SubAt (cf x) 0 0 s' q' v' → isLeafC RI.leafL s' =
        true →
      LeafTie (eraseDecorated (Pf x)) s')
    (hact : ∀ g, act 1 g = g)
    (hc : ∃ (E : Σ u v, OExpr (R0r).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated (Pf x)) (cf x) = some (E, ps))
    (hlocL : ∀ l, locLP.run l = (RI.closeL l || RI.localL l))
    (hstripL : ∀ l, stripLP.run l = RI.stripL l)
    (hleafL : ∀ l, leafLP.run l = RI.leafL l)
    (hsv : ∀ z, D z → ∀ f w₁ C w₂ tq v,
      EvenProg.SubAt (cf x) 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) tq v →
      isLocalC RI.closeL RI.localL f = false →
      isStripC RI.stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt HV (RTr).Perms) (σ : (ARZ z).Sel), True → ∀ (ent : Fin M.blocks → Pt.Entry) (col : Fin
          M.blocks),
        applyVal Pt ((stripVPL.run (EZ z, (0, EvenProg.rootAt tq f, v, off, st, encTyped (TL) un (EZ z).2.1.2 σ.1)))
            col) ent =
          SHZ z f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg (List.ofFn z) v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1
            st.2.1 st.2.2 σ col ent)
    (hKn : ∀ z, D z → 6 * (PT).length + 3 ≤ 20 * ((wenvLBits Tb LB Gl (R0r) HV d).size (EZ z) + K1) + 6)
    (ok : HV → Fin M.blocks → Prop)
    (hlen₀ : ∀ w, (portWordAt (eraseDecorated (Pf x)) w).length = b₀.1.1.1.2.1.getD (typedAddr w.1 (1 : HV)) 0)
    (hleafF : ∀ l, leafFlagP.run l = RI.leafL l)
    (hpure : ∀ z, D z → ∀ o ∈ moveOrigins (phiP.run (x, List.ofFn z)) (origTP.run (x, List.ofFn z)), ∀ tq ∈ o.2,
      PiecePure (Pf x) railP.run tq)
    (hcN : (cf x).AddrsIn (NamedW nms (eraseDecorated (Pf x))))
    (htabT : ∀ l u v e, table l u v = some e →
      (RI.leafL l = false → ReadsInRunAt (TL) e) ∧ (RI.leafL l = true → ∃ Z, LeafReads (TL) (XF).letterOf e Z))
    (hletM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => NodeLetterFit (XF)
        (eraseDecorated
      (Pf x))
      (turnCoords (XF) (CUP) (eraseDecorated (Pf x))) ((MZR) z).1 (Pf x) J off) 1 (cf x) 0)
    (hsplit : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off =>
      ((wordKinds RI.stripL trLabel J).getD 0 0 ≠ 0 → PathTerm ((((MZR) z).1.lookup off).getD (.lit []))) ∧
      ((wordKinds RI.stripL trLabel J).getD 0 0 = 1 ∨ (wordKinds RI.stripL trLabel J).getD 0 0 = 2 →
        MidAligned (Pf x) ((((MZR) z).1.lookup off).getD (.lit [])))) 1 (cf x) 0)
    (honeM : ∀ z, D z → WordNodesFit (TL) (XF) (eraseDecorated (Pf x)) (fun _ J off => leafFlagOf RI.leafL J = true →
      RefsOneLetter (Pf x) ((((MZR) z).1.lookup off).getD (.lit []))) 1 (cf x) 0)
    {kindAt : ℕ → ℕ}
    (Kd : DescLabels eI q r arity (stripDescBits (finTypeBits (CoreShape (KmaxR) (RI.leafKOR railT))))
      (dirDescBits M.blocks))
    (hKr : Kd.readP.run x = (WS).readP.run x)
    (hKv : Kd.valsProgram.run = (WS).valsProgram.run)
    (hKdir : Kd.dirP.run x = (WS).dirP.run x)
    (hlab : ∀ dsc a, (𝔻 x) a → Kd.labR x dsc a = (WS).labR x dsc ((𝕫𝕔 x) a))
    (hlabD : ∀ t' a, (𝔻 x) a → Kd.labD x t' a = (WS).labD x t' ((𝕫𝕔 x) a))
    (hOr : ∀ z k, k < nWord (cf x) → (OZR) z k = (𝕆𝕣 x) (List.ofFn z) k)
    (hDz : ∀ a, (𝔻 x) a → D ((𝕫𝕔 x) a)) : Type 1 where
  ofData ::
    {vR : RowVisit (R0r).signature HV (Fin (psf x).length → Fin d) (fun z => (ARZ z).Sel) d}
    {tq : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC (TL) (XF) (eraseDecorated (Pf x))) (EvenProg.outPC (TL) (XF)
        (eraseDecorated
      (Pf x)))
      (eraseDecorated (Pf x)) (ARZ) 𝐇ℤ carries island (ℝℤ x) vR tq)
    {cl U : CExpr (R0r).signature}
    (hn : vR.node = .comp cl U)
    (hI : island (.comp cl U) = true)
    (hslice : ∀ z, D z → sliceLP.run (EZ z, EvenProg.rootAt tq vR.node) = vR.node.tokens)
    {β nC : ℕ}
    (hcoreK : SymPlGH.Record.Direct.IslandCoreCK RI.closeL RI.localL RI.stripL RI.leafL (.comp cl U))
    (hpw : ProbeWords (eraseDecorated (Pf x)) (isLocalC RI.closeL RI.localL) (isStripC RI.stripL) (.comp cl U))
    (hlenY : ∀ z, D z → (vR.y z).length = nVars (.comp cl U))
    (hsvR : ∀ z, D z → ((ARZ z).den (OUT z)).length = outLenC (eraseDecorated (Pf x)) (.comp cl U))
    {y : ℕ × CExpr (Cd.datum fd cj).signature × ℕ × Equiv.Perm Vt}
    (hy : y = (EvenProg.rootAt tq vR.node, U, tq + cl.tokens.length, vR.ρ))
    (hKP : ∀ w tv st, CoreReachedAt (𝕎ℤ x) (EvR) RI.leafL nC carries
        (CoreVisit.armCR (𝕎ℤ x) (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U, tq + cl.tokens.length, β) (w, tv, st) →
      coreKind (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL w.row.node = .leaf → ∀ z, D z →
        oracleTurnsK hr (decoAlg PT (DZ z)) ((OZR) z) (KTR) w.row.node w.row.off =
          oracleTurns hr (decoAlg PT (DZ z)) ((OZR) z) w.row.node w.row.off)
    (hkind : ∀ p, CoreReachedAt (𝕎ℤ x) (EvR) RI.leafL nC carries
        (CoreVisit.armCR (𝕎ℤ x) (EvenProg.rowCoreVisit (𝕎ℤ x) vR) cl U, tq + cl.tokens.length, β) p →
      (kindAt (EvenProg.rootAt p.2.1 p.1.row.node) = 0 →
        coreKind (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL p.1.row.node = .leaf) ∧
      (kindAt (EvenProg.rootAt p.2.1 p.1.row.node) = 1 → ∃ f₁ g₁, p.1.row.node = .comp f₁ g₁ ∧
        coreKind (fun l => RI.closeL l || RI.localL l) RI.stripL RI.leafL (.comp f₁ g₁) = .local ∧
        (TOB) (coreArmBlock (𝕎ℤ x) (EvR) RI.leafL nC carries p.2.2 f₁) = EvenProg.rootAt p.2.1 p.1.row.node))
    (hin : ∃ inL : (Fin (arity x) → Fin q) → Σ a : Fin (Cd.datum fd cj).letters, Fin ((Cd.datum fd cj).readerCount a),
      (∀ a, (𝔻 x) a → ((𝕎ℤ x).AL ((𝕫𝕔 x) a)).den (vR.σ ((𝕫𝕔 x) a)) = [inL a]) ∧
      ∃ dsc, (Kd.readP.run x)[descPos (Kd.readP.run x) y.1 y.1]? = some dsc ∧
        ∀ a, (𝔻 x) a → (Kd.labR x dsc a : ℕ) =
          valueCode (Cd.datum fd cj).readerCount d (CoreShape.inLetter (Kmax := KmaxR) (Omax := RI.leafKOR railT))
            (coreInValue (d := d) (inL a)))
    (hcl : ∃ dsc, (Kd.readP.run x)[descPos (Kd.readP.run x) y.1 (y.2.2.1 - 1)]? = some dsc ∧
      ∃ k : Fin ((KmaxR) + 1),
        (∀ a, (𝔻 x) a → ((vR.y ((𝕫𝕔 x) a)).take (nVars cl) ++
          oracleTurns hrd (SelAlg.explicit (TDd.datum fd cj)) ((𝕎 x).O ((𝕔 x) a)) cl vR.off).length = k) ∧
        ∀ a, (𝔻 x) a → (Kd.labR x dsc a : ℕ) = valueCode (Cd.datum fd cj).readerCount d
          (CoreShape.closure (Omax := RI.leafKOR railT) k)
          (coreClosureValue (EvenProg.rowCoreVisit ((𝕎ℤ x).comap (𝕫𝕔 x)) (vR.comap (𝕫𝕔 x))) cl
            (oracleTurns hrd (SelAlg.explicit (TDd.datum fd cj)) ((𝕎 x).O ((𝕔 x) a)) cl vR.off) a))

end RouteCoreAtX

end SymPlGH.Record.Direct
