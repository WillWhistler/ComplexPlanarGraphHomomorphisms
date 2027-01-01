module

public import Mathlib
public import Mathlib.GroupTheory.SemidirectProduct
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Shared notations of `SymPlGH/Even/Direct/RouteCore`

Notations that several files of `SymPlGH/Even/Direct/RouteCore` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Record.Direct.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where it
declared them.
-/

@[expose] public section

namespace SymPlGH.Record.Direct.Notation.𝔗

set_option hygiene false in
/-- `𝔗` abbreviates a term built from `routeLiftedU`. -/
scoped notation "𝔗" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

end SymPlGH.Record.Direct.Notation.𝔗

namespace SymPlGH.Record.Direct.Notation.𝔏

set_option hygiene false in
/-- `𝔏` abbreviates a term built from `routeLifted`. -/
scoped notation "𝔏" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)

end SymPlGH.Record.Direct.Notation.𝔏

namespace SymPlGH.Record.Direct.Notation.𝔘

set_option hygiene false in
/-- `𝔘` abbreviates a term built from `routeDatumAt`. -/
scoped notation "𝔘" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

end SymPlGH.Record.Direct.Notation.𝔘

namespace SymPlGH.Record.Direct.Notation.𝔛

set_option hygiene false in
/-- `𝔛` abbreviates a term built from `routeDatumAt`. -/
scoped notation "𝔛" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

end SymPlGH.Record.Direct.Notation.𝔛

namespace SymPlGH.Record.Direct.Notation.𝔞

set_option hygiene false in
/-- `𝔞` abbreviates a term built from `copySlotConj`. -/
scoped notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

end SymPlGH.Record.Direct.Notation.𝔞

namespace SymPlGH.Record.Direct.Notation.𝔊

set_option hygiene false in
/-- `𝔊` abbreviates a term built from `routeTDatum`. -/
scoped notation "𝔊" => (routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)

end SymPlGH.Record.Direct.Notation.𝔊

namespace SymPlGH.Record.Direct.Notation.𝔎

set_option hygiene false in
/-- `𝔎` abbreviates a term built from `routeLoopCaps`. -/
scoped notation "𝔎" => routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
  (routeTwist X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))

end SymPlGH.Record.Direct.Notation.𝔎

namespace SymPlGH.Record.Direct.Notation.𝔱

set_option hygiene false in
/-- `𝔱` abbreviates a term built from `routeTD_twistsLetters`. -/
scoped notation "𝔱" => routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))

end SymPlGH.Record.Direct.Notation.𝔱

namespace SymPlGH.Record.Direct.Notation.𝔙

set_option hygiene false in
/-- `𝔙` abbreviates a term built from `routeLoopCaps`. -/
scoped notation "𝔙" => (routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
  (routeTwist X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))).visibleClasses
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    (routeTwist_laws X (routeTyping X))
  (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
    (routeTD_laws X (routeTyping X))) (routeWordTotalLines X M hML hcol hrow)

end SymPlGH.Record.Direct.Notation.𝔙

namespace SymPlGH.Record.Direct.Notation.𝔴

set_option hygiene false in
/-- `𝔴` abbreviates `fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x)`. -/
scoped notation "𝔴" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x)

end SymPlGH.Record.Direct.Notation.𝔴

namespace SymPlGH.Record.Direct.Notation.𝔠

set_option hygiene false in
/-- `𝔠` abbreviates a term built from `x`. -/
scoped notation "𝔠" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (st x)

end SymPlGH.Record.Direct.Notation.𝔠

namespace SymPlGH.Record.Direct.Notation.𝔚

set_option hygiene false in
/-- `𝔚` abbreviates a term built from `routeWordTabSegment`. -/
scoped notation "𝔚" => routeWordTabSegment X arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
  hrG dflt

end SymPlGH.Record.Direct.Notation.𝔚

namespace SymPlGH.Record.Direct.Notation.𝔭_routeCore

set_option hygiene false in
/-- `𝔭` abbreviates `routeWordPV X arity stP cutsP NTP KDP S`. -/
scoped notation "𝔭" => routeWordPV X arity stP cutsP NTP KDP S

end SymPlGH.Record.Direct.Notation.𝔭_routeCore

namespace SymPlGH.Record.Direct.Notation.𝔡

set_option hygiene false in
/-- `𝔡` abbreviates a term built from `routeWordStarts`. -/
scoped notation "𝔡" => routeWordStarts X arity stP cutsP NTP KDP S st mk letterCup hpos₀

end SymPlGH.Record.Direct.Notation.𝔡

namespace SymPlGH.Record.Direct.Notation.𝔇_routeCore

set_option hygiene false in
/-- `𝔇` abbreviates a term built from `routeWordTabsDefs`. -/
scoped notation "𝔇" => routeWordTabsDefs X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀
  hMK hWP hrS hrG dflt e₀ ps hE K F

end SymPlGH.Record.Direct.Notation.𝔇_routeCore

namespace SymPlGH.Record.Direct.Notation.CdX

set_option hygiene false in
/-- `CdX` abbreviates `routeDatumAt X (routeTyping X)`. -/
scoped notation "CdX" => routeDatumAt X (routeTyping X)

end SymPlGH.Record.Direct.Notation.CdX

namespace SymPlGH.Record.Direct.Notation.TDX

set_option hygiene false in
/-- `TDX` abbreviates `routeTD X (routeTyping X)`. -/
scoped notation "TDX" => routeTD X (routeTyping X)

end SymPlGH.Record.Direct.Notation.TDX

namespace SymPlGH.Record.Direct.Notation.fdX

set_option hygiene false in
/-- `fdX` abbreviates `rangeSection (routeLetters X).K`. -/
scoped notation "fdX" => rangeSection (routeLetters X).K

end SymPlGH.Record.Direct.Notation.fdX

namespace SymPlGH.Record.Direct.Notation.cjX

set_option hygiene false in
/-- `cjX` abbreviates `starRingEnd (routeLetters X).K.K`. -/
scoped notation "cjX" => starRingEnd (routeLetters X).K.K

end SymPlGH.Record.Direct.Notation.cjX

namespace SymPlGH.Record.Direct.Notation.sVX

set_option hygiene false in
/-- `sVX` abbreviates `routePerm X`. -/
scoped notation "sVX" => routePerm X

end SymPlGH.Record.Direct.Notation.sVX

namespace SymPlGH.Record.Direct.Notation.nmsX

set_option hygiene false in
/-- `nmsX` abbreviates `(routeKeyData X (routeTyping X)).names`. -/
scoped notation "nmsX" => (routeKeyData X (routeTyping X)).names

end SymPlGH.Record.Direct.Notation.nmsX

namespace SymPlGH.Record.Direct.Notation.VtX

set_option hygiene false in
/-- `VtX` abbreviates `ClassVariant Dp DL DR Cc`. -/
scoped notation "VtX" => ClassVariant Dp DL DR Cc

end SymPlGH.Record.Direct.Notation.VtX

namespace SymPlGH.Record.Direct.Notation.RLX

set_option hygiene false in
/-- `RLX` abbreviates `routeRail X`. -/
scoped notation "RLX" => routeRail X

end SymPlGH.Record.Direct.Notation.RLX

namespace SymPlGH.Record.Direct.Notation.TABX

set_option hygiene false in
/-- `TABX` abbreviates `(routeTableSide X).table`. -/
scoped notation "TABX" => (routeTableSide X).table

end SymPlGH.Record.Direct.Notation.TABX

namespace SymPlGH.Record.Direct.Notation.RTr

set_option hygiene false in
open scoped «TDX» «cjX» «fdX» in
/-- `RTr` abbreviates `(TDX).datum (fdX) (cjX)`. -/
scoped notation "RTr" => (TDX).datum (fdX) (cjX)

end SymPlGH.Record.Direct.Notation.RTr

namespace SymPlGH.Record.Direct.Notation.R0r

set_option hygiene false in
open scoped «CdX» «cjX» «fdX» in
/-- `R0r` abbreviates `(CdX).datum (fdX) (cjX)`. -/
scoped notation "R0r" => (CdX).datum (fdX) (cjX)

end SymPlGH.Record.Direct.Notation.R0r

namespace SymPlGH.Record.Direct.Notation.HV

set_option hygiene false in
open scoped «VtX» in
/-- `HV` abbreviates `Equiv.Perm (VtX)`. -/
scoped notation "HV" => Equiv.Perm (VtX)

end SymPlGH.Record.Direct.Notation.HV

namespace SymPlGH.Record.Direct.Notation.TL

set_option hygiene false in
open scoped «CdX» «TDX» «cjX» «fdX» «sVX» in
/-- `TL` abbreviates `routeLiftedL (CdX) (TDX) (fdX) (cjX) (sVX)`. -/
scoped notation "TL" => routeLiftedL (CdX) (TDX) (fdX) (cjX) (sVX)

end SymPlGH.Record.Direct.Notation.TL

namespace SymPlGH.Record.Direct.Notation.XR

set_option hygiene false in
open scoped «CdX» «RLX» «cjX» «fdX» in
/-- `XR` abbreviates `(CdX).routeExpansion (fdX) (cjX) (RLX) RI.keptTable`. -/
scoped notation "XR" => (CdX).routeExpansion (fdX) (cjX) (RLX) RI.keptTable

end SymPlGH.Record.Direct.Notation.XR

namespace SymPlGH.Record.Direct.Notation.KR

set_option hygiene false in
open scoped «RLX» in
/-- `KR` abbreviates `RI.keyK (RLX)`. -/
scoped notation "KR" => RI.keyK (RLX)

end SymPlGH.Record.Direct.Notation.KR

namespace SymPlGH.Record.Direct.Notation.FACTS

set_option hygiene false in
open scoped «CdX» «KR» «TL» «XR» «nmsX» «sVX» in
/-- `FACTS` abbreviates a term built from `routeEnvIn_facts`. -/
scoped notation "FACTS" => routeEnvIn_facts Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL)
  hreaders (XR) (nameLetterProgram (nmsX)) (routeLetter_val (CdX)) (routeTypedLetter (nmsX) (sVX)) tlP htl act slot0
    loProgram railP
  hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀

end SymPlGH.Record.Direct.Notation.FACTS

namespace SymPlGH.Record.Direct.Notation.CAP

set_option hygiene false in
open scoped «CdX» «cjX» «fdX» in
/-- `CAP` abbreviates a term built from `letterCapOf`. -/
scoped notation "CAP" => letterCapOf (R := (CdX).datum (fdX) (cjX)) (CdX).lo ((CdX).lo_dual_datum (f := (fdX)) (conj :=
  (cjX)))

end SymPlGH.Record.Direct.Notation.CAP

namespace SymPlGH.Record.Direct.Notation.CUP

set_option hygiene false in
open scoped «CdX» «cjX» «fdX» in
/-- `CUP` abbreviates a term built from `letterCupOf`. -/
scoped notation "CUP" => letterCupOf (R := (CdX).datum (fdX) (cjX)) (CdX).lo ((CdX).lo_dual_datum (f := (fdX)) (conj :=
  (cjX)))

end SymPlGH.Record.Direct.Notation.CUP

namespace SymPlGH.Record.Direct.Notation.UW

set_option hygiene false in
open scoped «CdX» «KR» «VtX» «cjX» «fdX» in
/-- `UW` abbreviates a term built from `uWinLP`. -/
scoped notation "UW" => uWinLP Tb LB Gl ((CdX).datum (fdX) (cjX)) (Equiv.Perm (VtX)) d routeDecProgram KR

end SymPlGH.Record.Direct.Notation.UW

namespace SymPlGH.Record.Direct.Notation.EL

set_option hygiene false in
open scoped «HV» «R0r» in
/-- `EL` abbreviates `WEnvL Tb Gl (R0r) HV d`. -/
scoped notation "EL" => WEnvL Tb Gl (R0r) HV d

end SymPlGH.Record.Direct.Notation.EL

namespace SymPlGH.Record.Direct.Notation.PT

set_option hygiene false in
open scoped «TL» «XR» «nmsX» «sVX» in
/-- `PT` abbreviates a term built from `typedDecoProgram`. -/
scoped notation "PT" => typedDecoProgram (TL) (XR).letterOf (routeTypedLetter (nmsX) (sVX)) P₀

end SymPlGH.Record.Direct.Notation.PT

namespace SymPlGH.Record.Direct.Notation.DZ

set_option hygiene false in
/-- `DZ` abbreviates `fun z => tdReading (D₀Z z) loT un hcountR (vZ z) P₀ act κ`. -/
scoped notation "DZ" => fun z => tdReading (D₀Z z) loT un hcountR (vZ z) P₀ act κ

end SymPlGH.Record.Direct.Notation.DZ

namespace SymPlGH.Record.Direct.Notation.HCZ

set_option hygiene false in
open scoped «CdX» «DZ» «TDX» «TL» «XR» «cjX» «fdX» «nmsX» «sVX» in
/-- `HCZ z` abbreviates a term built from `refCons_typed`. -/
scoped notation "HCZ" z => refCons_typed (TL) un (XR).letterOf (routeTypedLetter (nmsX) (sVX)) P₀ (DZ z)
  (routeLifted_σ_lo_dual (TDX) (fdX) (cjX) (sVX) (CdX) mate) (routeTypedLetter_dual (TDX) (fdX) (cjX) (sVX) (CdX) mate)
  hlo hunlo

end SymPlGH.Record.Direct.Notation.HCZ

namespace SymPlGH.Record.Direct.Notation.ARZ

set_option hygiene false in
open scoped «CdX» «TDX» «XR» «cjX» «fdX» «nmsX» «sVX» in
/-- `ARZ` abbreviates a term built from `z`. -/
scoped notation "ARZ" => fun z => liftSelReliftTD (XR).letterOf (routeTypedLetter (nmsX) (sVX)) loT hτ P₀ (D₀Z z)
  un hcountR
  (vZ z) κ hun hunlo hlo (routeTypedLetter_dual (TDX) (fdX) (cjX)
    (sVX) (CdX) mate)
  (routeLifted_σ_lo_dual (TDX) (fdX) (cjX) (sVX) (CdX) mate) hS

end SymPlGH.Record.Direct.Notation.ARZ

namespace SymPlGH.Record.Direct.Notation.ILF

set_option hygiene false in
open scoped «EL» «HV» «RTr» in
/-- `ILF` abbreviates a term built from `EL`. -/
scoped notation "ILF" => EL × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV)))

end SymPlGH.Record.Direct.Notation.ILF

namespace SymPlGH.Record.Direct.Notation.IXF

set_option hygiene false in
open scoped «HV» «R0r» «RTr» in
/-- `IXF` abbreviates a term built from `prodBitEncoding`. -/
scoped notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (wgFrBits (liftStBits (RTr) HV) (aToksBits
    (RTr) HV))

end SymPlGH.Record.Direct.Notation.IXF

namespace SymPlGH.Record.Direct.Notation.E0

set_option hygiene false in
open scoped «CdX» «TL» «XR» «nmsX» in
/-- `E0` abbreviates a term built from `EvenProg.envLP`. -/
scoped notation "E0" => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram (nmsX)) (routeLetter_val (CdX)) code act
    code₀).run (((c, P₀), []), b₀)

end SymPlGH.Record.Direct.Notation.E0

namespace SymPlGH.Record.Direct.Notation.OUT

set_option hygiene false in
open scoped «ARZ» «TL» «XR» in
/-- `OUT` abbreviates a term built from `z`. -/
scoped notation "OUT" => fun z => outOL code act (EvenProg.inPC (TL) (XR) (eraseDecorated P₀))
  (EvenProg.outPC (TL) (XR) (eraseDecorated P₀)) (eraseDecorated P₀) (ARZ z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ
      (vR.σ z)

end SymPlGH.Record.Direct.Notation.OUT

namespace SymPlGH.Record.Direct.Notation.RTr_2

set_option hygiene false in
/-- `RTr` abbreviates `TDd.datum fd cj`. -/
scoped notation "RTr" => TDd.datum fd cj

end SymPlGH.Record.Direct.Notation.RTr_2

namespace SymPlGH.Record.Direct.Notation.R0r_2

set_option hygiene false in
/-- `R0r` abbreviates `Cd.datum fd cj`. -/
scoped notation "R0r" => Cd.datum fd cj

end SymPlGH.Record.Direct.Notation.R0r_2

namespace SymPlGH.Record.Direct.Notation.HV_2

set_option hygiene false in
/-- `HV` abbreviates `Equiv.Perm Vt`. -/
scoped notation "HV" => Equiv.Perm Vt

end SymPlGH.Record.Direct.Notation.HV_2

namespace SymPlGH.Record.Direct.Notation.TL_2

set_option hygiene false in
/-- `TL` abbreviates `routeLiftedL Cd TDd fd cj sV`. -/
scoped notation "TL" => routeLiftedL Cd TDd fd cj sV

end SymPlGH.Record.Direct.Notation.TL_2

namespace SymPlGH.Record.Direct.Notation.XR_2

set_option hygiene false in
/-- `XR` abbreviates `Cd.routeExpansion fd cj railT RI.keptTable`. -/
scoped notation "XR" => Cd.routeExpansion fd cj railT RI.keptTable

end SymPlGH.Record.Direct.Notation.XR_2

namespace SymPlGH.Record.Direct.Notation.KR_2

set_option hygiene false in
/-- `KR` abbreviates `RI.keyK railT`. -/
scoped notation "KR" => RI.keyK railT

end SymPlGH.Record.Direct.Notation.KR_2

namespace SymPlGH.Record.Direct.Notation.FACTS_2

set_option hygiene false in
open scoped KR_2 TL_2 XR_2 in
/-- `FACTS` abbreviates a term built from `routeEnvIn_facts`. -/
scoped notation "FACTS" => routeEnvIn_facts Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL)
  hreaders (XR) (nameLetterProgram nms) (routeLetter_val Cd) (routeTypedLetter nms sV) tlP htl act slot0 loProgram railP
  hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀

end SymPlGH.Record.Direct.Notation.FACTS_2

namespace SymPlGH.Record.Direct.Notation.CAP_2

set_option hygiene false in
/-- `CAP` abbreviates a term built from `letterCapOf`. -/
scoped notation "CAP" => letterCapOf (R := Cd.datum fd cj) Cd.lo (Cd.lo_dual_datum (f := fd) (conj := cj))

end SymPlGH.Record.Direct.Notation.CAP_2

namespace SymPlGH.Record.Direct.Notation.CUP_2

set_option hygiene false in
/-- `CUP` abbreviates a term built from `letterCupOf`. -/
scoped notation "CUP" => letterCupOf (R := Cd.datum fd cj) Cd.lo (Cd.lo_dual_datum (f := fd) (conj := cj))

end SymPlGH.Record.Direct.Notation.CUP_2

namespace SymPlGH.Record.Direct.Notation.UW_2

set_option hygiene false in
open scoped KR_2 in
/-- `UW` abbreviates a term built from `uWinLP`. -/
scoped notation "UW" => uWinLP Tb LB Gl (Cd.datum fd cj) (Equiv.Perm Vt) d routeDecProgram KR

end SymPlGH.Record.Direct.Notation.UW_2

namespace SymPlGH.Record.Direct.Notation.EL_2

set_option hygiene false in
open scoped HV_2 R0r_2 in
/-- `EL` abbreviates `WEnvL Tb Gl (R0r) HV d`. -/
scoped notation "EL" => WEnvL Tb Gl (R0r) HV d

end SymPlGH.Record.Direct.Notation.EL_2

namespace SymPlGH.Record.Direct.Notation.ALZ

set_option hygiene false in
open scoped R0r_2 TL_2 in
/-- `ALZ` abbreviates a term built from `z`. -/
scoped notation "ALZ" => fun z => liftSelTyped (TL) (R0r).readerCount hreaders un hun act PT (DZ z) hunlo hS (hconsZ z)

end SymPlGH.Record.Direct.Notation.ALZ

namespace SymPlGH.Record.Direct.Notation.ILF_2

set_option hygiene false in
open scoped EL_2 HV_2 RTr_2 in
/-- `ILF` abbreviates a term built from `EL`. -/
scoped notation "ILF" => EL × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV)))

end SymPlGH.Record.Direct.Notation.ILF_2

namespace SymPlGH.Record.Direct.Notation.IXF_2

set_option hygiene false in
open scoped HV_2 R0r_2 RTr_2 in
/-- `IXF` abbreviates a term built from `prodBitEncoding`. -/
scoped notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (wgFrBits (liftStBits (RTr) HV) (aToksBits
    (RTr) HV))

end SymPlGH.Record.Direct.Notation.IXF_2

namespace SymPlGH.Record.Direct.Notation.WkR

set_option hygiene false in
open scoped R0r_2 TL_2 XR_2 in
/-- `WkR` abbreviates a term built from `routeCoreWalkA`. -/
scoped notation "WkR" => routeCoreWalkA (R0r) d (TL) (R0r).readerCount hreaders act A (XR) code P₀ HoutL

end SymPlGH.Record.Direct.Notation.WkR

namespace SymPlGH.Record.Direct.Notation.E0_2

set_option hygiene false in
open scoped TL_2 XR_2 in
/-- `E0` abbreviates a term built from `EvenProg.envLP`. -/
scoped notation "E0" => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run (((c, P₀), []), b₀)

end SymPlGH.Record.Direct.Notation.E0_2

namespace SymPlGH.Record.Direct.Notation.P0

set_option hygiene false in
open scoped «WkR» in
/-- `P0` abbreviates a term built from `CoreVisit.armCR`. -/
scoped notation "P0" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR vR) cl U, q + cl.tokens.length, β)

end SymPlGH.Record.Direct.Notation.P0

namespace SymPlGH.Record.Direct.Notation.OUT_2

set_option hygiene false in
open scoped TL_2 XR_2 in
/-- `OUT` abbreviates a term built from `z`. -/
scoped notation "OUT" => fun z => outOL code act (EvenProg.inPC (TL) (XR) (eraseDecorated P₀))
  (EvenProg.outPC (TL) (XR) (eraseDecorated P₀)) (eraseDecorated P₀) (A z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ
      (vR.σ z)

end SymPlGH.Record.Direct.Notation.OUT_2

namespace SymPlGH.Record.Direct.Notation.FACTS_3

set_option hygiene false in
open scoped KR_2 TL_2 XR_2 in
/-- `FACTS` abbreviates a term built from `routeEnvIn_facts`. -/
scoped notation "FACTS" => routeEnvIn_facts Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL)
  hreaders (XR) (nameLetterProgram nms) (routeLetter_val Cd) (routeTypedLetter nms sV) tlP htl act slot0 loProgram railP
  hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀

end SymPlGH.Record.Direct.Notation.FACTS_3

namespace SymPlGH.Record.Direct.Notation.UW_3

set_option hygiene false in
open scoped KR_2 in
/-- `UW` abbreviates a term built from `uWinLP`. -/
scoped notation "UW" => uWinLP Tb LB Gl (Cd.datum fd cj) (Equiv.Perm Vt) d routeDecProgram KR

end SymPlGH.Record.Direct.Notation.UW_3

namespace SymPlGH.Record.Direct.Notation.EL_3

set_option hygiene false in
open scoped HV_2 R0r_2 in
/-- `EL` abbreviates `WEnvL Tb Gl (R0r) HV d`. -/
scoped notation "EL" => WEnvL Tb Gl (R0r) HV d

end SymPlGH.Record.Direct.Notation.EL_3

namespace SymPlGH.Record.Direct.Notation.ALZ_2

set_option hygiene false in
open scoped R0r_2 TL_2 in
/-- `ALZ` abbreviates a term built from `z`. -/
scoped notation "ALZ" => fun z => liftSelTyped (TL) (R0r).readerCount hreaders un hun act PT (DZ z) hunlo hS (hconsZ z)

end SymPlGH.Record.Direct.Notation.ALZ_2

namespace SymPlGH.Record.Direct.Notation.ILF_3

set_option hygiene false in
open scoped EL_2 EL_3 HV_2 RTr_2 in
/-- `ILF` abbreviates a term built from `EL`. -/
scoped notation "ILF" => EL × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV)))

end SymPlGH.Record.Direct.Notation.ILF_3

namespace SymPlGH.Record.Direct.Notation.IXF_3

set_option hygiene false in
open scoped HV_2 R0r_2 RTr_2 in
/-- `IXF` abbreviates a term built from `prodBitEncoding`. -/
scoped notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (wgFrBits (liftStBits (RTr) HV) (aToksBits
    (RTr) HV))

end SymPlGH.Record.Direct.Notation.IXF_3

namespace SymPlGH.Record.Direct.Notation.WkR_2

set_option hygiene false in
open scoped R0r_2 TL_2 XR_2 in
/-- `WkR` abbreviates a term built from `routeCoreWalk`. -/
scoped notation "WkR" => routeCoreWalk (R0r) d (TL) (R0r).readerCount hreaders un hun act PT DZ hunlo hS hconsZ (XR)
    code P₀ HoutL

end SymPlGH.Record.Direct.Notation.WkR_2

namespace SymPlGH.Record.Direct.Notation.E0_3

set_option hygiene false in
open scoped TL_2 XR_2 in
/-- `E0` abbreviates a term built from `EvenProg.envLP`. -/
scoped notation "E0" => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run (((c, P₀), []), b₀)

end SymPlGH.Record.Direct.Notation.E0_3

namespace SymPlGH.Record.Direct.Notation.P0_2

set_option hygiene false in
open scoped «WkR» WkR_2 in
/-- `P0` abbreviates a term built from `CoreVisit.armCR`. -/
scoped notation "P0" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR vR) cl U, q + cl.tokens.length, β)

end SymPlGH.Record.Direct.Notation.P0_2

namespace SymPlGH.Record.Direct.Notation.OUT_3

set_option hygiene false in
open scoped «ALZ» ALZ_2 TL_2 XR_2 in
/-- `OUT` abbreviates a term built from `z`. -/
scoped notation "OUT" => fun z => outOL code act (EvenProg.inPC (TL) (XR) (eraseDecorated P₀))
  (EvenProg.outPC (TL) (XR) (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ
      (vR.σ z)

end SymPlGH.Record.Direct.Notation.OUT_3

namespace SymPlGH.Record.Direct.Notation.FACTS_4

set_option hygiene false in
open scoped KR_2 TL_2 XR_2 in
/-- `FACTS` abbreviates a term built from `routeEnvIn_facts`. -/
scoped notation "FACTS" => routeEnvIn_facts Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks KR (TL)
  hreaders (XR) (nameLetterProgram nms) (routeLetter_val Cd) (routeTypedLetter nms sV) tlP htl act slot0 loProgram railP
  hrail leafFlagP eI exprP PcP phiP sharedP origTP origIP marksProgram trLabel stripLP c₀

end SymPlGH.Record.Direct.Notation.FACTS_4

namespace SymPlGH.Record.Direct.Notation.UW_4

set_option hygiene false in
open scoped KR_2 in
/-- `UW` abbreviates a term built from `uWinLP`. -/
scoped notation "UW" => uWinLP Tb LB Gl (Cd.datum fd cj) (Equiv.Perm Vt) d routeDecProgram KR

end SymPlGH.Record.Direct.Notation.UW_4

namespace SymPlGH.Record.Direct.Notation.EL_4

set_option hygiene false in
open scoped HV_2 R0r_2 in
/-- `EL` abbreviates `WEnvL Tb Gl (R0r) HV d`. -/
scoped notation "EL" => WEnvL Tb Gl (R0r) HV d

end SymPlGH.Record.Direct.Notation.EL_4

namespace SymPlGH.Record.Direct.Notation.PT_2

set_option hygiene false in
open scoped TL_2 XR_2 in
/-- `PT` abbreviates a term built from `typedDecoProgram`. -/
scoped notation "PT" => typedDecoProgram (TL) (XR).letterOf (routeTypedLetter nms sV) P₀

end SymPlGH.Record.Direct.Notation.PT_2

namespace SymPlGH.Record.Direct.Notation.HCZ_2

set_option hygiene false in
open scoped «DZ» TL_2 XR_2 in
/-- `HCZ z` abbreviates a term built from `refCons_typed`. -/
scoped notation "HCZ" z => refCons_typed (TL) un (XR).letterOf (routeTypedLetter nms sV) P₀ (DZ z)
  (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) (routeTypedLetter_dual TDd fd cj sV Cd mate) hlo hunlo

end SymPlGH.Record.Direct.Notation.HCZ_2

namespace SymPlGH.Record.Direct.Notation.ARZ_2

set_option hygiene false in
open scoped XR_2 in
/-- `ARZ` abbreviates a term built from `z`. -/
scoped notation "ARZ" => fun z => liftSelReliftTD (XR).letterOf (routeTypedLetter nms sV) loT hτ P₀ (D₀Z z) un hcountR
  (vZ z) κ hun hunlo hlo (routeTypedLetter_dual TDd fd cj sV Cd mate) (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) hS

end SymPlGH.Record.Direct.Notation.ARZ_2

namespace SymPlGH.Record.Direct.Notation.ILF_4

set_option hygiene false in
open scoped EL_2 EL_3 EL_4 HV_2 RTr_2 in
/-- `ILF` abbreviates a term built from `EL`. -/
scoped notation "ILF" => EL × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV)))

end SymPlGH.Record.Direct.Notation.ILF_4

namespace SymPlGH.Record.Direct.Notation.IXF_4

set_option hygiene false in
open scoped HV_2 R0r_2 RTr_2 in
/-- `IXF` abbreviates a term built from `prodBitEncoding`. -/
scoped notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl (R0r) HV d) (wgFrBits (liftStBits (RTr) HV) (aToksBits
    (RTr) HV))

end SymPlGH.Record.Direct.Notation.IXF_4

namespace SymPlGH.Record.Direct.Notation.WkR_3

set_option hygiene false in
open scoped ARZ_2 R0r_2 TL_2 XR_2 in
/-- `WkR` abbreviates a term built from `routeCoreWalkA`. -/
scoped notation "WkR" => routeCoreWalkA (R0r) d (TL) (R0r).readerCount hreaders act ARZ (XR) code P₀ HoutL

end SymPlGH.Record.Direct.Notation.WkR_3

namespace SymPlGH.Record.Direct.Notation.E0_4

set_option hygiene false in
open scoped TL_2 XR_2 in
/-- `E0` abbreviates a term built from `EvenProg.envLP`. -/
scoped notation "E0" => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run (((c, P₀), []), b₀)

end SymPlGH.Record.Direct.Notation.E0_4

namespace SymPlGH.Record.Direct.Notation.P0_3

set_option hygiene false in
open scoped «WkR» WkR_2 WkR_3 in
/-- `P0` abbreviates a term built from `CoreVisit.armCR`. -/
scoped notation "P0" => (CoreVisit.armCR WkR (EvenProg.rowCoreVisit WkR vR) cl U, q + cl.tokens.length, β)

end SymPlGH.Record.Direct.Notation.P0_3

namespace SymPlGH.Record.Direct.Notation.OUT_4

set_option hygiene false in
open scoped ARZ_2 TL_2 XR_2 in
/-- `OUT` abbreviates a term built from `z`. -/
scoped notation "OUT" => fun z => outOL code act (EvenProg.inPC (TL) (XR) (eraseDecorated P₀))
  (EvenProg.outPC (TL) (XR) (eraseDecorated P₀)) (eraseDecorated P₀) (ARZ z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ
      (vR.σ z)

end SymPlGH.Record.Direct.Notation.OUT_4

namespace SymPlGH.Record.Direct.Notation.LOT

set_option hygiene false in
/-- `LOT` abbreviates `routeLoAt (TDd := TDd) (fd := fd) (cj := cj)`. -/
scoped notation "LOT" => routeLoAt (TDd := TDd) (fd := fd) (cj := cj)

end SymPlGH.Record.Direct.Notation.LOT

namespace SymPlGH.Record.Direct.Notation.HLT

set_option hygiene false in
/-- `HLT` abbreviates a term built from `routeLoAt_lift`. -/
scoped notation "HLT" => routeLoAt_lift (TDd := TDd) (sV := sV) (RI := RI) (railT := railT)

end SymPlGH.Record.Direct.Notation.HLT

namespace SymPlGH.Record.Direct.Notation.HLF

set_option hygiene false in
/-- `HLF` abbreviates a term built from `routeLoAt_liftF`. -/
scoped notation "HLF" => routeLoAt_liftF (TDd := TDd) (sV := sV) (railT := railT) (table := table)

end SymPlGH.Record.Direct.Notation.HLF

namespace SymPlGH.Record.Direct.Notation.PT_3

set_option hygiene false in
open scoped TL_2 XR_2 in
/-- `PT` abbreviates a term built from `typedDecoProgram`. -/
scoped notation "PT" => typedDecoProgram (TL) (XR).letterOf (routeTypedLetter nms sV) (Pf x)

end SymPlGH.Record.Direct.Notation.PT_3

namespace SymPlGH.Record.Direct.Notation.E0_5

set_option hygiene false in
open scoped TL_2 XR_2 in
/-- `E0` abbreviates a term built from `EvenProg.envLP`. -/
scoped notation "E0" => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run ((((cf x), (Pf x)), []), b₀)

end SymPlGH.Record.Direct.Notation.E0_5

namespace SymPlGH.Record.Direct.Notation.VtX_CL_etc

set_option hygiene false in
open scoped «CdX» «cjX» «fdX» in
/-- `CL` abbreviates `CExpr.table (S := ((CdX).datum (fdX) (cjX)).signature) l s t`. -/
scoped notation "CL" => CExpr.table (S := ((CdX).datum (fdX) (cjX)).signature) l s t

set_option hygiene false in
/-- `VtX` abbreviates `ClassVariant D DL DR C`. -/
scoped notation "VtX" => ClassVariant D DL DR C

set_option hygiene false in
/-- `HV` abbreviates `Equiv.Perm (VtX)`. -/
scoped notation "HV" => Equiv.Perm (VtX)

set_option hygiene false in
open scoped «CdX» «RLX» «cjX» «fdX» in
/-- `XR` abbreviates `(CdX).routeExpansion (fdX) (cjX) (RLX) Dᵢ.keptTable`. -/
scoped notation "XR" => (CdX).routeExpansion (fdX) (cjX) (RLX) Dᵢ.keptTable

end SymPlGH.Record.Direct.Notation.VtX_CL_etc

namespace SymPlGH.Record.Direct.Notation.XKm_KR

set_option hygiene false in
open scoped «RLX» in
/-- `KR` abbreviates `Dᵢ.keyK (RLX)`. -/
scoped notation "KR" => Dᵢ.keyK (RLX)

set_option hygiene false in
open scoped «CdX» «R0r» «RLX» «cjX» «fdX» in
/-- `XKm` abbreviates a term built from `datumExpansionAt`. -/
scoped notation "XKm" => datumExpansionAt (R := (R0r).withMirrors) (CdX).lo ((CdX).lo_dual_datum (f := (fdX))
  (conj := (cjX))) (RLX) (mirrorTable (R := R0r) (CdX).lo Dᵢ.keptTable)

end SymPlGH.Record.Direct.Notation.XKm_KR

namespace SymPlGH.Record.Direct.Notation.KTR_MZR_etc

set_option hygiene false in
open scoped «RLX» in
/-- `KTR` abbreviates `Dᵢ.turnKR (RLX)`. -/
scoped notation "KTR" => Dᵢ.turnKR (RLX)

set_option hygiene false in
/-- `MZR` abbreviates a term built from `z`. -/
scoped notation "MZR" => fun z : Fin (psf x).length → Fin (textLabelCount (routeTDatum X)) => routeMerged (sharedPC.run
  (x, List.ofFn z)) (PcPC.run (x, List.ofFn z))
  (phiPC.run (x, List.ofFn z)) railPC.run (sharedPC.run (x, List.ofFn z)).turns (origTPC.run (x, List.ofFn z))

set_option hygiene false in
open scoped «CdX» «RLX» «TABX» «cjX» «fdX» in
/-- `XF` abbreviates `(CdX).routeExpansion (fdX) (cjX) (RLX) (TABX)`. -/
scoped notation "XF" => (CdX).routeExpansion (fdX) (cjX) (RLX) (TABX)

end SymPlGH.Record.Direct.Notation.KTR_MZR_etc

namespace SymPlGH.Record.Direct.Notation.KmaxR_UW_etc

set_option hygiene false in
open scoped «R0r» VtX_CL_etc in
/-- `EL` abbreviates `WEnvL TbC GlC (R0r) HV (textLabelCount (routeTDatum X))`. -/
scoped notation "EL" => WEnvL TbC GlC (R0r) HV (textLabelCount (routeTDatum X))

set_option hygiene false in
open scoped KTR_MZR_etc «RLX» in
/-- `KmaxR` abbreviates `Dᵢ.leafNVR (RLX) + (KTR) * Dᵢ.leafNWR (RLX) + (KTR) + 1`. -/
scoped notation "KmaxR" => Dᵢ.leafNVR (RLX) + (KTR) * Dᵢ.leafNWR (RLX) + (KTR) + 1

set_option hygiene false in
open scoped «CdX» VtX_CL_etc XKm_KR «cjX» «fdX» in
/-- `UW` abbreviates a term built from `uWinLP`. -/
scoped notation "UW" => uWinLP TbC LBC GlC ((CdX).datum (fdX) (cjX)) (Equiv.Perm (VtX)) (textLabelCount (routeTDatum X))
  routeDecProgram KR

end SymPlGH.Record.Direct.Notation.KmaxR_UW_etc

namespace SymPlGH.Record.Direct.Notation.ILF_IXF

set_option hygiene false in
open scoped KmaxR_UW_etc «RTr» VtX_CL_etc in
/-- `ILF` abbreviates a term built from `EL`. -/
scoped notation "ILF" => EL × WFrame (LiftSt HV (RTr).Perms) (List (Tok (RTr) × (HV × HV)))

set_option hygiene false in
open scoped «R0r» «RTr» VtX_CL_etc in
/-- `IXF` abbreviates a term built from `prodBitEncoding`. -/
scoped notation "IXF" => prodBitEncoding (wenvLBits TbC LBC GlC (R0r) HV (textLabelCount (routeTDatum X))) (wgFrBits
  (liftStBits (RTr) HV) (aToksBits
    (RTr) HV))

end SymPlGH.Record.Direct.Notation.ILF_IXF

namespace SymPlGH.Record.Direct.Notation.RExpr_LOCP

set_option hygiene false in
open scoped KTR_MZR_etc KmaxR_UW_etc «R0r» «RLX» VtX_CL_etc XKm_KR in
/-- `LOCP` abbreviates a term built from `EvenProg.locHPKL`. -/
scoped notation "LOCP" => EvenProg.locHPKL TbC LBC GlC (R0r) HV (textLabelCount (routeTDatum X)) Sh.hr Sh.Pt
  (textLabelCode (routeTDatum X)) hrL (XR) Sh.wt Sh.Cons Sh.lift Sh.ty Sh.lmatL (Dᵢ.locKeysR
    (RLX)) (KTR) KR UW

set_option hygiene false in
/-- `RExpr` abbreviates `SymPlGH.Evaluation.Odd.Record.Expr`. -/
scoped notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

end SymPlGH.Record.Direct.Notation.RExpr_LOCP

namespace SymPlGH.Record.Direct.Notation.TQ_PC

set_option hygiene false in
open scoped VtX_CL_etc in
/-- `PC` abbreviates `EvenProg.rootAt Ko.tq (.comp (CL) Ko.U)`. -/
scoped notation "PC" => EvenProg.rootAt Ko.tq (.comp (CL) Ko.U)

set_option hygiene false in
open scoped VtX_CL_etc in
/-- `TQ` abbreviates `Ko.tq + (CL).tokens.length`. -/
scoped notation "TQ" => Ko.tq + (CL).tokens.length

end SymPlGH.Record.Direct.Notation.TQ_PC

namespace SymPlGH.Record.Direct.Notation.PT_4

set_option hygiene false in
open scoped TL_2 XR_2 in
/-- `PT` abbreviates a term built from `typedDecoProgram`. -/
scoped notation "PT" => typedDecoProgram (TL) (XR).letterOf (routeTypedLetter nms sV) P₀

end SymPlGH.Record.Direct.Notation.PT_4

namespace SymPlGH.Record.Direct.Notation.HCZ_3

set_option hygiene false in
open scoped «DZ» TL_2 XR_2 in
/-- `HCZ z` abbreviates a term built from `refCons_typed`. -/
scoped notation "HCZ" z => refCons_typed (TL) un (XR).letterOf (routeTypedLetter nms sV) P₀ (DZ z)
  (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) (routeTypedLetter_dual TDd fd cj sV Cd mate)
  hlo hunlo

end SymPlGH.Record.Direct.Notation.HCZ_3

namespace SymPlGH.Record.Direct.Notation.ARZ_3

set_option hygiene false in
open scoped XR_2 in
/-- `ARZ` abbreviates a term built from `z`. -/
scoped notation "ARZ" => fun z => liftSelReliftTD (XR).letterOf (routeTypedLetter nms sV) loT hτ P₀ (D₀Z z) un hcountR
  (vZ z) κ hun hunlo hlo (routeTypedLetter_dual TDd fd cj sV Cd mate)
  (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) hS

end SymPlGH.Record.Direct.Notation.ARZ_3

namespace SymPlGH.Record.Direct.Notation.OUT_5

set_option hygiene false in
open scoped ARZ_3 TL_2 XR_2 in
/-- `OUT` abbreviates a term built from `z`. -/
scoped notation "OUT" => fun z => outOL code act (EvenProg.inPC (TL) (XR) (eraseDecorated P₀))
  (EvenProg.outPC (TL) (XR) (eraseDecorated P₀)) (eraseDecorated P₀) (ARZ z) (HoutL z) vR.node (vR.y z) vR.off vR.ρ
      (vR.σ z)

end SymPlGH.Record.Direct.Notation.OUT_5
