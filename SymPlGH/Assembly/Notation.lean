module

public import Mathlib
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelTerms
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Shared notations of `SymPlGH/Assembly`

Notations that several files of `SymPlGH/Assembly` declare with the same text. Each one is declared with `hygiene
false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each notation, or
each set of notations that the files always declare together, is scoped in its own namespace under `SymPlGH.Notation`;
a file opens with `open scoped` exactly the ones it uses, at the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Notation.SCc

set_option hygiene false in
/-- `SCc` abbreviates a term built from `RNatCell.cellSorts`. -/
scoped notation "SCc" => (RNatCell.cellSorts cell cell.gradeLetterDataOld cell.centreLetterDataOld
  (jCutCompEvery jCutDataEvery C hs finite roots pair S cell))

end SymPlGH.Notation.SCc

namespace SymPlGH.Notation.DtD

set_option hygiene false in
open scoped «SCc» in
/-- `DtD` abbreviates a term built from `cellCodes`. -/
scoped notation "DtD" => (cellCodes cell (RNatCell.sortsLeftD cell (two_lt_two_pow hs) SCc
  (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1))

end SymPlGH.Notation.DtD

namespace SymPlGH.Notation.HWc

set_option hygiene false in
/-- `HWc` abbreviates a term built from `cells_j_legs_words_diag`. -/
scoped notation "HWc" => (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag C hs finite roots pair S cell)

end SymPlGH.Notation.HWc

namespace SymPlGH.Notation.cSc

set_option hygiene false in
/-- `cSc` abbreviates a term built from `RNatCell.jCutScale`. -/
scoped notation "cSc" => (RNatCell.jCutScale (jCutDataEvery C hs finite roots pair S cell))

end SymPlGH.Notation.cSc

namespace SymPlGH.Notation.Lp

set_option hygiene false in
/-- `Lp` abbreviates `FramedCyclicPresentation.localPalette D (2 ^ s)`. -/
scoped notation "Lp" => FramedCyclicPresentation.localPalette D (2 ^ s)

end SymPlGH.Notation.Lp

namespace SymPlGH.Notation.cwD

set_option hygiene false in
open scoped «Lp» in
/-- `cwD` abbreviates a term built from `chargeWord`. -/
scoped notation "cwD" => chargeWord (Lp) (2 ^ s) (localPalette_leftOrder_dvd D (2 ^ s))
  (localPalette_rightOrder_dvd D (2 ^ s))

end SymPlGH.Notation.cwD

namespace SymPlGH.Notation.ActC

set_option hygiene false in
open scoped «DtD» «HWc» «cSc» in
/-- `ActC` abbreviates a term built from `j`. -/
scoped notation "ActC" => (fun (j : Fin 2) x => ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
  cell.cellLegsAct DtD cell.jHostChartW HWc j x)

end SymPlGH.Notation.ActC

namespace SymPlGH.Notation.KJ

set_option hygiene false in
open scoped «DtD» in
/-- `KJ a` abbreviates a term built from `openedNewCodes`. -/
scoped notation "KJ" a:max => (openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))

end SymPlGH.Notation.KJ

namespace SymPlGH.Notation.QJ

set_option hygiene false in
open scoped «ActC» «DtD» in
/-- `QJ j h` abbreviates `placeSlice (openedPointAction DtD L ActC j) h`. -/
scoped notation "QJ" j:max h:max => placeSlice (openedPointAction DtD L ActC j) h

end SymPlGH.Notation.QJ

namespace SymPlGH.Notation.eo

set_option hygiene false in
open scoped «SCc» in
/-- `eo j` abbreviates a term built from `h`. -/
scoped notation "eo" j:max => (fun h => RNatCell.sortsRelD cell (two_lt_two_pow hs) SCc
  (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1
    (RNatSort.comp j) h (RNatCell.cellPairPt S))

end SymPlGH.Notation.eo

namespace SymPlGH.Notation.FH

set_option hygiene false in
open scoped Kronecker in
/-- `FH j` abbreviates a term built from `RNatCell.cellHeadPin`. -/
scoped notation "FH" j:max => (RNatCell.cellHeadPin cell j (RNatCell.cellPairPt S) ⊗ₖ
  (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))

end SymPlGH.Notation.FH

namespace SymPlGH.Notation.HA

set_option hygiene false in
open scoped «DtD» in
/-- `HA o j` abbreviates a term built from `ResolvedChargedData.headAction`. -/
scoped notation "HA" o:max j:max => ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) o j

end SymPlGH.Notation.HA

namespace SymPlGH.Notation.HLn_HRn

set_option hygiene false in
open scoped «DtD» in
/-- `HLn` abbreviates `((openedNewCodes DtD L).family.code (Sum.inl false)).H`. -/
scoped notation "HLn" => ((openedNewCodes DtD L).family.code (Sum.inl false)).H

set_option hygiene false in
open scoped «DtD» in
/-- `HRn` abbreviates `((openedNewCodes DtD L).family.code (Sum.inl true)).H`. -/
scoped notation "HRn" => ((openedNewCodes DtD L).family.code (Sum.inl true)).H

end SymPlGH.Notation.HLn_HRn

namespace SymPlGH.Notation.HJn

set_option hygiene false in
open scoped «DtD» in
/-- `HJn j` abbreviates a term built from `openedNewCodes`. -/
scoped notation "HJn" j:max => ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp j))).H

end SymPlGH.Notation.HJn

namespace SymPlGH.Notation.PassFN

set_option hygiene false in
open scoped «DtD» in
/-- `PassFN j t` abbreviates a term built from `pairFirstCarrier`. -/
scoped notation "PassFN" j:max t:max =>
  (pairFirstCarrier (2 ^ s) (openedNewCodes DtD L).V' (openedNewCodes DtD L).W' j).pass t

end SymPlGH.Notation.PassFN

namespace SymPlGH.Notation.PassN

set_option hygiene false in
open scoped «DtD» in
/-- `PassN j t` abbreviates a term built from `frobPairCarrier`. -/
scoped notation "PassN" j:max t:max =>
  (frobPairCarrier (2 ^ s) (openedNewCodes DtD L).V' (openedNewCodes DtD L).W' j).pass t

end SymPlGH.Notation.PassN

namespace SymPlGH.Notation.WRc

set_option hygiene false in
open scoped Matrix «HA» «PassN» in
/-- `WRc a pL pR h` abbreviates a term built from `carriedFibre`. -/
scoped notation "WRc" a:max pL:max pR:max h:max =>
  ((carriedFibre (PassN a (Sum.inl false)) (fun g => (placeSlice (HA false a) g)ᴴ) pL *
      carriedFibre (PassN a (Sum.inl true)) (fun g => (placeSlice (HA true a) g)ᴴ) pR *
      carriedFibre (PassN a (Sum.inr (RNatSort.comp a))) (fun g => (placeSlice (J.ρ a) g)ᴴ) h).trace /
    (cell.hostDB : ℂ))

end SymPlGH.Notation.WRc

namespace SymPlGH.Notation.EX

set_option hygiene false in
/-- `EX` abbreviates `X.extendedReadersOfOpened J hmem hright`. -/
scoped notation "EX" => X.extendedReadersOfOpened J hmem hright

end SymPlGH.Notation.EX

namespace SymPlGH.Notation.ZA

set_option hygiene false in
open scoped «DtD» in
/-- `ZA j` abbreviates a term built from `ResolvedChargedData.centreHostAction`. -/
scoped notation "ZA" j:max => ResolvedChargedData.centreHostAction DtD L (A C hs finite roots pair S cell L) j

end SymPlGH.Notation.ZA

namespace SymPlGH.Notation.PWc

set_option hygiene false in
/-- `PWc j` abbreviates a term built from `WordIdx`. -/
scoped notation "PWc" j:max => WordIdx (fun _ : Fin (Charged.dLetters (2 ^ s)) => q) (chargedPair (2 ^ s) j)

end SymPlGH.Notation.PWc

namespace SymPlGH.Notation.WLC_DhN_etc

set_option hygiene false in
open scoped «DtD» in
/-- `A1 j t` abbreviates a term built from `Charged.keptSel`. -/
scoped notation "A1" j:max t:max => Charged.keptSel (2 ^ s) (DtD t).passV (DtD t).passW
  (Charged.chargeOf (2 ^ s) (Charged.dletter (2 ^ s) (decide (j = 1))
    (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1))))) (Charged.isKeptD_pairDeg (2 ^ s) _)

set_option hygiene false in
open scoped «PassFN» in
/-- `DhN j hL hR` abbreviates a term built from `passageBlock`. -/
scoped notation "DhN" j:max hL:max hR:max =>
  (passageBlock (PassFN j (Sum.inl false)) (copiedPt S false) hL *
    passageBlock (PassFN j (Sum.inl true)) (copiedPt S true) hR)

set_option hygiene false in
/-- `WLC` abbreviates `WL C hs finite roots pair S cell L`. -/
scoped notation "WLC" => WL C hs finite roots pair S cell L

end SymPlGH.Notation.WLC_DhN_etc

namespace SymPlGH.Notation.QJ_2

set_option hygiene false in
open scoped «ActC» «DtD» in
/-- `QJ a h` abbreviates `placeSlice (openedPointAction DtD L ActC a) h`. -/
scoped notation "QJ" a:max h:max => placeSlice (openedPointAction DtD L ActC a) h

end SymPlGH.Notation.QJ_2

namespace SymPlGH.Notation.HZn

set_option hygiene false in
open scoped «DtD» in
/-- `HZn` abbreviates a term built from `openedNewCodes`. -/
scoped notation "HZn" => ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H

end SymPlGH.Notation.HZn

namespace SymPlGH.Notation.JDc

set_option hygiene false in
/-- `JDc` abbreviates `(jCutDataEvery C hs finite roots pair S cell)`. -/
scoped notation "JDc" => (jCutDataEvery C hs finite roots pair S cell)

end SymPlGH.Notation.JDc

namespace SymPlGH.Notation.MDc_MRc_etc

set_option hygiene false in
open scoped «JDc» in
/-- `MDc a` abbreviates a term built from `crossApp`. -/
scoped notation "MDc" a:max => (crossApp% (@RNatCell.cellJZCutPushD)
    q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
    (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
    (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
    ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a))

set_option hygiene false in
open scoped «JDc» in
/-- `MRc a` abbreviates a term built from `crossApp`. -/
scoped notation "MRc" a:max => (crossApp% (@RNatCell.cellJZCutPushRD)
    q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
    (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
    (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
    ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a))

end SymPlGH.Notation.MDc_MRc_etc

namespace SymPlGH.Notation.ZC_ηC

set_option hygiene false in
/-- `ZC` abbreviates `(RNatCell.zWordCode cell).codeR.H`. -/
scoped notation "ZC" => (RNatCell.zWordCode cell).codeR.H

end SymPlGH.Notation.ZC_ηC

namespace SymPlGH.Notation.MDc_MRc_etc

set_option hygiene false in
open scoped Matrix «HJn» ZC_ηC in
/-- `fC a` abbreviates `(typed% (Matrix (HJn a) (ZC) ℂ) ((MDc a)ᴴ))`. -/
scoped notation "fC" a:max => (typed% (Matrix (HJn a) (ZC) ℂ) ((MDc a)ᴴ))

set_option hygiene false in
open scoped Matrix «HJn» ZC_ηC in
/-- `gC a` abbreviates `(typed% (Matrix (HJn a) (ZC) ℂ) ((MRc a)ᴴ))`. -/
scoped notation "gC" a:max => (typed% (Matrix (HJn a) (ZC) ℂ) ((MRc a)ᴴ))

set_option hygiene false in
/-- `rC` abbreviates a term built from `RNatCell.passWc`. -/
scoped notation "rC" => (RNatCell.passWc cell (RNatCell.zWordCode cell) (RNatCell.centreLetterPasses cell)
  (Charged.KeptGrade.last (2 ^ s)))

end SymPlGH.Notation.MDc_MRc_etc

namespace SymPlGH.Notation.ZC_ηC

set_option hygiene false in
/-- `ηC` abbreviates `(RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell))`. -/
scoped notation "ηC" => (RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell))

end SymPlGH.Notation.ZC_ηC

namespace SymPlGH.Notation.SCc_BaseC_etc

set_option hygiene false in
/-- `SCc` abbreviates a term built from `RNatCell.cellSorts`. -/
scoped notation "SCc" => (RNatCell.cellSorts cell cell.gradeLetterDataOld cell.centreLetterDataOld
  (jCutCompEvery hJ C hs finite roots pair S cell))

set_option hygiene false in
/-- `BaseC` abbreviates a term built from `cellCodes`. -/
scoped notation "BaseC" => (cellCodes cell (RNatCell.sortsLeft cell (two_lt_two_pow hs) SCc))

set_option hygiene false in
/-- `DtD` abbreviates a term built from `cellCodes`. -/
scoped notation "DtD" => (cellCodes cell (RNatCell.sortsLeftD cell (two_lt_two_pow hs) SCc
  (hD C hs finite roots pair S cell).1 (hD C hs finite roots pair S cell).2.1))

set_option hygiene false in
/-- `VJc kc Dd` abbreviates a term built from `RNatCell.diagV`. -/
scoped notation "VJc" kc:max Dd:max => (RNatCell.diagV cell (two_lt_two_pow hs) SCc kc Dd (.comp j))

end SymPlGH.Notation.SCc_BaseC_etc

namespace SymPlGH.Notation.HWc_cSc

set_option hygiene false in
/-- `HWc` abbreviates `(hwD C hs finite roots pair S cell)`. -/
scoped notation "HWc" => (hwD C hs finite roots pair S cell)

set_option hygiene false in
/-- `cSc` abbreviates `(RNatCell.jCutScale (hJ C hs finite roots pair S cell))`. -/
scoped notation "cSc" => (RNatCell.jCutScale (hJ C hs finite roots pair S cell))

end SymPlGH.Notation.HWc_cSc

namespace SymPlGH.Notation.CJ

set_option hygiene false in
open scoped Matrix «PassN» QJ_2 in
/-- `CJ j h` abbreviates a term built from `carriedFibre`. -/
scoped notation "CJ" j:max h:max => carriedFibre (PassN j (Sum.inr (RNatSort.comp j))) (fun g => (QJ j g)ᴴ) h

end SymPlGH.Notation.CJ

namespace SymPlGH.Notation.KZ

set_option hygiene false in
/-- `KZ` abbreviates `(openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)`. -/
scoped notation "KZ" => (openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)

end SymPlGH.Notation.KZ

namespace SymPlGH.Notation.KZs

set_option hygiene false in
open scoped «DtD» in
/-- `KZs` abbreviates a term built from `openedNewCodes`. -/
scoped notation "KZs" => ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre))

end SymPlGH.Notation.KZs

namespace SymPlGH.Notation.FH_2

set_option hygiene false in
open scoped Kronecker in
/-- `FH j` abbreviates a term built from `RNatCell.cellHeadPin`. -/
scoped notation "FH" j:max => (RNatCell.cellHeadPin cell j (cellPairPt S) ⊗ₖ
  (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))

end SymPlGH.Notation.FH_2

namespace SymPlGH.Notation.MDc

set_option hygiene false in
open scoped «JDc» in
/-- `MDc a` abbreviates a term built from `RNatCell.cellJZCutPushD`. -/
scoped notation "MDc" a:max => (RNatCell.cellJZCutPushD cell (JDc).Dm (JDc).n (JDc).h (JDc).hs (JDc).hE
  (k := (cellsJWholeDiag C hs finite roots pair S cell).1 a)
  (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a)))

end SymPlGH.Notation.MDc

namespace SymPlGH.Notation.ZAc

set_option hygiene false in
open scoped «DtD» in
/-- `ZAc j` abbreviates a term built from `ResolvedChargedData.centreHostAction`. -/
scoped notation "ZAc" j:max =>
  ResolvedChargedData.centreHostAction DtD L (cellsJCentreAct C hs finite roots pair S cell L) j

end SymPlGH.Notation.ZAc

namespace SymPlGH.Notation.MDk

set_option hygiene false in
open scoped «DtD» «MDc» in
/-- `MDk a` abbreviates a term built from `kcast`. -/
scoped notation "MDk" a:max => (kcast% (MDc a) : Matrix ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H
  ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp a))).H ℂ)

end SymPlGH.Notation.MDk

namespace SymPlGH.Notation.BaseC_VJc

set_option hygiene false in
open scoped «SCc» in
/-- `BaseC` abbreviates a term built from `cellCodes`. -/
scoped notation "BaseC" => (cellCodes cell (RNatCell.sortsLeft cell (two_lt_two_pow hs) SCc))

set_option hygiene false in
open scoped «SCc» in
/-- `VJc kc Dd` abbreviates a term built from `RNatCell.diagV`. -/
scoped notation "VJc" kc:max Dd:max => (RNatCell.diagV cell (two_lt_two_pow hs) SCc kc Dd (.comp j))

end SymPlGH.Notation.BaseC_VJc
