module

public import Mathlib
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
public import Batteries.Tactic.Alias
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
# Shared notations of `SymPlGH/Evaluation/Odd/Record/CellJ`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/CellJ` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where
it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.Shc

set_option hygiene false in
/-- `Shc` abbreviates a term built from `pairPreCell`. -/
scoped notation "Shc" => (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores

end SymPlGH.Evaluation.Odd.Record.Notation.Shc

namespace SymPlGH.Evaluation.Odd.Record.Notation.actc

set_option hygiene false in
/-- `actc` abbreviates a term built from `cellOpenedAct`. -/
scoped notation "actc" => cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

end SymPlGH.Evaluation.Odd.Record.Notation.actc

namespace SymPlGH.Evaluation.Odd.Record.Notation.ExtC

set_option hygiene false in
/-- `ExtC` abbreviates a term built from `cellExt`. -/
scoped notation "ExtC" => cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw

end SymPlGH.Evaluation.Odd.Record.Notation.ExtC

namespace SymPlGH.Evaluation.Odd.Record.Notation.PJ

set_option hygiene false in
/-- `PJ` abbreviates a term built from `cellPadJ`. -/
scoped notation "PJ" => cellPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw

end SymPlGH.Evaluation.Odd.Record.Notation.PJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.EDagC

set_option hygiene false in
open scoped «Shc» «actc» in
/-- `EDagC` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "EDagC" => ReadWords.dagger (ReadWords.extRead (actc) (Shc).read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))

end SymPlGH.Evaluation.Odd.Record.Notation.EDagC

namespace SymPlGH.Evaluation.Odd.Record.Notation.Co

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «ExtC» in
/-- `Co` abbreviates `(ExtC).Q.obj ⊗ (ExtC).P.obj`. -/
scoped notation "Co" => (ExtC).Q.obj ⊗ (ExtC).P.obj

end SymPlGH.Evaluation.Odd.Record.Notation.Co

namespace SymPlGH.Evaluation.Odd.Record.Notation.UF

set_option hygiene false in
/-- `UF` abbreviates a term built from `cellLiftUFalse`. -/
scoped notation "UF" => cellLiftUFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.UF

namespace SymPlGH.Evaluation.Odd.Record.Notation.UT

set_option hygiene false in
/-- `UT` abbreviates a term built from `cellLiftUTrue`. -/
scoped notation "UT" => cellLiftUTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.UT

namespace SymPlGH.Evaluation.Odd.Record.Notation.Φτ

set_option hygiene false in
/-- `Φτ` abbreviates a term built from `cellΦτ`. -/
scoped notation "Φτ" => cellΦτ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw

end SymPlGH.Evaluation.Odd.Record.Notation.Φτ

namespace SymPlGH.Evaluation.Odd.Record.Notation.Φi

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «PJ» «UF» «UT» «Φτ» in
/-- `Φi` abbreviates a term built from `UT`. -/
scoped notation "Φi" => (((UT) ≫ ((PJ true).Xo ◁ (ρ_ (PJ true).Xo).hom)) ⊗ₘ
    ((UF) ≫ ((PJ false).Xo ◁ (ρ_ (PJ false).Xo).hom))) ≫
  SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (twist (PJ true).Xo (PJ false).Xo (Φτ))

end SymPlGH.Evaluation.Odd.Record.Notation.Φi

namespace SymPlGH.Evaluation.Odd.Record.Notation.QCn

set_option hygiene false in
open scoped «PJ» in
/-- `QCn` abbreviates `Detectors.PaddingPresentations.tensor (PJ true) (PJ false)`. -/
scoped notation "QCn" => Detectors.PaddingPresentations.tensor (PJ true) (PJ false)

end SymPlGH.Evaluation.Odd.Record.Notation.QCn

namespace SymPlGH.Evaluation.Odd.Record.Notation.LamC

set_option hygiene false in
/-- `LamC` abbreviates a term built from `cellLambda`. -/
scoped notation "LamC" => cellLambda M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.LamC

namespace SymPlGH.Evaluation.Odd.Record.Notation.LPt

set_option hygiene false in
/-- `LPt` abbreviates a term built from `cellLiftPres_true`. -/
scoped notation "LPt" => cellLiftPres_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.LPt

namespace SymPlGH.Evaluation.Odd.Record.Notation.LPf

set_option hygiene false in
/-- `LPf` abbreviates a term built from `cellLiftPres_false`. -/
scoped notation "LPf" => cellLiftPres_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.LPf

namespace SymPlGH.Evaluation.Odd.Record.Notation.LPn

set_option hygiene false in
open scoped «LPf» «LPt» in
/-- `LPn` abbreviates `Detectors.PaddingPresentations.tensor (LPt) (LPf)`. -/
scoped notation "LPn" => Detectors.PaddingPresentations.tensor (LPt) (LPf)

end SymPlGH.Evaluation.Odd.Record.Notation.LPn

namespace SymPlGH.Evaluation.Odd.Record.Notation.Rg

set_option hygiene false in
/-- `Rg` abbreviates a term built from `cJRange`. -/
scoped notation "Rg" => cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
  hw h_vv lxfer hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.Rg

namespace SymPlGH.Evaluation.Odd.Record.Notation.JMul

set_option hygiene false in
/-- `JMul` abbreviates a term built from `cJMul`. -/
scoped notation "JMul" => cJMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
  hw h_vv lxfer hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.JMul

namespace SymPlGH.Evaluation.Odd.Record.Notation.JUnit

set_option hygiene false in
/-- `JUnit` abbreviates a term built from `cJUnit`. -/
scoped notation "JUnit" => cJUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.JUnit

namespace SymPlGH.Evaluation.Odd.Record.Notation.Law

set_option hygiene false in
/-- `Law` abbreviates a term built from `cellVacLift_anchorLaw`. -/
scoped notation "Law" => cellVacLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.Law

namespace SymPlGH.Evaluation.Odd.Record.Notation.VPf

set_option hygiene false in
/-- `VPf` abbreviates a term built from `cellVacPres_false`. -/
scoped notation "VPf" => cellVacPres_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.VPf

namespace SymPlGH.Evaluation.Odd.Record.Notation.VPt

set_option hygiene false in
/-- `VPt` abbreviates a term built from `cellVacPres_true`. -/
scoped notation "VPt" => cellVacPres_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.VPt

namespace SymPlGH.Evaluation.Odd.Record.Notation.VFam

set_option hygiene false in
open scoped «Law» in
/-- `VFam` abbreviates a term built from `cellLastFamily`. -/
scoped notation "VFam" => cellLastFamily M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀
  r₀ hr₀ hw (Law)

end SymPlGH.Evaluation.Odd.Record.Notation.VFam

namespace SymPlGH.Evaluation.Odd.Record.Notation.adjC

set_option hygiene false in
/-- `adjC` abbreviates `SymPlGH.Evaluation.Frames.Coord.dagger.adjoint`. -/
scoped notation "adjC" => SymPlGH.Evaluation.Frames.Coord.dagger.adjoint

end SymPlGH.Evaluation.Odd.Record.Notation.adjC

namespace SymPlGH.Evaluation.Odd.Record.Notation.uT

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «PJ» in
/-- `uT` abbreviates a term built from `cellVacUTrue`. -/
scoped notation "uT" => cellVacUTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀
  hr₀ hw ≫ (ρ_ (PJ true).Xo).hom

end SymPlGH.Evaluation.Odd.Record.Notation.uT

namespace SymPlGH.Evaluation.Odd.Record.Notation.uF

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «PJ» in
/-- `uF` abbreviates a term built from `cellVacUFalse`. -/
scoped notation "uF" => cellVacUFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw ≫ (ρ_ (PJ false).Xo).hom

end SymPlGH.Evaluation.Odd.Record.Notation.uF

namespace SymPlGH.Evaluation.Odd.Record.Notation.RR

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «PJ» «adjC» in
/-- `RR x y u` abbreviates a term built from `u`. -/
scoped notation "RR" x:max y:max u:max => ((u) ▷ (PJ y).Xo) ≫ (Fine.FineCut.coordExch (d := d.conjMirror) x y) ≫
  ((PJ y).Xo ◁ adjC (u))

end SymPlGH.Evaluation.Odd.Record.Notation.RR

namespace SymPlGH.Evaluation.Odd.Record.Notation.ΦL

set_option hygiene false in
open scoped «RR» «uF» «uT» in
/-- `ΦL` abbreviates a term built from `cellLambdaΦ`. -/
scoped notation "ΦL" => cellLambdaΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw (RR true true (uT)) (RR true false (uT)) (RR false true (uF)) (RR false false (uF))

end SymPlGH.Evaluation.Odd.Record.Notation.ΦL

namespace SymPlGH.Evaluation.Odd.Record.Notation.InclY

set_option hygiene false in
/-- `InclY` abbreviates a term built from `cellJIncl`. -/
scoped notation "InclY" => cellJIncl Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.InclY

namespace SymPlGH.Evaluation.Odd.Record.Notation.InclIso

set_option hygiene false in
/-- `InclIso` abbreviates a term built from `cellJIncl_iso`. -/
scoped notation "InclIso" => cellJIncl_iso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.InclIso

namespace SymPlGH.Evaluation.Odd.Record.Notation.InclAct

set_option hygiene false in
/-- `InclAct` abbreviates a term built from `cellJIncl_actual`. -/
scoped notation "InclAct" => cellJIncl_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.InclAct

namespace SymPlGH.Evaluation.Odd.Record.Notation.HCY

set_option hygiene false in
/-- `HCY` abbreviates a term built from `Y.cellCodeFamily`. -/
scoped notation "HCY" => (((Y.cellCodeFamily).compresses_letter (.inr true)).cable
  ((Y.cellCodeFamily).compresses_letter (.inr false)))

end SymPlGH.Evaluation.Odd.Record.Notation.HCY

namespace SymPlGH.Evaluation.Odd.Record.Notation.JPassY

set_option hygiene false in
/-- `JPassY` abbreviates a term built from `cellJPass`. -/
scoped notation "JPassY" => cellJPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.JPassY

namespace SymPlGH.Evaluation.Odd.Record.Notation.ReadsY

set_option hygiene false in
/-- `ReadsY Dm Dw Dc` abbreviates a term built from `CellEndCutReadsOf`. -/
scoped notation "ReadsY" Dm:max Dw:max Dc:max => CellEndCutReadsOf Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.jFineCut Dm Dw Dc

end SymPlGH.Evaluation.Odd.Record.Notation.ReadsY

namespace SymPlGH.Evaluation.Odd.Record.Notation.UReal_cellJ

set_option hygiene false in
/-- `UReal` abbreviates a term built from `cellUnitReal`. -/
scoped notation "UReal" => cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.UReal_cellJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.Real_cellJ

set_option hygiene false in
open scoped UReal_cellJ in
/-- `Real` abbreviates `fun k => ((UReal) k).toReal`. -/
scoped notation "Real" => fun k => ((UReal) k).toReal

end SymPlGH.Evaluation.Odd.Record.Notation.Real_cellJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.Retr

set_option hygiene false in
open scoped UReal_cellJ in
/-- `Retr` abbreviates `fun k => ((UReal) k).retract`. -/
scoped notation "Retr" => fun k => ((UReal) k).retract

end SymPlGH.Evaluation.Odd.Record.Notation.Retr

namespace SymPlGH.Evaluation.Odd.Record.Notation.URet

set_option hygiene false in
open scoped UReal_cellJ in
/-- `URet` abbreviates `fun k => ((UReal) k).unit_retract`. -/
scoped notation "URet" => fun k => ((UReal) k).unit_retract

end SymPlGH.Evaluation.Odd.Record.Notation.URet

namespace SymPlGH.Evaluation.Odd.Record.Notation.Hut_cellJ

set_option hygiene false in
/-- `Hut` abbreviates a term built from `cellHut`. -/
scoped notation "Hut" => cellHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw

end SymPlGH.Evaluation.Odd.Record.Notation.Hut_cellJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.PLift

set_option hygiene false in
/-- `PLift` abbreviates a term built from `cellPDDLift`. -/
scoped notation "PLift" => cellPDDLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.PLift

namespace SymPlGH.Evaluation.Odd.Record.Notation.PFam

set_option hygiene false in
open scoped «ExtC» Hut_cellJ «PLift» Real_cellJ «Retr» «URet» in
/-- `PFam` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "PFam" => Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Retr) (PLift)
  (URet) (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  (Hut) (cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer)

end SymPlGH.Evaluation.Odd.Record.Notation.PFam

namespace SymPlGH.Evaluation.Odd.Record.Notation.CrossE

set_option hygiene false in
/-- `CrossE` abbreviates a term built from `cellLastCross`. -/
scoped notation "CrossE" => cellLastCross M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.CrossE

namespace SymPlGH.Evaluation.Odd.Record.Notation.muC

set_option hygiene false in
open scoped «CrossE» «ExtC» in
/-- `muC` abbreviates `Fine.twistedMul (ExtC).Q (ExtC).P (CrossE)`. -/
scoped notation "muC" => Fine.twistedMul (ExtC).Q (ExtC).P (CrossE)

end SymPlGH.Evaluation.Odd.Record.Notation.muC

namespace SymPlGH.Evaluation.Odd.Record.Notation.etaC

set_option hygiene false in
open scoped «ExtC» in
/-- `etaC` abbreviates `Fine.twistedUnit (ExtC).Q (ExtC).P`. -/
scoped notation "etaC" => Fine.twistedUnit (ExtC).Q (ExtC).P

end SymPlGH.Evaluation.Odd.Record.Notation.etaC

namespace SymPlGH.Evaluation.Odd.Record.Notation.Incl_cellJ

set_option hygiene false in
/-- `Incl` abbreviates a term built from `cellJIncl`. -/
scoped notation "Incl" => cellJIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.Incl_cellJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.Symm

set_option hygiene false in
/-- `Symm` abbreviates a term built from `cellLastLiftSymm`. -/
scoped notation "Symm" => cellLastLiftSymm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.Symm

namespace SymPlGH.Evaluation.Odd.Record.Notation.Pre

set_option hygiene false in
/-- `Pre` abbreviates `pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀`. -/
scoped notation "Pre" => pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀

end SymPlGH.Evaluation.Odd.Record.Notation.Pre

namespace SymPlGH.Evaluation.Odd.Record.Notation.LetM

set_option hygiene false in
/-- `LetM` abbreviates a term built from `cellPadLetM`. -/
scoped notation "LetM" => cellPadLetM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀

end SymPlGH.Evaluation.Odd.Record.Notation.LetM

namespace SymPlGH.Evaluation.Odd.Record.Notation.LetH

set_option hygiene false in
/-- `LetH` abbreviates a term built from `cellPadLetH`. -/
scoped notation "LetH" => cellPadLetH M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀

end SymPlGH.Evaluation.Odd.Record.Notation.LetH

namespace SymPlGH.Evaluation.Odd.Record.Notation.XoC

set_option hygiene false in
/-- `XoC` abbreviates a term built from `cellPadXo`. -/
scoped notation "XoC" => cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.XoC

namespace SymPlGH.Evaluation.Odd.Record.Notation.PX

set_option hygiene false in
/-- `PX` abbreviates a term built from `cellPadX`. -/
scoped notation "PX" => cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw

end SymPlGH.Evaluation.Odd.Record.Notation.PX

namespace SymPlGH.Evaluation.Odd.Record.Notation.QC

set_option hygiene false in
open scoped «PJ» in
/-- `QC` abbreviates `Detectors.PaddingPresentations.tensor (PJ true) (PJ false)`. -/
scoped notation "QC" => Detectors.PaddingPresentations.tensor (PJ true) (PJ false)

end SymPlGH.Evaluation.Odd.Record.Notation.QC

namespace SymPlGH.Evaluation.Odd.Record.Notation.UPr

set_option hygiene false in
open scoped «PJ» «Shc» «actc» in
/-- `UPr b` abbreviates a term built from `Detectors.PaddingPresentations.unit`. -/
scoped notation "UPr" b:max => Detectors.PaddingPresentations.unit (κ := BimCat.wordCoordReading
  (ReadWords.extRead (actc) (Shc).read)) (PJ b).left_cancel (PJ b).right_cancel

end SymPlGH.Evaluation.Odd.Record.Notation.UPr

namespace SymPlGH.Evaluation.Odd.Record.Notation.Ev

set_option hygiene false in
/-- `Ev` abbreviates a term built from `cellJVacE`. -/
scoped notation "Ev" => cellJVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.Ev

namespace SymPlGH.Evaluation.Odd.Record.Notation.EtaΦ

set_option hygiene false in
/-- `EtaΦ` abbreviates a term built from `cellJEtaΦ`. -/
scoped notation "EtaΦ" => cellJEtaΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.EtaΦ

namespace SymPlGH.Evaluation.Odd.Record.Notation.MulΦ

set_option hygiene false in
/-- `MulΦ` abbreviates a term built from `cellHostMulΦ`. -/
scoped notation "MulΦ" => cellHostMulΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.MulΦ

namespace SymPlGH.Evaluation.Odd.Record.Notation.τc

set_option hygiene false in
/-- `τc x y` abbreviates `Fine.FineCut.coordExch (d := d.conjMirror) x y`. -/
scoped notation "τc" x:max y:max => Fine.FineCut.coordExch (d := d.conjMirror) x y

end SymPlGH.Evaluation.Odd.Record.Notation.τc

namespace SymPlGH.Evaluation.Odd.Record.Notation.Lifts_cellJ

set_option hygiene false in
/-- `Lifts` abbreviates a term built from `cellVacLift`. -/
scoped notation "Lifts" => cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.Lifts_cellJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.Fix_cellJ

set_option hygiene false in
/-- `Fix` abbreviates a term built from `cellLastLift_fix`. -/
scoped notation "Fix" => cellLastLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.Fix_cellJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.Vac

set_option hygiene false in
/-- `Vac` abbreviates a term built from `cellLastVacuum`. -/
scoped notation "Vac" => cellLastVacuum M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.Vac

namespace SymPlGH.Evaluation.Odd.Record.Notation.IncC

set_option hygiene false in
/-- `IncC` abbreviates a term built from `cellLastιC`. -/
scoped notation "IncC" => cellLastιC M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.IncC

namespace SymPlGH.Evaluation.Odd.Record.Notation.HostN

set_option hygiene false in
open scoped «Law» «Symm» in
/-- `HostN` abbreviates a term built from `cellLastHostN`. -/
scoped notation "HostN" => cellLastHostN M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀
  r₀ hr₀ hw (Law) (Symm)

end SymPlGH.Evaluation.Odd.Record.Notation.HostN

namespace SymPlGH.Evaluation.Odd.Record.Notation.HostR

set_option hygiene false in
open scoped «Law» «Symm» in
/-- `HostR` abbreviates a term built from `cellHostRange`. -/
scoped notation "HostR" => cellHostRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw (Law) (Symm)

end SymPlGH.Evaluation.Odd.Record.Notation.HostR

namespace SymPlGH.Evaluation.Odd.Record.Notation.dBc

set_option hygiene false in
/-- `dBc` abbreviates a term built from `cellJdB`. -/
scoped notation "dBc" => cellJdB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
  hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.dBc

namespace SymPlGH.Evaluation.Odd.Record.Notation.Hh

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory Lifts_cellJ in
/-- `Hh` abbreviates `((Lifts) true).range ⊗ ((Lifts) false).range`. -/
scoped notation "Hh" => ((Lifts) true).range ⊗ ((Lifts) false).range

end SymPlGH.Evaluation.Odd.Record.Notation.Hh

namespace SymPlGH.Evaluation.Odd.Record.Notation.VQ

set_option hygiene false in
open scoped «VPf» «VPt» in
/-- `VQ` abbreviates `Detectors.PaddingPresentations.tensor (VPt) (VPf)`. -/
scoped notation "VQ" => Detectors.PaddingPresentations.tensor (VPt) (VPf)

end SymPlGH.Evaluation.Odd.Record.Notation.VQ

namespace SymPlGH.Evaluation.Odd.Record.Notation.PMul

set_option hygiene false in
open scoped «ExtC» in
/-- `PMul b` abbreviates `((ExtC).side b).probe.mul`. -/
scoped notation "PMul" b:max => ((ExtC).side b).probe.mul

end SymPlGH.Evaluation.Odd.Record.Notation.PMul

namespace SymPlGH.Evaluation.Odd.Record.Notation.PUn

set_option hygiene false in
open scoped «ExtC» in
/-- `PUn b` abbreviates `((ExtC).side b).probe.unit`. -/
scoped notation "PUn" b:max => ((ExtC).side b).probe.unit

end SymPlGH.Evaluation.Odd.Record.Notation.PUn

namespace SymPlGH.Evaluation.Odd.Record.Notation.Strand

set_option hygiene false in
open scoped «ExtC» Fix_cellJ Hut_cellJ «Law» Lifts_cellJ Real_cellJ «Retr» «URet» in
/-- `Strand p` abbreviates a term built from `Detectors.Alpha.liftStrand`. -/
scoped notation "Strand" p:max => Detectors.Alpha.liftStrand (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Retr)
  (Lifts) (URet) (Fix) (Hut) (Law) p

end SymPlGH.Evaluation.Odd.Record.Notation.Strand

namespace SymPlGH.Evaluation.Odd.Record.Notation.kV

set_option hygiene false in
/-- `kV` abbreviates `cellJk M d`. -/
scoped notation "kV" => cellJk M d

end SymPlGH.Evaluation.Odd.Record.Notation.kV

namespace SymPlGH.Evaluation.Odd.Record.Notation.kV'

set_option hygiene false in
/-- `kV'` abbreviates a term built from `RangeClosure.k'`. -/
scoped notation "kV'" => RangeClosure.k' (((cellVacScale M d true : ℕ) : ℝ))⁻¹ *
  RangeClosure.k' (((cellVacScale M d false : ℕ) : ℝ))⁻¹

end SymPlGH.Evaluation.Odd.Record.Notation.kV'

namespace SymPlGH.Evaluation.Odd.Record.Notation.NatC

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «EDagC» «IncC» Lifts_cellJ «Strand» in
/-- `NatC` abbreviates a term built from `Lifts`. -/
scoped notation "NatC" => (((Lifts) false).range ◁ (IncC) true) ≫
  ((Strand false).pass (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)))).hom ≫
  ((EDagC).adjoint ((IncC) true) ▷ ((Lifts) false).range)

end SymPlGH.Evaluation.Odd.Record.Notation.NatC

namespace SymPlGH.Evaluation.Odd.Record.Notation.MulX

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory Matrix «PX» «XoC» «adjC» in
/-- `MulX b` abbreviates a term built from `PX`. -/
scoped notation "MulX" b:max => ((PX b ⊗ₘ PX b) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := XoC b ⊗ XoC b)
  (Y := XoC b) (coordinateCopy (C := (XoC b).ι))ᴴ ≫ adjC (PX b))

end SymPlGH.Evaluation.Odd.Record.Notation.MulX

namespace SymPlGH.Evaluation.Odd.Record.Notation.UnX

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «PX» «UPr» «XoC» «adjC» in
/-- `UnX b` abbreviates a term built from `UPr`. -/
scoped notation "UnX" b:max => (𝟙 (UPr b).Xo ≫ SymPlGH.Evaluation.Frames.Coord.ofMat
  (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := XoC b) (onesCol (XoC b).ι) ≫ adjC (PX b))

end SymPlGH.Evaluation.Odd.Record.Notation.UnX

namespace SymPlGH.Evaluation.Odd.Record.Notation.VIΦ

set_option hygiene false in
/-- `VIΦ` abbreviates a term built from `cellJVacInclΦ`. -/
scoped notation "VIΦ" => cellJVacInclΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.VIΦ

namespace SymPlGH.Evaluation.Odd.Record.Notation.RR_2

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «PJ» «adjC» «τc» in
/-- `RR x y u` abbreviates `((u) ▷ (PJ y).Xo) ≫ (τc x y) ≫ ((PJ y).Xo ◁ adjC (u))`. -/
scoped notation "RR" x:max y:max u:max => ((u) ▷ (PJ y).Xo) ≫ (τc x y) ≫ ((PJ y).Xo ◁ adjC (u))

end SymPlGH.Evaluation.Odd.Record.Notation.RR_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.uV

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «uF» «uT» in
/-- `uV` abbreviates `(uT) ⊗ₘ (uF)`. -/
scoped notation "uV" => (uT) ⊗ₘ (uF)

end SymPlGH.Evaluation.Odd.Record.Notation.uV

namespace SymPlGH.Evaluation.Odd.Record.Notation.EV

set_option hygiene false in
open scoped CategoryTheory «adjC» «uV» in
/-- `EV` abbreviates `adjC (uV) ≫ (uV)`. -/
scoped notation "EV" => adjC (uV) ≫ (uV)

end SymPlGH.Evaluation.Odd.Record.Notation.EV

namespace SymPlGH.Evaluation.Odd.Record.Notation.MXV

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «EV» «MulX» «PJ» «τc» in
/-- `MXV` abbreviates a term built from `EV`. -/
scoped notation "MXV" => (((EV) ⊗ₘ (EV)) ≫ (Fine.twist (PJ true).Xo (PJ false).Xo (τc false true) ≫
  ((MulX true) ⊗ₘ (MulX false))) ≫ (EV))

end SymPlGH.Evaluation.Odd.Record.Notation.MXV

namespace SymPlGH.Evaluation.Odd.Record.Notation.SXV

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «EV» in
/-- `SXV` abbreviates a term built from `EV`. -/
scoped notation "SXV" => (((EV) ⊗ₘ (EV)) ≫ Fine.FineCut.coordHostCable (d := d.conjMirror) ≫ ((EV) ⊗ₘ (EV)))

end SymPlGH.Evaluation.Odd.Record.Notation.SXV

namespace SymPlGH.Evaluation.Odd.Record.Notation.ΦMV

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «MulX» RR_2 «VPf» «VPt» «adjC» «kV» «uF» «uT» in
/-- `ΦMV` abbreviates a term built from `kV`. -/
scoped notation "ΦMV" => ((kV) • (Fine.twist (VPt).Xo (VPf).Xo (((VPf).Xo ◁ (uT)) ≫ (RR false true (uF)) ≫
  (adjC (uT) ▷ (VPf).Xo)) ≫ ((((uT) ⊗ₘ (uT)) ≫ (MulX true) ≫ adjC (uT)) ⊗ₘ
    (((uF) ⊗ₘ (uF)) ≫ (MulX false) ≫ adjC (uF)))))

end SymPlGH.Evaluation.Odd.Record.Notation.ΦMV

namespace SymPlGH.Evaluation.Odd.Record.Notation.ΦUV

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «UPr» «UnX» «adjC» «kV'» «uF» «uT» in
/-- `ΦUV` abbreviates a term built from `kV'`. -/
scoped notation "ΦUV" => ((kV') • ((λ_ (UPr true).Xo).inv ≫ (((UnX true) ≫ adjC (uT)) ⊗ₘ ((UnX false) ≫ adjC (uF)))))

end SymPlGH.Evaluation.Odd.Record.Notation.ΦUV

namespace SymPlGH.Evaluation.Odd.Record.Notation.ΦSV

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory RR_2 «VIΦ» «VQ» «adjC» «uF» «uT» in
/-- `ΦSV` abbreviates a term built from `VQ`. -/
scoped notation "ΦSV" => (((VQ).Xo ◁ (VIΦ)) ≫ passTensorLeftCoord (passCableCoord (RR true true (uT))
  (RR true false (uT))) (passCableCoord (RR false true (uF)) (RR false false (uF))) ≫ (adjC (VIΦ) ▷ (VQ).Xo))

end SymPlGH.Evaluation.Odd.Record.Notation.ΦSV

namespace SymPlGH.Evaluation.Odd.Record.Notation.VpΦ

set_option hygiene false in
open scoped «RR» «uF» «uT» in
/-- `VpΦ` abbreviates a term built from `cellJVacPassΦ`. -/
scoped notation "VpΦ" => cellJVacPassΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw (RR true true (uT)) (RR true false (uT)) (RR false true (uF)) (RR false false (uF))

end SymPlGH.Evaluation.Odd.Record.Notation.VpΦ

namespace SymPlGH.Evaluation.Odd.Record.Notation.EΦ

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «adjC» «uF» «uT» in
/-- `EΦ` abbreviates `(adjC (uT) ≫ (uT)) ⊗ₘ (adjC (uF) ≫ (uF))`. -/
scoped notation "EΦ" => (adjC (uT) ≫ (uT)) ⊗ₘ (adjC (uF) ≫ (uF))

end SymPlGH.Evaluation.Odd.Record.Notation.EΦ

namespace SymPlGH.Evaluation.Odd.Record.Notation.JCR

set_option hygiene false in
/-- `JCR Dm` abbreviates a term built from `cJCutRangeOf`. -/
scoped notation "JCR" Dm:max => cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀
  hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm

end SymPlGH.Evaluation.Odd.Record.Notation.JCR

namespace SymPlGH.Evaluation.Odd.Record.Notation.JCM

set_option hygiene false in
/-- `JCM Dm` abbreviates a term built from `cJCutMulOf`. -/
scoped notation "JCM" Dm:max => cJCutMulOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀
  r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm

end SymPlGH.Evaluation.Odd.Record.Notation.JCM

namespace SymPlGH.Evaluation.Odd.Record.Notation.JUnitC

set_option hygiene false in
/-- `JUnitC` abbreviates a term built from `cJUnit`. -/
scoped notation "JUnitC" => cJUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.JUnitC

namespace SymPlGH.Evaluation.Odd.Record.Notation.JMulC

set_option hygiene false in
/-- `JMulC` abbreviates a term built from `cJMul`. -/
scoped notation "JMulC" => cJMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.JMulC

namespace SymPlGH.Evaluation.Odd.Record.Notation.RawC

set_option hygiene false in
/-- `RawC` abbreviates a term built from `cJMulRaw`. -/
scoped notation "RawC" => cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.RawC

namespace SymPlGH.Evaluation.Odd.Record.Notation.hLr

set_option hygiene false in
/-- `hLr hv` abbreviates a term built from `cellJLambda_reads`. -/
scoped notation "hLr" hv:max => cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz hv

end SymPlGH.Evaluation.Odd.Record.Notation.hLr

namespace SymPlGH.Evaluation.Odd.Record.Notation.hLc

set_option hygiene false in
/-- `hLc c` abbreviates a term built from `cellJLambda_coord`. -/
scoped notation "hLc" c:max => cellJLambda_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  d l₀ hl₀ r₀ hr₀ hw c

end SymPlGH.Evaluation.Odd.Record.Notation.hLc

namespace SymPlGH.Evaluation.Odd.Record.Notation.QC2

set_option hygiene false in
open scoped «QCn» in
/-- `QC2` abbreviates `Detectors.PaddingPresentations.tensor (QCn) (QCn)`. -/
scoped notation "QC2" => Detectors.PaddingPresentations.tensor (QCn) (QCn)

end SymPlGH.Evaluation.Odd.Record.Notation.QC2

namespace SymPlGH.Evaluation.Odd.Record.Notation.ΦRg

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «Φi» in
/-- `ΦRg ΦΛ` abbreviates a term built from `SymPlGH.Evaluation.Frames.Coord.dagger.adjoint`. -/
scoped notation "ΦRg" ΦΛ:max => SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ≫
  ((Φi) ≫ (ΦΛ ⊗ₘ ΦΛ) ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi)) ≫ (Φi)

end SymPlGH.Evaluation.Odd.Record.Notation.ΦRg

namespace SymPlGH.Evaluation.Odd.Record.Notation.ΦHM

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory Matrix «PJ» in
/-- `ΦHM` abbreviates a term built from `twist`. -/
scoped notation "ΦHM" => (twist (PJ true).Xo (PJ false).Xo
          (SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _) (d.F.exchange false true).exchange) ≫
        ((((cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) ⊗ₘ
          (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) ≫
          SymPlGH.Evaluation.Frames.Coord.ofMat (X := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
            conj keep roots l₀ hl₀ r₀ hr₀ hw true ⊗ cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
            conj keep roots l₀ hl₀ r₀ hr₀ hw true)
            (Y := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
              true) (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw true).ι))ᴴ ≫
          SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)) ⊗ₘ
        (((cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) ⊗ₘ
          (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)) ≫
          SymPlGH.Evaluation.Frames.Coord.ofMat (X := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
            conj keep roots l₀ hl₀ r₀ hr₀ hw false ⊗ cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
            conj keep roots l₀ hl₀ r₀ hr₀ hw false)
            (Y := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
              false) (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
              roots l₀ hl₀ r₀ hr₀ hw false).ι))ᴴ ≫
          SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
            positive conj keep roots l₀ hl₀ r₀ hr₀ hw false))))

end SymPlGH.Evaluation.Odd.Record.Notation.ΦHM

namespace SymPlGH.Evaluation.Odd.Record.Notation.PXo

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «PJ» in
/-- `PXo` abbreviates `(PJ true).Xo ⊗ (PJ false).Xo`. -/
scoped notation "PXo" => (PJ true).Xo ⊗ (PJ false).Xo

end SymPlGH.Evaluation.Odd.Record.Notation.PXo

namespace SymPlGH.Evaluation.Odd.Record.Notation.UPr_2

set_option hygiene false in
open scoped «PJ» in
/-- `UPr` abbreviates a term built from `Detectors.PaddingPresentations.unit`. -/
scoped notation "UPr" => Detectors.PaddingPresentations.unit (PJ true).left_cancel (PJ true).right_cancel

end SymPlGH.Evaluation.Odd.Record.Notation.UPr_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.JCR_2

set_option hygiene false in
/-- `JCR p` abbreviates a term built from `cJCutRange`. -/
scoped notation "JCR" p:max => cJCutRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀
  r₀ hr₀ hw h_vv lxfer hVe hpe hVz p

end SymPlGH.Evaluation.Odd.Record.Notation.JCR_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.JCM_2

set_option hygiene false in
/-- `JCM p` abbreviates a term built from `cJCutMul`. -/
scoped notation "JCM" p:max => cJCutMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw h_vv lxfer hVe hpe hVz p

end SymPlGH.Evaluation.Odd.Record.Notation.JCM_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.DC

set_option hygiene false in
/-- `DC p` abbreviates a term built from `cellEndCut`. -/
scoped notation "DC" p:max => cellEndCut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀
  r₀ hr₀ hw hVe hpe hVz p

end SymPlGH.Evaluation.Odd.Record.Notation.DC

namespace SymPlGH.Evaluation.Odd.Record.Notation.EActC

set_option hygiene false in
/-- `EActC` abbreviates a term built from `cellEAct`. -/
scoped notation "EActC" => cellEAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.EActC

namespace SymPlGH.Evaluation.Odd.Record.Notation.VPass

set_option hygiene false in
/-- `VPass` abbreviates a term built from `cellJVacPass`. -/
scoped notation "VPass" => cellJVacPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.VPass

namespace SymPlGH.Evaluation.Odd.Record.Notation.QP

set_option hygiene false in
open scoped «ExtC» in
/-- `QP c` abbreviates a term built from `ExtC`. -/
scoped notation "QP" c:max => (((ExtC).side true).letterPassage c).tensorLeft (((ExtC).side false).letterPassage c)

end SymPlGH.Evaluation.Odd.Record.Notation.QP

namespace SymPlGH.Evaluation.Odd.Record.Notation.P3

set_option hygiene false in
/-- `P3` abbreviates a term built from `cellJPair3`. -/
scoped notation "P3" => cellJPair3 M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.P3

namespace SymPlGH.Evaluation.Odd.Record.Notation.matC

set_option hygiene false in
/-- `matC` abbreviates `SymPlGH.Evaluation.Frames.Coord.mat`. -/
scoped notation "matC" => SymPlGH.Evaluation.Frames.Coord.mat

end SymPlGH.Evaluation.Odd.Record.Notation.matC

namespace SymPlGH.Evaluation.Odd.Record.Notation.LPs

set_option hygiene false in
open scoped «ExtC» in
/-- `LPs k c` abbreviates `((ExtC).side k).letterPassage c`. -/
scoped notation "LPs" k:max c:max => ((ExtC).side k).letterPassage c

end SymPlGH.Evaluation.Odd.Record.Notation.LPs

namespace SymPlGH.Evaluation.Odd.Record.Notation.VLL

set_option hygiene false in
open scoped Lifts_cellJ in
/-- `VLL c` abbreviates a term built from `Lifts`. -/
scoped notation "VLL" c:max => (((Lifts) true).letterPassage c).tensorLeft (((Lifts) false).letterPassage c)

end SymPlGH.Evaluation.Odd.Record.Notation.VLL

namespace SymPlGH.Evaluation.Odd.Record.Notation.PFix

set_option hygiene false in
/-- `PFix` abbreviates a term built from `cellPDDLift_fix`. -/
scoped notation "PFix" => cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.PFix

namespace SymPlGH.Evaluation.Odd.Record.Notation.PLaw

set_option hygiene false in
/-- `PLaw` abbreviates a term built from `cellPDDLift_anchorLaw`. -/
scoped notation "PLaw" => cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  d l₀ hl₀ r₀ hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.PLaw

namespace SymPlGH.Evaluation.Odd.Record.Notation.PFam_2

set_option hygiene false in
open scoped «ExtC» Hut_cellJ «PFix» «PLaw» «PLift» UReal_cellJ in
/-- `PFam` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "PFam" => Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (PLift) (fun k => ((UReal) k).unit_retract) (PFix)
  (Hut) (PLaw)

end SymPlGH.Evaluation.Odd.Record.Notation.PFam_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.PLL

set_option hygiene false in
open scoped «PLift» in
/-- `PLL c` abbreviates a term built from `PLift`. -/
scoped notation "PLL" c:max => (((PLift) true).letterPassage c).tensorLeft (((PLift) false).letterPassage c)

end SymPlGH.Evaluation.Odd.Record.Notation.PLL

namespace SymPlGH.Evaluation.Odd.Record.Notation.QQ

set_option hygiene false in
open scoped «QCn» in
/-- `QQ` abbreviates `Detectors.PaddingPresentations.tensor (QCn) (QCn)`. -/
scoped notation "QQ" => Detectors.PaddingPresentations.tensor (QCn) (QCn)

end SymPlGH.Evaluation.Odd.Record.Notation.QQ

namespace SymPlGH.Evaluation.Odd.Record.Notation.AlphC

set_option hygiene false in
/-- `AlphC` abbreviates a term built from `cellLastAlphabet`. -/
scoped notation "AlphC" => cellLastAlphabet M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.AlphC

namespace SymPlGH.Evaluation.Odd.Record.Notation.AlphP

set_option hygiene false in
open scoped «ExtC» «PFix» «PLift» UReal_cellJ in
/-- `AlphP` abbreviates a term built from `Detectors.Alpha.liftAlphabet`. -/
scoped notation "AlphP" => Detectors.Alpha.liftAlphabet (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (PLift) (fun k => ((UReal) k).unit_retract) (PFix)

end SymPlGH.Evaluation.Odd.Record.Notation.AlphP

namespace SymPlGH.Evaluation.Odd.Record.Notation.PWc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `PWc` abbreviates a term built from `FreeMonoidalCategory.of`. -/
scoped notation "PWc" => (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗
  FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) : FreeMonoidalCategory (Bool ⊕ Bool ⊕ Bool))

end SymPlGH.Evaluation.Odd.Record.Notation.PWc

namespace SymPlGH.Evaluation.Odd.Record.Notation.CabQ

set_option hygiene false in
open scoped «AlphC» «ExtC» «PWc» «QP» in
/-- `CabQ` abbreviates `(ExtC).cablePassage (fun b => QP b) ((AlphC).rword (PWc))`. -/
scoped notation "CabQ" => (ExtC).cablePassage (fun b => QP b) ((AlphC).rword (PWc))

end SymPlGH.Evaluation.Odd.Record.Notation.CabQ

namespace SymPlGH.Evaluation.Odd.Record.Notation.JPass

set_option hygiene false in
/-- `JPass` abbreviates a term built from `cellJPass`. -/
scoped notation "JPass" => cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.JPass

namespace SymPlGH.Evaluation.Odd.Record.Notation.TPW

set_option hygiene false in
open scoped «AlphC» «PWc» in
/-- `TPW` abbreviates `(AlphC).rword (PWc)`. -/
scoped notation "TPW" => (AlphC).rword (PWc)

end SymPlGH.Evaluation.Odd.Record.Notation.TPW

namespace SymPlGH.Evaluation.Odd.Record.Notation.HWCY

set_option hygiene false in
/-- `HWCY` abbreviates a term built from `cellHostWireCable`. -/
scoped notation "HWCY" => cellHostWireCable Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.Notation.HWCY

namespace SymPlGH.Evaluation.Odd.Record.Notation.padInclY

set_option hygiene false in
/-- `padInclY` abbreviates a term built from `BimCat.cutPairIncl`. -/
scoped notation "padInclY" => BimCat.cutPairIncl (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  ((carrierData Y.O.res Y.M.L1 (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.L1)).letter)
  (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

end SymPlGH.Evaluation.Odd.Record.Notation.padInclY

namespace SymPlGH.Evaluation.Odd.Record.Notation.JC

set_option hygiene false in
/-- `JC` abbreviates a term built from `cellExtCornerE`. -/
scoped notation "JC" => cellExtCornerE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.JC

namespace SymPlGH.Evaluation.Odd.Record.Notation.PT

set_option hygiene false in
/-- `PT` abbreviates `passesCarrier_tensor O.res hV hp _ _`. -/
scoped notation "PT" => passesCarrier_tensor O.res hV hp _ _

end SymPlGH.Evaluation.Odd.Record.Notation.PT

namespace SymPlGH.Evaluation.Odd.Record.Notation.ReadC

set_option hygiene false in
/-- `ReadC` abbreviates a term built from `ReadWords.extRead`. -/
scoped notation "ReadC" => ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
  keep roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read

end SymPlGH.Evaluation.Odd.Record.Notation.ReadC

namespace SymPlGH.Evaluation.Odd.Record.Notation.OPR

set_option hygiene false in
open scoped «PT» in
/-- `OPR` abbreviates a term built from `openedCarrierProd`. -/
scoped notation "OPR" => openedCarrierProd M.DR (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic) pDR
  (PT pDR pDR)

end SymPlGH.Evaluation.Odd.Record.Notation.OPR

namespace SymPlGH.Evaluation.Odd.Record.Notation.OPL

set_option hygiene false in
open scoped «PT» in
/-- `OPL` abbreviates a term built from `openedCarrierProd`. -/
scoped notation "OPL" => openedCarrierProd M.DL (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) pDL
  (PT pDL pDL)

end SymPlGH.Evaluation.Odd.Record.Notation.OPL

namespace SymPlGH.Evaluation.Odd.Record.Notation.MuC

set_option hygiene false in
open scoped «CrossE» «ExtC» in
/-- `MuC` abbreviates `Fine.twistedMul (ExtC).Q (ExtC).P (CrossE)`. -/
scoped notation "MuC" => Fine.twistedMul (ExtC).Q (ExtC).P (CrossE)

end SymPlGH.Evaluation.Odd.Record.Notation.MuC

namespace SymPlGH.Evaluation.Odd.Record.Notation.Pair3Y

set_option hygiene false in
/-- `Pair3Y` abbreviates a term built from `cellJPair3`. -/
scoped notation "Pair3Y" => cellJPair3 Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.Pair3Y

namespace SymPlGH.Evaluation.Odd.Record.Notation.JRgY

set_option hygiene false in
/-- `JRgY` abbreviates a term built from `cJRange`. -/
scoped notation "JRgY" => cJRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.JRgY

namespace SymPlGH.Evaluation.Odd.Record.Notation.RawY

set_option hygiene false in
/-- `RawY` abbreviates a term built from `cJMulRaw`. -/
scoped notation "RawY" => cJMulRaw Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.RawY

namespace SymPlGH.Evaluation.Odd.Record.Notation.Strand_2

set_option hygiene false in
open scoped Fix_cellJ Hut_cellJ Lifts_cellJ UReal_cellJ in
/-- `Strand` abbreviates a term built from `Detectors.Alpha.liftStrand`. -/
scoped notation "Strand" => Detectors.Alpha.liftStrand (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
  positive conj keep roots l₀ hl₀ r₀ hr₀ hw) (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
  keep roots l₀ hl₀ r₀ hr₀ hw).side) (side := id) (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts)
  (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw

end SymPlGH.Evaluation.Odd.Record.Notation.Strand_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.ΦMR

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «QCn» «ΦHM» «Φi» in
/-- `ΦMR T` abbreviates a term built from `α_`. -/
scoped notation "ΦMR" T:max => (α_ ((QCn).Xo ⊗ (QCn).Xo) (QCn).Xo (QCn).Xo).inv ≫
  (((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫ ((QCn).Xo ◁ (Φi))) ▷ (QCn).Xo) ≫
  (α_ (QCn).Xo ((QCn).Xo ⊗ (QCn).Xo) (QCn).Xo).hom ≫ ((QCn).Xo ◁ (α_ (QCn).Xo (QCn).Xo (QCn).Xo).hom) ≫
  (α_ (QCn).Xo (QCn).Xo ((QCn).Xo ⊗ (QCn).Xo)).inv ≫ ((ΦHM) ⊗ₘ (ΦHM))

end SymPlGH.Evaluation.Odd.Record.Notation.ΦMR

namespace SymPlGH.Evaluation.Odd.Record.Notation.QΦ

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «EtaΦ» «EΦ» «MulΦ» «QC» «adjC» «ΦL» in
/-- `QΦ` abbreviates `((EtaΦ) ≫ adjC (MulΦ) ≫ ((EΦ) ⊗ₘ (EΦ))) ≫ ((ΦL) ▷ (QC).Xo)`. -/
scoped notation "QΦ" => ((EtaΦ) ≫ adjC (MulΦ) ≫ ((EΦ) ⊗ₘ (EΦ))) ≫ ((ΦL) ▷ (QC).Xo)

end SymPlGH.Evaluation.Odd.Record.Notation.QΦ

namespace SymPlGH.Evaluation.Odd.Record.Notation.RgC

set_option hygiene false in
/-- `RgC` abbreviates a term built from `cJRange`. -/
scoped notation "RgC" => cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
  hw h_vv lxfer hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.RgC

namespace SymPlGH.Evaluation.Odd.Record.Notation.AC

set_option hygiene false in
/-- `AC` abbreviates a term built from `cellA`. -/
scoped notation "AC" => cellA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.AC

namespace SymPlGH.Evaluation.Odd.Record.Notation.IncD

set_option hygiene false in
/-- `IncD` abbreviates a term built from `cellIncD`. -/
scoped notation "IncD" => cellIncD M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hVe hpe
  hVz

end SymPlGH.Evaluation.Odd.Record.Notation.IncD

namespace SymPlGH.Evaluation.Odd.Record.Notation.PsiC

set_option hygiene false in
open scoped «AC» «IncD» in
/-- `PsiC` abbreviates a term built from `cellPsiJ`. -/
scoped notation "PsiC" => cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw (AC) (IncD)

end SymPlGH.Evaluation.Odd.Record.Notation.PsiC

namespace SymPlGH.Evaluation.Odd.Record.Notation.PiC

set_option hygiene false in
open scoped «PLift» in
/-- `PiC` abbreviates a term built from `cellPiA`. -/
scoped notation "PiC" => cellPiA M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw
  hVe hpe hVz (side := id) (PLift)

end SymPlGH.Evaluation.Odd.Record.Notation.PiC

namespace SymPlGH.Evaluation.Odd.Record.Notation.UFixC

set_option hygiene false in
/-- `UFixC` abbreviates a term built from `cellPDDLift_fix`. -/
scoped notation "UFixC" => cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.UFixC

namespace SymPlGH.Evaluation.Odd.Record.Notation.ULawC

set_option hygiene false in
/-- `ULawC` abbreviates a term built from `cellPDDLift_anchorLaw`. -/
scoped notation "ULawC" => cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  d l₀ hl₀ r₀ hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.ULawC

namespace SymPlGH.Evaluation.Odd.Record.Notation.LCut

set_option hygiene false in
open scoped «AC» «IncD» «PLift» «UFixC» «ULawC» in
/-- `LCut x c` abbreviates a term built from `cellLiftCorner`. -/
scoped notation "LCut" x:max c:max => cellLiftCorner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw (side := id) (PLift) (UFixC) (ULawC) (AC) (IncD) x c

end SymPlGH.Evaluation.Odd.Record.Notation.LCut

namespace SymPlGH.Evaluation.Odd.Record.Notation.LPow

set_option hygiene false in
open scoped «PLift» «UFixC» «ULawC» in
/-- `LPow x c` abbreviates a term built from `cellLiftPow`. -/
scoped notation "LPow" x:max c:max => cellLiftPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw (side := id) (PLift) (UFixC) (ULawC) x c

end SymPlGH.Evaluation.Odd.Record.Notation.LPow

namespace SymPlGH.Evaluation.Odd.Record.Notation.VLj

set_option hygiene false in
/-- `VLj` abbreviates a term built from `cellVacLift`. -/
scoped notation "VLj" => cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.VLj

namespace SymPlGH.Evaluation.Odd.Record.Notation.VFix

set_option hygiene false in
/-- `VFix` abbreviates a term built from `cellLastLift_fix`. -/
scoped notation "VFix" => cellLastLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.VFix

namespace SymPlGH.Evaluation.Odd.Record.Notation.VLaw

set_option hygiene false in
/-- `VLaw` abbreviates a term built from `cellVacLift_anchorLaw`. -/
scoped notation "VLaw" => cellVacLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d
  l₀ hl₀ r₀ hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.VLaw

namespace SymPlGH.Evaluation.Odd.Record.Notation.PiV

set_option hygiene false in
open scoped «VLj» in
/-- `PiV` abbreviates a term built from `cellPiA`. -/
scoped notation "PiV" => cellPiA M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw
  hVe hpe hVz (side := id) (VLj)

end SymPlGH.Evaluation.Odd.Record.Notation.PiV

namespace SymPlGH.Evaluation.Odd.Record.Notation.VCut

set_option hygiene false in
open scoped «AC» «IncD» «VFix» «VLaw» «VLj» in
/-- `VCut x c` abbreviates a term built from `cellLiftCorner`. -/
scoped notation "VCut" x:max c:max => cellLiftCorner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw (side := id) (VLj) (VFix) (VLaw) (AC) (IncD) x c

end SymPlGH.Evaluation.Odd.Record.Notation.VCut

namespace SymPlGH.Evaluation.Odd.Record.Notation.VPow

set_option hygiene false in
open scoped «VFix» «VLaw» «VLj» in
/-- `VPow x c` abbreviates a term built from `cellLiftPow`. -/
scoped notation "VPow" x:max c:max => cellLiftPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw (side := id) (VLj) (VFix) (VLaw) x c

end SymPlGH.Evaluation.Odd.Record.Notation.VPow

namespace SymPlGH.Evaluation.Odd.Record.Notation.rlc

set_option hygiene false in
/-- `rlc` abbreviates a term built from `cellRange`. -/
scoped notation "rlc" =>
  cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.rlc

namespace SymPlGH.Evaluation.Odd.Record.Notation.Ext

set_option hygiene false in
/-- `Ext` abbreviates a term built from `famExt`. -/
scoped notation "Ext" => famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.Ext

namespace SymPlGH.Evaluation.Odd.Record.Notation.Sides

set_option hygiene false in
/-- `Sides` abbreviates a term built from `famSides`. -/
scoped notation "Sides" => famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.Sides

namespace SymPlGH.Evaluation.Odd.Record.Notation.FReal

set_option hygiene false in
/-- `FReal` abbreviates a term built from `famUnitReal`. -/
scoped notation "FReal" => famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.FReal

namespace SymPlGH.Evaluation.Odd.Record.Notation.Real_2

set_option hygiene false in
open scoped «FReal» in
/-- `Real` abbreviates `fun k => ((FReal) k).toReal`. -/
scoped notation "Real" => fun k => ((FReal) k).toReal

end SymPlGH.Evaluation.Odd.Record.Notation.Real_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.Ru

set_option hygiene false in
open scoped «FReal» in
/-- `Ru` abbreviates `fun k => ((FReal) k).retract`. -/
scoped notation "Ru" => fun k => ((FReal) k).retract

end SymPlGH.Evaluation.Odd.Record.Notation.Ru

namespace SymPlGH.Evaluation.Odd.Record.Notation.URet_2

set_option hygiene false in
open scoped «FReal» in
/-- `URet` abbreviates `fun k => ((FReal) k).unit_retract`. -/
scoped notation "URet" => fun k => ((FReal) k).unit_retract

end SymPlGH.Evaluation.Odd.Record.Notation.URet_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.PR

set_option hygiene false in
open scoped «Sides» in
/-- `PR` abbreviates `((Sides) (.inr l₀)).probe.obj`. -/
scoped notation "PR" => ((Sides) (.inr l₀)).probe.obj

end SymPlGH.Evaluation.Odd.Record.Notation.PR

namespace SymPlGH.Evaluation.Odd.Record.Notation.PRC

set_option hygiene false in
/-- `PRC` abbreviates a term built from `ReadWords.projRead`. -/
scoped notation "PRC" => ReadWords.projRead (act₀ := cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
  positive conj keep roots C finite)

end SymPlGH.Evaluation.Odd.Record.Notation.PRC

namespace SymPlGH.Evaluation.Odd.Record.Notation.Wc_cellJ

set_option hygiene false in
/-- `Wc` abbreviates `(carrierData O.res M.L1 hV hp pL1).letter`. -/
scoped notation "Wc" => (carrierData O.res M.L1 hV hp pL1).letter

end SymPlGH.Evaluation.Odd.Record.Notation.Wc_cellJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.DagW

set_option hygiene false in
open scoped «Pre» «actc» in
/-- `DagW` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "DagW" => (ReadWords.dagger (ReadWords.extRead (actc) (Pre).toShores.read)
  BimCat.bimMonoidalDagger).adjoint

end SymPlGH.Evaluation.Odd.Record.Notation.DagW

namespace SymPlGH.Evaluation.Odd.Record.Notation.WdC

set_option hygiene false in
open scoped «Pre» «actc» in
/-- `WdC` abbreviates a term built from `ReadWords.Words`. -/
scoped notation "WdC" => ReadWords.Words (ReadWords.extRead (actc) (Pre).toShores.read)

end SymPlGH.Evaluation.Odd.Record.Notation.WdC

namespace SymPlGH.Evaluation.Odd.Record.Notation.CERY_kY

set_option hygiene false in
/-- `CERY c Dm Dw Dc` abbreviates a term built from `CellEndCutReadsOf`. -/
scoped notation "CERY" c:max Dm:max Dw:max Dc:max => CellEndCutReadsOf Y.M Y.xfer Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c Dm Dw Dc

set_option hygiene false in
/-- `kY` abbreviates `cellJk Y.M Y.d`. -/
scoped notation "kY" => cellJk Y.M Y.d

end SymPlGH.Evaluation.Odd.Record.Notation.CERY_kY

namespace SymPlGH.Evaluation.Odd.Record.Notation.JCabY

set_option hygiene false in
/-- `JCabY c` abbreviates a term built from `CellJCable`. -/
scoped notation "JCabY" c:max => CellJCable Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer c

end SymPlGH.Evaluation.Odd.Record.Notation.JCabY

namespace SymPlGH.Evaluation.Odd.Record.Notation.JCRY

set_option hygiene false in
/-- `JCRY Dm` abbreviates a term built from `cJCutRangeOf`. -/
scoped notation "JCRY" Dm:max => cJCutRangeOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem
    Y.gradeVe_pos Dm

end SymPlGH.Evaluation.Odd.Record.Notation.JCRY

namespace SymPlGH.Evaluation.Odd.Record.Notation.JCMY

set_option hygiene false in
/-- `JCMY Dm` abbreviates a term built from `cJCutMulOf`. -/
scoped notation "JCMY" Dm:max => cJCutMulOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem
    Y.gradeVe_pos Dm

end SymPlGH.Evaluation.Odd.Record.Notation.JCMY

namespace SymPlGH.Evaluation.Odd.Record.Notation.dBY

set_option hygiene false in
/-- `dBY` abbreviates a term built from `cellJdB`. -/
scoped notation "dBY" => cellJdB Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.dBY

namespace SymPlGH.Evaluation.Odd.Record.Notation.RgY

set_option hygiene false in
/-- `RgY` abbreviates a term built from `cJRange`. -/
scoped notation "RgY" => cJRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.RgY

namespace SymPlGH.Evaluation.Odd.Record.Notation.DtC_KC

set_option hygiene false in
/-- `DtC` abbreviates `Y.oldCodes hper (Y.jCutComp Dm n h hs hE)`. -/
scoped notation "DtC" => Y.oldCodes hper (Y.jCutComp Dm n h hs hE)

set_option hygiene false in
/-- `KC` abbreviates `Y.jCutWordCode Dm n h hs`. -/
scoped notation "KC" => Y.jCutWordCode Dm n h hs

end SymPlGH.Evaluation.Odd.Record.Notation.DtC_KC

namespace SymPlGH.Evaluation.Odd.Record.Notation.EDagC_2

set_option hygiene false in
open scoped «Pre» «actc» in
/-- `EDagC` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "EDagC" => ReadWords.dagger (ReadWords.extRead (actc) (Pre).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))

end SymPlGH.Evaluation.Odd.Record.Notation.EDagC_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.cutE

set_option hygiene false in
open scoped «LetM» «PRC» Wc_cellJ in
/-- `cutE` abbreviates `(ReadWords.projJ (LetM) : PRC (LetM) ⟶ Wc)`. -/
scoped notation "cutE" => (ReadWords.projJ (LetM) : PRC (LetM) ⟶ Wc)

end SymPlGH.Evaluation.Odd.Record.Notation.cutE

namespace SymPlGH.Evaluation.Odd.Record.Notation.EW

set_option hygiene false in
/-- `EW` abbreviates a term built from `cellPadLetW`. -/
scoped notation "EW" => cellPadLetW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀

end SymPlGH.Evaluation.Odd.Record.Notation.EW

namespace SymPlGH.Evaluation.Odd.Record.Notation.jW

set_option hygiene false in
open scoped «EW» «ExtC» «cutE» in
/-- `jW` abbreviates `(InducedCategory.homMk (cutE) : (EW) ⟶ (ExtC).W)`. -/
scoped notation "jW" => (InducedCategory.homMk (cutE) : (EW) ⟶ (ExtC).W)

end SymPlGH.Evaluation.Odd.Record.Notation.jW

namespace SymPlGH.Evaluation.Odd.Record.Notation.LF

set_option hygiene false in
open scoped «ExtC» Hut_cellJ UReal_cellJ in
/-- `LF` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "LF" => Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := side)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) X (fun k => ((UReal) k).unit_retract) fix (Hut) law

end SymPlGH.Evaluation.Odd.Record.Notation.LF

namespace SymPlGH.Evaluation.Odd.Record.Notation.EW_2

set_option hygiene false in
/-- `EW` abbreviates a term built from `ReadWords.Words`. -/
scoped notation "EW" => ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
  pDR positive conj keep roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read)

end SymPlGH.Evaluation.Odd.Record.Notation.EW_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.PSymmY

set_option hygiene false in
/-- `PSymmY` abbreviates a term built from `cellPDDLiftSymm`. -/
scoped notation "PSymmY" => cellPDDLiftSymm Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.PSymmY

namespace SymPlGH.Evaluation.Odd.Record.Notation.InclActY

set_option hygiene false in
/-- `InclActY` abbreviates a term built from `cellJIncl_actual`. -/
scoped notation "InclActY" => cellJIncl_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.InclActY

namespace SymPlGH.Evaluation.Odd.Record.Notation.EActC_2

set_option hygiene false in
open scoped «Shc» «rlc» in
/-- `EActC` abbreviates a term built from `ReadWords.extAct`. -/
scoped notation "EActC" => ReadWords.extAct (Shc).read (fun a => (rlc a).base) (fun a => (rlc a).j)
  (fun a => (rlc a).iso) (fun a => (rlc a).proj)

end SymPlGH.Evaluation.Odd.Record.Notation.EActC_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.Fam

set_option hygiene false in
open scoped «Law» in
/-- `Fam` abbreviates a term built from `cellLastFamily`. -/
scoped notation "Fam" => cellLastFamily M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw (Law)

end SymPlGH.Evaluation.Odd.Record.Notation.Fam

namespace SymPlGH.Evaluation.Odd.Record.Notation.RT

set_option hygiene false in
open scoped Lifts_cellJ «Shc» «actc» «rlc» in
/-- `RT y` abbreviates a term built from `Record.wordRange`. -/
scoped notation "RT " y:max => Record.wordRange (ReadWords.extRead (actc) (Shc).read) (ReadWords.extRangeLetter (rlc))
  ((Lifts) y).range

end SymPlGH.Evaluation.Odd.Record.Notation.RT

namespace SymPlGH.Evaluation.Odd.Record.Notation.LinclC

set_option hygiene false in
open scoped «ExtC» Lifts_cellJ Real_cellJ in
/-- `LinclC y` abbreviates a term built from `Detectors.Alpha.lincl`. -/
scoped notation "LinclC " y:max => Detectors.Alpha.lincl (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts)
  (.inr (.inr y))

end SymPlGH.Evaluation.Odd.Record.Notation.LinclC

namespace SymPlGH.Evaluation.Odd.Record.Notation.LwordC

set_option hygiene false in
open scoped «ExtC» Lifts_cellJ Real_cellJ in
/-- `LwordC y` abbreviates a term built from `Detectors.Alpha.lword`. -/
scoped notation "LwordC " y:max => Detectors.Alpha.lword (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts)
  (.inr (.inr y))

end SymPlGH.Evaluation.Odd.Record.Notation.LwordC

namespace SymPlGH.Evaluation.Odd.Record.Notation.LstC

set_option hygiene false in
open scoped «ExtC» Lifts_cellJ in
/-- `LstC y` abbreviates a term built from `Detectors.Alpha.lstate`. -/
scoped notation "LstC " y:max => Detectors.Alpha.lstate (D := ExtC) (S := (ExtC).side) (side := id) (Lifts)
  (.inr (.inr y))

end SymPlGH.Evaluation.Odd.Record.Notation.LstC

namespace SymPlGH.Evaluation.Odd.Record.Notation.Pb

set_option hygiene false in
open scoped «ExtC» in
/-- `Pb` abbreviates `((ExtC).side b).probe.obj`. -/
scoped notation "Pb" => ((ExtC).side b).probe.obj

end SymPlGH.Evaluation.Odd.Record.Notation.Pb

namespace SymPlGH.Evaluation.Odd.Record.Notation.PLL_2

set_option hygiene false in
/-- `PLL c` abbreviates a term built from `PLiftY`. -/
scoped notation "PLL" c:max => (((PLiftY) true).letterPassage c).tensorLeft (((PLiftY) false).letterPassage c)

end SymPlGH.Evaluation.Odd.Record.Notation.PLL_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.UFixA

set_option hygiene false in
/-- `UFixA` abbreviates a term built from `cellPDDLift_fix`. -/
scoped notation "UFixA" => cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.UFixA

namespace SymPlGH.Evaluation.Odd.Record.Notation.EDagY

set_option hygiene false in
/-- `EDagY` abbreviates a term built from `cellEDag`. -/
scoped notation "EDagY" => cellEDag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)

end SymPlGH.Evaluation.Odd.Record.Notation.EDagY

namespace SymPlGH.Evaluation.Odd.Record.Notation.rL

set_option hygiene false in
/-- `rL` abbreviates a term built from `famCellLetterRange`. -/
scoped notation "rL" => famCellLetterRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀
  r₀ hr₀ hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.rL

namespace SymPlGH.Evaluation.Odd.Record.Notation.rW

set_option hygiene false in
open scoped «Ext» «rL» in
/-- `rW` abbreviates `chainWordRange (Ext) (rL)`. -/
scoped notation "rW" => chainWordRange (Ext) (rL)

end SymPlGH.Evaluation.Odd.Record.Notation.rW

namespace SymPlGH.Evaluation.Odd.Record.Notation.Mid

set_option hygiene false in
/-- `Mid` abbreviates a term built from `cellJMid`. -/
scoped notation "Mid" => cellJMid M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.Mid

namespace SymPlGH.Evaluation.Odd.Record.Notation.DgY

set_option hygiene false in
/-- `DgY` abbreviates a term built from `cellJDiag`. -/
scoped notation "DgY" => cellJDiag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.DgY

namespace SymPlGH.Evaluation.Odd.Record.Notation.JVacY

set_option hygiene false in
/-- `JVacY` abbreviates a term built from `CellJVacReads`. -/
scoped notation "JVacY" => CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.JVacY

namespace SymPlGH.Evaluation.Odd.Record.Notation.JMulY

set_option hygiene false in
/-- `JMulY` abbreviates a term built from `cJMul`. -/
scoped notation "JMulY" => cJMul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.JMulY

namespace SymPlGH.Evaluation.Odd.Record.Notation.Qo

set_option hygiene false in
open scoped «ExtC» in
/-- `Qo` abbreviates `(ExtC).Q.obj`. -/
scoped notation "Qo" => (ExtC).Q.obj

end SymPlGH.Evaluation.Odd.Record.Notation.Qo

namespace SymPlGH.Evaluation.Odd.Record.Notation.Po_cellJ

set_option hygiene false in
open scoped «ExtC» in
/-- `Po` abbreviates `(ExtC).P.obj`. -/
scoped notation "Po" => (ExtC).P.obj

end SymPlGH.Evaluation.Odd.Record.Notation.Po_cellJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.PW_PadM

set_option hygiene false in
open scoped EW_2 «LetH» «LetM» in
/-- `PW u` abbreviates a term built from `Word.tensor`. -/
scoped notation "PW" u => (Word.tensor (Word.tensor (.letter (Sum.inr (LetM))) u) (.letter (Sum.inr (LetH))) : EW)

set_option hygiene false in
open scoped EW_2 «LetH» «LetM» in
/-- `PadM φ` abbreviates a term built from `MonoidalCategoryStruct.whiskerRight`. -/
scoped notation "PadM" φ => (@MonoidalCategoryStruct.whiskerRight (EW) _ _ _ _
  (@MonoidalCategoryStruct.whiskerLeft (EW) _ _ (.letter (Sum.inr (LetM))) _ _ φ) (.letter (Sum.inr (LetH))))

end SymPlGH.Evaluation.Odd.Record.Notation.PW_PadM

namespace SymPlGH.Evaluation.Odd.Record.Notation.pt_LM_etc

set_option hygiene false in
open scoped EW_2 «LetH» in
/-- `LH` abbreviates `(Word.letter (Sum.inr (LetH)) : EW)`. -/
scoped notation "LH" => (Word.letter (Sum.inr (LetH)) : EW)

set_option hygiene false in
open scoped EW_2 in
/-- `IdH` abbreviates `(@CategoryStruct.id (EW) _ (LH))`. -/
scoped notation "IdH" => (@CategoryStruct.id (EW) _ (LH))

set_option hygiene false in
open scoped EW_2 «LetM» in
/-- `LM` abbreviates `(Word.letter (Sum.inr (LetM)) : EW)`. -/
scoped notation "LM" => (Word.letter (Sum.inr (LetM)) : EW)

set_option hygiene false in
open scoped EW_2 in
/-- `IdM` abbreviates `(@CategoryStruct.id (EW) _ (LM))`. -/
scoped notation "IdM" => (@CategoryStruct.id (EW) _ (LM))

set_option hygiene false in
open scoped EW_2 in
/-- `MW w` abbreviates `(@MonoidalCategoryStruct.tensorObj (EW) _ _ (LM) w)`. -/
scoped notation "MW" w => (@MonoidalCategoryStruct.tensorObj (EW) _ _ (LM) w)

set_option hygiene false in
/-- `pt` abbreviates `cellPt M O l₀ hl₀ r₀ hr₀`. -/
scoped notation "pt" => cellPt M O l₀ hl₀ r₀ hr₀

end SymPlGH.Evaluation.Odd.Record.Notation.pt_LM_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.WRH_WLM

set_option hygiene false in
open scoped EW_2 pt_LM_etc in
/-- `WLM φ` abbreviates `(@MonoidalCategoryStruct.whiskerLeft (EW) _ _ (LM) _ _ φ)`. -/
scoped notation "WLM" φ => (@MonoidalCategoryStruct.whiskerLeft (EW) _ _ (LM) _ _ φ)

set_option hygiene false in
open scoped EW_2 pt_LM_etc in
/-- `WRH φ` abbreviates `(@MonoidalCategoryStruct.whiskerRight (EW) _ _ _ _ φ (LH))`. -/
scoped notation "WRH" φ => (@MonoidalCategoryStruct.whiskerRight (EW) _ _ _ _ φ (LH))

end SymPlGH.Evaluation.Odd.Record.Notation.WRH_WLM

namespace SymPlGH.Evaluation.Odd.Record.Notation.TW_THm

set_option hygiene false in
open scoped EW_2 in
/-- `THm φ ψ` abbreviates `(@MonoidalCategoryStruct.tensorHom (EW) _ _ _ _ _ _ φ ψ)`. -/
scoped notation "THm" φ:max ψ:max => (@MonoidalCategoryStruct.tensorHom (EW) _ _ _ _ _ _ φ ψ)

set_option hygiene false in
open scoped EW_2 in
/-- `TW w A` abbreviates `(@MonoidalCategoryStruct.tensorObj (EW) _ _ w A)`. -/
scoped notation "TW" w:max A:max => (@MonoidalCategoryStruct.tensorObj (EW) _ _ w A)

end SymPlGH.Evaluation.Odd.Record.Notation.TW_THm

namespace SymPlGH.Evaluation.Odd.Record.Notation.CrossY

set_option hygiene false in
/-- `CrossY` abbreviates a term built from `cellJCross`. -/
scoped notation "CrossY" => cellJCross Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.CrossY

namespace SymPlGH.Evaluation.Odd.Record.Notation.InclIsoY

set_option hygiene false in
/-- `InclIsoY` abbreviates a term built from `cellJIncl_iso`. -/
scoped notation "InclIsoY" => cellJIncl_iso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.InclIsoY

namespace SymPlGH.Evaluation.Odd.Record.Notation.Mul₀

set_option hygiene false in
open scoped «ExtC» Fix_cellJ Hut_cellJ Lifts_cellJ UReal_cellJ «Vac» in
/-- `Mul₀` abbreviates a term built from `Detectors.Alpha.liftHostMul₀`. -/
scoped notation "Mul₀" => Detectors.Alpha.liftHostMul₀ (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
  (Hut) vacLaw (Vac) symm

end SymPlGH.Evaluation.Odd.Record.Notation.Mul₀

namespace SymPlGH.Evaluation.Odd.Record.Notation.Unit₀

set_option hygiene false in
open scoped «ExtC» Fix_cellJ Hut_cellJ Lifts_cellJ UReal_cellJ «Vac» in
/-- `Unit₀` abbreviates a term built from `Detectors.Alpha.liftHostUnit₀`. -/
scoped notation "Unit₀" => Detectors.Alpha.liftHostUnit₀ (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
  (Hut) vacLaw (Vac) symm

end SymPlGH.Evaluation.Odd.Record.Notation.Unit₀

namespace SymPlGH.Evaluation.Odd.Record.Notation.Pos

set_option hygiene false in
/-- `Pos` abbreviates a term built from `cellLastPos`. -/
scoped notation "Pos" => cellLastPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.Pos

namespace SymPlGH.Evaluation.Odd.Record.Notation.U1Y_U2Y_etc

set_option hygiene false in
/-- `LegLY` abbreviates `cellMidL Y (cellLegL Y Y.jHostChartW)`. -/
scoped notation "LegLY" => cellMidL Y (cellLegL Y Y.jHostChartW)

set_option hygiene false in
/-- `LegRY` abbreviates a term built from `supportLeg`. -/
scoped notation "LegRY" => supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW)

set_option hygiene false in
/-- `U1Y` abbreviates a term built from `srcMat`. -/
scoped notation "U1Y" => srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true
  Degree.one)) (Charged.isKeptD_one period true))

set_option hygiene false in
open scoped Kronecker in
/-- `U2Y` abbreviates a term built from `srcMat`. -/
scoped notation "U2Y" => srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true
  Degree.negOne)) (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ)

end SymPlGH.Evaluation.Odd.Record.Notation.U1Y_U2Y_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.CReal

set_option hygiene false in
open scoped «Shc» «actc» in
/-- `CReal` abbreviates `Words.real (ReadWords.extRead (actc) (Shc).read)`. -/
scoped notation "CReal" => Words.real (ReadWords.extRead (actc) (Shc).read)

end SymPlGH.Evaluation.Odd.Record.Notation.CReal

namespace SymPlGH.Evaluation.Odd.Record.Notation.hLW

set_option hygiene false in
/-- `hLW` abbreviates a term built from `famCellLetter_real`. -/
scoped notation "hLW" => famCellLetter_real M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.hLW

namespace SymPlGH.Evaluation.Odd.Record.Notation.hPL

set_option hygiene false in
/-- `hPL` abbreviates a term built from `famCellProbe_realL`. -/
scoped notation "hPL" => famCellProbe_realL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.hPL

namespace SymPlGH.Evaluation.Odd.Record.Notation.hPR

set_option hygiene false in
/-- `hPR` abbreviates a term built from `famCellProbe_realR`. -/
scoped notation "hPR" => famCellProbe_realR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.hPR

namespace SymPlGH.Evaluation.Odd.Record.Notation.hWT

set_option hygiene false in
open scoped «Ext» «ExtC» «hLW» in
/-- `hWT` abbreviates `wordReal_eq (Ext) (ExtC) (hLW)`. -/
scoped notation "hWT" => wordReal_eq (Ext) (ExtC) (hLW)

end SymPlGH.Evaluation.Odd.Record.Notation.hWT

namespace SymPlGH.Evaluation.Odd.Record.Notation.FamF

set_option hygiene false in
open scoped «Ext» «FReal» «Sides» in
/-- `FamF` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "FamF" => Detectors.Alpha.liftFamily (D := Ext) (S := Sides) (side := side')
  (fun k => ((FReal) k).toReal) (fun k => ((FReal) k).retract) X' (fun k => ((FReal) k).unit_retract) fixF hutF lawF

end SymPlGH.Evaluation.Odd.Record.Notation.FamF

namespace SymPlGH.Evaluation.Odd.Record.Notation.FamC

set_option hygiene false in
open scoped «ExtC» UReal_cellJ in
/-- `FamC` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "FamC" => Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := side)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) X (fun k => ((UReal) k).unit_retract) fixC hutC lawC

end SymPlGH.Evaluation.Odd.Record.Notation.FamC

namespace SymPlGH.Evaluation.Odd.Record.Notation.RWF

set_option hygiene false in
open scoped «Ext» «FReal» «Sides» in
/-- `RWF` abbreviates a term built from `Detectors.Alpha.liftPair_rword_eq`. -/
scoped notation "RWF" => Detectors.Alpha.liftPair_rword_eq (D := Ext) (S := Sides) (side := side')
  (fun k => ((FReal) k).toReal) (fun k => ((FReal) k).retract) X' (fun k => ((FReal) k).unit_retract) fixF hutF lawF
  hx hx' hX hX'

end SymPlGH.Evaluation.Odd.Record.Notation.RWF

namespace SymPlGH.Evaluation.Odd.Record.Notation.RWC

set_option hygiene false in
open scoped «ExtC» UReal_cellJ in
/-- `RWC` abbreviates a term built from `Detectors.Alpha.liftPair_rword_eq`. -/
scoped notation "RWC" => Detectors.Alpha.liftPair_rword_eq (D := ExtC) (S := (ExtC).side) (side := side)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) X (fun k => ((UReal) k).unit_retract) fixC hutC lawC
  ha hb hXa hXb

end SymPlGH.Evaluation.Odd.Record.Notation.RWC

namespace SymPlGH.Evaluation.Odd.Record.Notation.RawCut

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «Rg» in
/-- `RawCut` abbreviates a term built from `Rg`. -/
scoped notation "RawCut" => ((Rg) ⊗ₘ (Rg)) ≫ cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz ≫ (Rg)

end SymPlGH.Evaluation.Odd.Record.Notation.RawCut

namespace SymPlGH.Evaluation.Odd.Record.Notation.YJ_LCut_etc

set_option hygiene false in
open scoped «PLift» «UFixC» «ULawC» in
/-- `LCut x c` abbreviates a term built from `cellLiftCorner`. -/
scoped notation "LCut" x:max c:max => cellLiftCorner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw (side := id) (PLift) (UFixC) (ULawC) A a x c

set_option hygiene false in
/-- `PowCut_false` abbreviates a term built from `cellPowCutFalse`. -/
scoped notation "PowCut_false" => cellPowCutFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw A a

set_option hygiene false in
/-- `PowCut_true` abbreviates a term built from `cellPowCutTrue`. -/
scoped notation "PowCut_true" => cellPowCutTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw A a

set_option hygiene false in
open scoped «rlc» in
/-- `YJ b` abbreviates a term built from `wordTy`. -/
scoped notation "YJ" b => wordTy (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))) (rlc (.D b)).base

end SymPlGH.Evaluation.Odd.Record.Notation.YJ_LCut_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.ND_cellJ

set_option hygiene false in
/-- `ND` abbreviates `openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L`. -/
scoped notation "ND" => openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L

end SymPlGH.Evaluation.Odd.Record.Notation.ND_cellJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.HostL

set_option hygiene false in
open scoped «ExtC» Fix_cellJ Hut_cellJ Lifts_cellJ UReal_cellJ «Vac» in
/-- `HostL` abbreviates a term built from `Detectors.Alpha.liftHost`. -/
scoped notation "HostL" => Detectors.Alpha.liftHost (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
  (Hut) vacLaw (Vac) symm

end SymPlGH.Evaluation.Odd.Record.Notation.HostL

namespace SymPlGH.Evaluation.Odd.Record.Notation.muc

set_option hygiene false in
open scoped «ExtC» in
/-- `muc` abbreviates a term built from `Fine.twistedMul`. -/
scoped notation "muc" => Fine.twistedMul (ExtC).Q (ExtC).P (cellLastCross M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
  pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)

end SymPlGH.Evaluation.Odd.Record.Notation.muc

namespace SymPlGH.Evaluation.Odd.Record.Notation.P3C

set_option hygiene false in
/-- `P3C` abbreviates a term built from `cellJPair3`. -/
scoped notation "P3C" => cellJPair3 M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.P3C

namespace SymPlGH.Evaluation.Odd.Record.Notation.GsL

set_option hygiene false in
/-- `GsL` abbreviates `chainGensOf (liftXs real ru X hru fix hut law) (liftChain X)`. -/
scoped notation "GsL" => chainGensOf (liftXs real ru X hru fix hut law) (liftChain X)

end SymPlGH.Evaluation.Odd.Record.Notation.GsL

namespace SymPlGH.Evaluation.Odd.Record.Notation.RawJY

set_option hygiene false in
/-- `RawJY Dm` abbreviates a term built from `cJCutMulRawOf`. -/
scoped notation "RawJY" Dm:max => cJCutMulRawOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos Dm

end SymPlGH.Evaluation.Odd.Record.Notation.RawJY

namespace SymPlGH.Evaluation.Odd.Record.Notation.Cen

set_option hygiene false in
open scoped «ExtC» Fix_cellJ Hut_cellJ Lifts_cellJ «Pos» UReal_cellJ «Vac» in
/-- `Cen` abbreviates a term built from `Detectors.Alpha.LiftCentres`. -/
scoped notation "Cen" => Detectors.Alpha.LiftCentres (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
  (Hut) vacLaw (Vac) symm (Pos)

end SymPlGH.Evaluation.Odd.Record.Notation.Cen

namespace SymPlGH.Evaluation.Odd.Record.Notation.EActC_3

set_option hygiene false in
open scoped «Pre» «rlc» in
/-- `EActC` abbreviates a term built from `ReadWords.extAct`. -/
scoped notation "EActC" => ReadWords.extAct (Pre).toShores.read (fun a => (rlc a).base) (fun a => (rlc a).j)
  (fun a => (rlc a).iso) (fun a => (rlc a).proj)

end SymPlGH.Evaluation.Odd.Record.Notation.EActC_3

namespace SymPlGH.Evaluation.Odd.Record.Notation.LstX

set_option hygiene false in
open scoped «ExtC» in
/-- `LstX y` abbreviates a term built from `Detectors.Alpha.lstate`. -/
scoped notation "LstX " y:max => Detectors.Alpha.lstate (D := ExtC) (S := (ExtC).side) (side := σ) X (.inr (.inr y))

end SymPlGH.Evaluation.Odd.Record.Notation.LstX

namespace SymPlGH.Evaluation.Odd.Record.Notation.RTX

set_option hygiene false in
open scoped «Shc» «actc» «rlc» in
/-- `RTX y` abbreviates a term built from `Record.wordRange`. -/
scoped notation "RTX " y:max => Record.wordRange (ReadWords.extRead (actc) (Shc).read) (ReadWords.extRangeLetter (rlc))
  (X y).range

end SymPlGH.Evaluation.Odd.Record.Notation.RTX

namespace SymPlGH.Evaluation.Odd.Record.Notation.VpΦ_2

set_option hygiene false in
open scoped RR_2 «uF» «uT» in
/-- `VpΦ` abbreviates a term built from `cellJVacPassΦ`. -/
scoped notation "VpΦ" => cellJVacPassΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw (RR true true (uT)) (RR true false (uT)) (RR false true (uF)) (RR false false (uF))

end SymPlGH.Evaluation.Odd.Record.Notation.VpΦ_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.ExtCN_PLiftN

set_option hygiene false in
/-- `ExtCN` abbreviates a term built from `cellExt`. -/
scoped notation "ExtCN" => cellExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
/-- `PLiftN` abbreviates a term built from `cellPDDLift`. -/
scoped notation "PLiftN" => cellPDDLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.Notation.ExtCN_PLiftN

namespace SymPlGH.Evaluation.Odd.Record.Notation.PL

set_option hygiene false in
open scoped «Sides» in
/-- `PL` abbreviates `((Sides) (.inl r₀)).probe.obj`. -/
scoped notation "PL" => ((Sides) (.inl r₀)).probe.obj

end SymPlGH.Evaluation.Odd.Record.Notation.PL

namespace SymPlGH.Evaluation.Odd.Record.Notation.RCo

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «ExtC» «Shc» «actc» in
/-- `RCo` abbreviates a term built from `Decision.Spaces.Words.real`. -/
scoped notation "RCo" => Decision.Spaces.Words.real (ReadWords.extRead (actc) (Shc).read) (ExtC).Q.obj ⊗
  Decision.Spaces.Words.real (ReadWords.extRead (actc) (Shc).read) (ExtC).P.obj

end SymPlGH.Evaluation.Odd.Record.Notation.RCo

namespace SymPlGH.Evaluation.Odd.Record.Notation.M0

set_option hygiene false in
open scoped «ExtC» Fix_cellJ Hut_cellJ Lifts_cellJ UReal_cellJ «Vac» in
/-- `M0` abbreviates a term built from `Detectors.Alpha.liftHostMul₀`. -/
scoped notation "M0" => Detectors.Alpha.liftHostMul₀ (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
  (Hut) vacLaw (Vac) symm

end SymPlGH.Evaluation.Odd.Record.Notation.M0

namespace SymPlGH.Evaluation.Odd.Record.Notation.hAPR

set_option hygiene false in
open scoped «Ext» «ExtC» «Sides» «hPR» in
/-- `hAPR` abbreviates a term built from `powerReal_eq`. -/
scoped notation "hAPR" => powerReal_eq (Ext) (ExtC) ((Sides) (.inr l₀)) ((ExtC).side true) (hPR) 2

end SymPlGH.Evaluation.Odd.Record.Notation.hAPR

namespace SymPlGH.Evaluation.Odd.Record.Notation.hAPL

set_option hygiene false in
open scoped «Ext» «ExtC» «Sides» «hPL» in
/-- `hAPL` abbreviates a term built from `powerReal_eq`. -/
scoped notation "hAPL" => powerReal_eq (Ext) (ExtC) ((Sides) (.inl r₀)) ((ExtC).side false) (hPL) 2

end SymPlGH.Evaluation.Odd.Record.Notation.hAPL

namespace SymPlGH.Evaluation.Odd.Record.Notation.PIR

set_option hygiene false in
open scoped «hPR» in
/-- `PIR` abbreviates a term built from `powIncl_two_tr`. -/
scoped notation "PIR" => powIncl_two_tr M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw c₀ (hPR) (famCellReal_trR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw c₀)

end SymPlGH.Evaluation.Odd.Record.Notation.PIR

namespace SymPlGH.Evaluation.Odd.Record.Notation.PIL

set_option hygiene false in
open scoped «hPL» in
/-- `PIL` abbreviates a term built from `powIncl_two_tr`. -/
scoped notation "PIL" => powIncl_two_tr M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw c₀ (hPL) (famCellReal_trL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw c₀)

end SymPlGH.Evaluation.Odd.Record.Notation.PIL

namespace SymPlGH.Evaluation.Odd.Record.Notation.JRgYY

set_option hygiene false in
/-- `JRgYY` abbreviates a term built from `cJRangeY`. -/
scoped notation "JRgYY" => cJRangeY Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.Notation.JRgYY

namespace SymPlGH.Evaluation.Odd.Record.Notation.PrC

set_option hygiene false in
open scoped Matrix pt_LM_etc in
/-- `PrC` abbreviates a term built from `openInd`. -/
scoped notation "PrC" => ((openInd O.sort (pt) * O.res.ι) * (openInd O.sort (pt) * O.res.ι)ᴴ)

end SymPlGH.Evaluation.Odd.Record.Notation.PrC

namespace SymPlGH.Evaluation.Odd.Record.Notation.CoY_cellJ

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `CoY` abbreviates a term built from `cellExt`. -/
scoped notation "CoY" => (cellExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).Q.obj ⊗ (cellExt Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).P.obj

end SymPlGH.Evaluation.Odd.Record.Notation.CoY_cellJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.RawCY

set_option hygiene false in
/-- `RawCY Dm` abbreviates a term built from `cJCutMulRawOf`. -/
scoped notation "RawCY" Dm:max => cJCutMulRawOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos Dm

end SymPlGH.Evaluation.Odd.Record.Notation.RawCY

namespace SymPlGH.Evaluation.Odd.Record.Notation.EDagC_3

set_option hygiene false in
open scoped «Pre» in
/-- `EDagC` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "EDagC" => ReadWords.dagger (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1
  pRv pDR positive conj keep roots C finite) (Pre).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))

end SymPlGH.Evaluation.Odd.Record.Notation.EDagC_3

namespace SymPlGH.Evaluation.Odd.Record.Notation.KwC_PPres_etc

set_option hygiene false in
/-- `CPI` abbreviates a term built from `cellPadIso`. -/
scoped notation "CPI" => cellPadIso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

set_option hygiene false in
/-- `CPIint` abbreviates a term built from `cellPadIso_intertwines`. -/
scoped notation "CPIint" => cellPadIso_intertwines M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw

set_option hygiene false in
/-- `CPIiso` abbreviates a term built from `cellPadIso_isometry`. -/
scoped notation "CPIiso" => cellPadIso_isometry M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw

set_option hygiene false in
/-- `KwC` abbreviates a term built from `BimCat.wordCoordReading`. -/
scoped notation "KwC" => BimCat.wordCoordReading (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL
  pR1 pRv pDR positive conj keep roots C finite)
  (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read)

set_option hygiene false in
open scoped «LetH» «LetM» in
/-- `PPres X` abbreviates a term built from `PaddingPresentations`. -/
scoped notation "PPres" X => PaddingPresentations (KwC) (.letter (Sum.inr (LetM))) (.letter (Sum.inr (LetH))) X

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory EW_2 «LetH» «LetM» in
/-- `QCo` abbreviates a term built from `KwC`. -/
scoped notation "QCo" => (KwC).obj (@MonoidalCategoryStruct.tensorObj (EW) _ _
  (@MonoidalCategoryStruct.tensorObj (EW) _ _ (Word.letter (Sum.inr (LetM))) (𝟙_ (EW))) (Word.letter (Sum.inr (LetH))))

set_option hygiene false in
/-- `QC` abbreviates `(QCo).ι`. -/
scoped notation "QC" => (QCo).ι

end SymPlGH.Evaluation.Odd.Record.Notation.KwC_PPres_etc
