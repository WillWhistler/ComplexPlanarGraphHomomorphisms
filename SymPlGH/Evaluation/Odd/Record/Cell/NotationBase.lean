module

public import Mathlib
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Cell`, first part

The shared notations of `SymPlGH/Evaluation/Odd/Record/Cell` are declared in this module and in
`SymPlGH.Evaluation.Odd.Record.Cell.Notation`, which imports it; the conventions are described there.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtCY

set_option hygiene false in
/-- `ExtCY` abbreviates a term built from `cellExt`. -/
scoped macro "ExtCY" : term => `(cellExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftsY

set_option hygiene false in
/-- `LiftsY` abbreviates a term built from `cellVacLift`. -/
scoped macro "LiftsY" : term => `(cellVacLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftsY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.URealY

set_option hygiene false in
/-- `URealY` abbreviates a term built from `cellUnitReal`. -/
scoped macro "URealY" : term => `(cellUnitReal Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.URealY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixY

set_option hygiene false in
/-- `FixY` abbreviates a term built from `cellLastLift_fix`. -/
scoped macro "FixY" : term => `(cellLastLift_fix Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d
  Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutY

set_option hygiene false in
/-- `HutY` abbreviates a term built from `cellHut`. -/
scoped macro "HutY" : term => `(cellHut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY

set_option hygiene false in
open scoped «ExtCY» «FixY» «HutY» «LiftsY» «URealY» in
/-- `StrandY` abbreviates a term built from `Detectors.Alpha.liftStrand`. -/
scoped macro "StrandY" : term => `(Detectors.Alpha.liftStrand (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
  (FixY) (HutY) Y.vacLaw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rn

set_option hygiene false in
/-- `Rn` abbreviates `X.adjoinWireDatum E false`. -/
scoped notation "Rn" => X.adjoinWireDatum E false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rn

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RLaws

set_option hygiene false in
/-- `RLaws` abbreviates `X.adjoinWireDatum_laws E false`. -/
scoped notation "RLaws" => X.adjoinWireDatum_laws E false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RLaws

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cw

set_option hygiene false in
/-- `cw` abbreviates `X.cellWireLetter R' E`. -/
scoped notation "cw" => X.cellWireLetter R' E

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YB

set_option hygiene false in
/-- `YB` abbreviates a term built from `baseY`. -/
scoped notation "YB" => baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY

set_option hygiene false in
/-- `LObjY` abbreviates a term built from `cellLObj`. -/
scoped notation "LObjY" => cellLObj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
  Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
  Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AlphY

set_option hygiene false in
/-- `AlphY` abbreviates a term built from `cellLastAlphabet`. -/
scoped notation "AlphY" => cellLastAlphabet Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
  Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
  Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
  Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AlphY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY

set_option hygiene false in
/-- `EActY` abbreviates a term built from `cellEAct`. -/
scoped notation "EActY" => cellEAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
  Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
  Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CTY

set_option hygiene false in
/-- `CTY` abbreviates a term built from `cellTransport`. -/
scoped notation "CTY" => cellTransport Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CTY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtCY_2

set_option hygiene false in
/-- `ExtCY` abbreviates a term built from `cellExt`. -/
scoped notation "ExtCY" => cellExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
  Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
  Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtCY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagY

set_option hygiene false in
/-- `EDagY` abbreviates a term built from `cellEDag`. -/
scoped notation "EDagY" => cellEDag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotR

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RY

set_option hygiene false in
/-- `RY` abbreviates `onePairRead Y`. -/
scoped notation "RY" => onePairRead Y

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc

set_option hygiene false in
/-- `Cfc` abbreviates `FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R'`. -/
scoped notation "Cfc" => FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R'

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EWY

set_option hygiene false in
/-- `EWY` abbreviates a term built from `ReadWords.Words`. -/
scoped notation "EWY" => ReadWords.Words (ReadWords.extRead (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores.read)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EWY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagCY

set_option hygiene false in
/-- `EDagCY` abbreviates a term built from `cellEDag`. -/
scoped notation "EDagCY" => cellEDag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotR

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftsY_2

set_option hygiene false in
/-- `LiftsY` abbreviates a term built from `cellVacLift`. -/
scoped notation "LiftsY" => cellVacLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftsY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacY

set_option hygiene false in
/-- `VacY` abbreviates a term built from `cellLastVacuum`. -/
scoped notation "VacY" => cellLastVacuum Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d
  Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VIY

set_option hygiene false in
/-- `VIY` abbreviates a term built from `cellJVacIncl`. -/
scoped notation "VIY" => cellJVacIncl Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VIY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EvY

set_option hygiene false in
/-- `EvY` abbreviates a term built from `cellJVacE`. -/
scoped notation "EvY" => cellJVacE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EvY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.padIncl

set_option hygiene false in
/-- `padIncl` abbreviates a term built from `BimCat.cutPairIncl`. -/
scoped notation "padIncl" => BimCat.cutPairIncl (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (carrierData Y.O.res Y.M.L1 (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.L1)).letter
  (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.padIncl

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ShcY_ActcY

set_option hygiene false in
/-- `ActcY` abbreviates a term built from `cellOpenedAct`. -/
scoped notation "ActcY" => cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite

set_option hygiene false in
/-- `ShcY` abbreviates a term built from `pairPreCell`. -/
scoped notation "ShcY" => (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL)
  (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
  (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ShcY_ActcY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RlY

set_option hygiene false in
open scoped ShcY_ActcY in
/-- `RlY` abbreviates a term built from `Decision.Spaces.Words.real`. -/
scoped notation "RlY" => Decision.Spaces.Words.real (ReadWords.extRead (ActcY) (ShcY).read)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RlY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AY

set_option hygiene false in
/-- `AY` abbreviates a term built from `BimCat.cutEnd`. -/
scoped notation "AY" => BimCat.cutEnd (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (carrierData Y.O.res Y.M.L1 (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.L1)).letter
  (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RvY

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory LiftsY_2 «RlY» in
/-- `RvY` abbreviates `RlY ((LiftsY) true).range ⊗ RlY ((LiftsY) false).range`. -/
scoped notation "RvY" => RlY ((LiftsY) true).range ⊗ RlY ((LiftsY) false).range

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RvY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CutY_eY

set_option hygiene false in
/-- `CutY` abbreviates a term built from `BimCat.cutι`. -/
scoped notation "CutY" => BimCat.cutι (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (carrierData Y.O.res Y.M.L1 (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.L1)).letter
  (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

set_option hygiene false in
/-- `eY` abbreviates a term built from `BimCat.centralUnit`. -/
scoped notation "eY" => BimCat.centralUnit (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CutY_eY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.URealY_2

set_option hygiene false in
/-- `URealY` abbreviates a term built from `cellUnitReal`. -/
scoped notation "URealY" => cellUnitReal Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.URealY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WCY

set_option hygiene false in
/-- `WCY` abbreviates a term built from `carrierData`. -/
scoped notation "WCY" => (carrierData Y.O.res Y.M.L1 (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.L1)).letter

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PosEY

set_option hygiene false in
/-- `PosEY` abbreviates a term built from `cellPosE`. -/
scoped notation "PosEY" => cellPosE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PosEY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cSY

set_option hygiene false in
/-- `cSY` abbreviates a term built from `hadamardClassScale`. -/
scoped notation "cSY" => hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
  chartUnitScale (Fin q) pair.leftSupport

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cSY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WI

set_option hygiene false in
/-- `WI` abbreviates `WordIdx (fun _ : Fin (Charged.dLetters period) => q)`. -/
scoped notation "WI" => WordIdx (fun _ : Fin (Charged.dLetters period) => q)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WI

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VpY

set_option hygiene false in
/-- `VpY` abbreviates a term built from `cellJVacPass`. -/
scoped notation "VpY" => cellJVacPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VpY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LamY

set_option hygiene false in
/-- `LamY` abbreviates a term built from `cellLambda`. -/
scoped notation "LamY" => cellLambda Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer
  Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LamY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RCoY

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory ExtCY_2 ShcY_ActcY in
/-- `RCoY` abbreviates a term built from `Decision.Spaces.Words.real`. -/
scoped notation "RCoY" => Decision.Spaces.Words.real (ReadWords.extRead (ActcY) (ShcY).read) (ExtCY).Q.obj ⊗
  Decision.Spaces.Words.real (ReadWords.extRead (ActcY) (ShcY).read) (ExtCY).P.obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RCoY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CrossEY

set_option hygiene false in
/-- `CrossEY` abbreviates a term built from `cellLastCross`. -/
scoped notation "CrossEY" => cellLastCross Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CrossEY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MuCY

set_option hygiene false in
open scoped «CrossEY» ExtCY_2 in
/-- `MuCY` abbreviates `Fine.twistedMul (ExtCY).Q (ExtCY).P (CrossEY)`. -/
scoped notation "MuCY" => Fine.twistedMul (ExtCY).Q (ExtCY).P (CrossEY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MuCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CoY

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory ExtCY_2 in
/-- `CoY` abbreviates `(ExtCY).Q.obj ⊗ (ExtCY).P.obj`. -/
scoped notation "CoY" => (ExtCY).Q.obj ⊗ (ExtCY).P.obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CoY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagCY_2

set_option hygiene false in
open scoped ShcY_ActcY in
/-- `EDagCY` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "EDagCY" => ReadWords.dagger (ReadWords.extRead (ActcY) (ShcY).read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagCY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FullCY

set_option hygiene false in
/-- `FullCY` abbreviates a term built from `cellExtFullAct`. -/
scoped notation "FullCY" => cellExtFullAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
  Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
  Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
  Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FullCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CBaseY

set_option hygiene false in
/-- `CBaseY` abbreviates a term built from `cellLastBase`. -/
scoped notation "CBaseY" => cellLastBase Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
  Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
  Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
  Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CBaseY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRY

set_option hygiene false in
/-- `CRY` abbreviates a term built from `cellLastRead`. -/
scoped notation "CRY" => cellLastRead Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
  Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
  Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRc

set_option hygiene false in
/-- `CRc` abbreviates a term built from `cellRead`. -/
scoped notation "CRc" => cellRead Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AWY

set_option hygiene false in
open scoped «EDagY» «LObjY» in
/-- `AWY` abbreviates `Detectors.Alpha.AWords.dagger (EDagY) (LObjY)`. -/
scoped notation "AWY" => Detectors.Alpha.AWords.dagger (EDagY) (LObjY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AWY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UReal

set_option hygiene false in
/-- `UReal` abbreviates a term built from `cellUnitReal`. -/
scoped notation "UReal" => cellUnitReal Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UReal

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.inclTF

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «UReal» in
/-- `inclTF` abbreviates `((UReal) true).toReal.incl ⊗ₘ ((UReal) false).toReal.incl`. -/
scoped notation "inclTF" => ((UReal) true).toReal.incl ⊗ₘ ((UReal) false).toReal.incl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.inclTF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.probeLetters

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «LObjY» in
/-- `probeLetters` abbreviates a term built from `FreeMonoidalCategory.of`. -/
scoped notation "probeLetters" => (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗
  FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) : Detectors.Alpha.AWords (LObjY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.probeLetters

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XW

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «LObjY» in
/-- `XW` abbreviates `(Y.jRealWord ⊗ Y.jRealWord : Detectors.Alpha.AWords (LObjY))`. -/
scoped notation "XW" => (Y.jRealWord ⊗ Y.jRealWord : Detectors.Alpha.AWords (LObjY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JCY

set_option hygiene false in
/-- `JCY` abbreviates a term built from `cellExtCornerE`. -/
scoped notation "JCY" => cellExtCornerE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FPY

set_option hygiene false in
/-- `FPY` abbreviates a term built from `cellFineProj`. -/
scoped notation "FPY" => cellFineProj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots (C := C)
  (finite := finite)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FPY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SplRY_SplLY

set_option hygiene false in
/-- `SplLY` abbreviates a term built from `Y.M.cellSplitCalALeft`. -/
scoped notation "SplLY" => Y.M.cellSplitCalALeft Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

set_option hygiene false in
/-- `SplRY` abbreviates a term built from `Y.M.cellSplitCalARight`. -/
scoped notation "SplRY" => Y.M.cellSplitCalARight Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SplRY_SplLY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GY_rY_etc

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «JCY» SplRY_SplLY in
/-- `GY` abbreviates a term built from `BimCat.adj`. -/
scoped notation "GY" => (BimCat.adj ((SplRY).j ⊗ₘ (SplLY).j) ≫ ((JCY).iB ⊗ₘ (JCY).iA))

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «UReal» in
/-- `rY` abbreviates a term built from `UReal`. -/
scoped notation "rY" => (((UReal) true).toReal.incl.hom ⊗ₘ ((UReal) false).toReal.incl.hom)

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «UReal» in
/-- `rY'` abbreviates a term built from `BimCat.adj`. -/
scoped notation "rY'" => (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GY_rY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PJY

set_option hygiene false in
open scoped «FPY» in
/-- `PJY` abbreviates `ReadWords.projJ (FPY)`. -/
scoped notation "PJY" => ReadWords.projJ (FPY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PJY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FMulY

set_option hygiene false in
/-- `FMulY` abbreviates a term built from `Y.M.cellFineMul`. -/
scoped notation "FMulY" => Y.M.cellFineMul Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FMulY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.T0Y

set_option hygiene false in
/-- `T0Y` abbreviates a term built from `cellPt`. -/
scoped notation "T0Y" => cellPt Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.T0Y

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.F'Y

set_option hygiene false in
open scoped CategoryTheory «AlphY» «XW» in
/-- `F'Y` abbreviates `(fineChartWord Y ≫ (AlphY).rincl XW)`. -/
scoped notation "F'Y" => (fineChartWord Y ≫ (AlphY).rincl XW)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.F'Y

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.adjTF

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «EDagY» «UReal» in
/-- `adjTF` abbreviates a term built from `EDagY`. -/
scoped notation "adjTF" => (EDagY).adjoint ((UReal) true).toReal.incl ⊗ₘ (EDagY).adjoint ((UReal) false).toReal.incl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.adjTF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostY

set_option hygiene false in
/-- `HostY` abbreviates a term built from `cellLastHostN`. -/
scoped notation "HostY" => cellLastHostN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.etaY

set_option hygiene false in
open scoped ExtCY_2 in
/-- `etaY` abbreviates `Fine.twistedUnit (ExtCY).Q (ExtCY).P`. -/
scoped notation "etaY" => Fine.twistedUnit (ExtCY).Q (ExtCY).P

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.etaY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ιP

set_option hygiene false in
/-- `ιP` abbreviates a term built from `cellHostIncl`. -/
scoped notation "ιP" => cellHostIncl Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ιP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Eb

set_option hygiene false in
/-- `Eb` abbreviates `E`. -/
scoped notation "Eb" => E

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Eb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ib

set_option hygiene false in
open scoped «Eb» in
/-- `Ib` abbreviates a term built from `X.fusedInputsSys`. -/
scoped notation "Ib" => X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL (Eb).readerLaws

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ib

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wb

set_option hygiene false in
open scoped «Eb» in
/-- `Wb` abbreviates a term built from `RecordDatum.WireLetters.toBend`. -/
scoped notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
  (X.fusedWireSys (Eb).srt (Eb).rs (Eb).readerL false)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWb

set_option hygiene false in
open scoped «Eb» in
/-- `hWb` abbreviates a term built from `RecordDatum.WireLetters.Laws.toBend`. -/
scoped notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
  (X.fusedWire_lawsSys (Eb).srt (Eb).rs (Eb).readerL false)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb

set_option hygiene false in
open scoped «Ib» «Wb» in
/-- `Rb` abbreviates `(Ib).datum.adjoinWire (Wb)`. -/
scoped notation "Rb" => (Ib).datum.adjoinWire (Wb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb

set_option hygiene false in
open scoped «Ib» «hWb» in
/-- `lawsb` abbreviates `adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wW

set_option hygiene false in
open scoped «Eb» «Rb» in
/-- `wW` abbreviates a term built from `RecordDatum.wire`. -/
scoped notation "wW" => (RecordDatum.wire (R := X.fusedDatum (Eb)) : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW

set_option hygiene false in
open scoped «Rb» «wW» in
/-- `dW` abbreviates `((Rb).dual wW : Fin (Rb).letters)`. -/
scoped notation "dW" => ((Rb).dual wW : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HW

set_option hygiene false in
open scoped «Rb» «dW» in
/-- `HW` abbreviates a term built from `dW`. -/
scoped notation "HW" => [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.baseW

set_option hygiene false in
open scoped «Ib» «Rb» in
/-- `baseW` abbreviates a term built from `wemb`. -/
scoped notation "baseW" => (wemb ∘ (Ib).datum.smBase : Fin (Ib).datum.slotMatePieces → Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.baseW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rdW

set_option hygiene false in
open scoped «Ib» «Wb» in
/-- `rdW` abbreviates `RecordDatum.wireSmReader (Wb) (Ib).laws`. -/
scoped notation "rdW" => RecordDatum.wireSmReader (Wb) (Ib).laws

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rdW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PckU

set_option hygiene false in
open scoped CategoryTheory «Rb» «dW» «lawsb» «rdW» in
/-- `PckU` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "PckU" => (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (Fl.pieceφ dW hfl a)) ≫
  RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) c₀ (rdW a)) ≫ RecordDatum.wordRd (lawsb) (Fl.pieceφ dW hfl a))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PckU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YP

set_option hygiene false in
open scoped «Rb» «baseW» «dW» in
/-- `YP` abbreviates a term built from `WordIdx`. -/
scoped notation "YP" => WordIdx (Rb).letterDim
  [fusedX (Rb) dW (Fl.side dW (base := baseW) a), fusedY (Rb) dW (Fl.side dW (base := baseW) a)]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ib_2

set_option hygiene false in
open scoped «Eb» in
/-- `Ib` abbreviates a term built from `X.fusedInputsSys`. -/
scoped notation "Ib" => X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL (Eb).readerLaws

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ib_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hflI

set_option hygiene false in
open scoped «Eb» «Ib» Ib_2 in
/-- `hflI` abbreviates a term built from `a`. -/
scoped notation "hflI" => fun (a : Fin (Ib).datum.slotMatePieces) => X.wireFl_of_not_wire R' (Eb)
  (RecordDatum.wemb ((Ib).datum.smBase a)) (RecordDatum.not_wire_wemb ((Ib).datum.smBase a))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hflI

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wb_2

set_option hygiene false in
open scoped «Eb» in
/-- `Wb` abbreviates a term built from `RecordDatum.WireLetters.toBend`. -/
scoped notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
  (X.fusedWireSys (Eb).srt (Eb).rs (Eb).readerL false)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wb_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PcY

set_option hygiene false in
/-- `PcY` abbreviates a term built from `baseCar`. -/
scoped notation "PcY" => baseCar (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer
  (rightFine Y.M Y.xfer))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PcY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.passcY

set_option hygiene false in
open scoped «PcY» in
/-- `passcY` abbreviates a term built from `Fine.passesCarrier_word`. -/
scoped notation "passcY" => Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY)
  (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
  (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
  (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.passcY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BBY

set_option hygiene false in
/-- `BBY` abbreviates a term built from `baseFrameBank`. -/
scoped notation "BBY" => baseFrameBank (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer
  (rightFine Y.M Y.xfer)) Y.xfer C Y.positive Y.conj Y.keep Y.roots finite Y.O.sort

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BBY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RngY

set_option hygiene false in
/-- `RngY` abbreviates a term built from `cellRange`. -/
scoped notation "RngY" => cellRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RngY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellLiftOfExtY

set_option hygiene false in
/-- `cellLiftOfExtY` abbreviates a term built from `cellLiftOfExt`. -/
scoped notation "cellLiftOfExtY" => cellLiftOfExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
  Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellLiftOfExtY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellExtOfCompressY

set_option hygiene false in
/-- `cellExtOfCompressY` abbreviates a term built from `cellExtOfCompress`. -/
scoped notation "cellExtOfCompressY" => cellExtOfCompress Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
  Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellExtOfCompressY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellTransport_cellLiftOfExt_smulY

set_option hygiene false in
/-- `cellTransport_cellLiftOfExt_smulY` abbreviates a term built from `cellTransport_cellLiftOfExt_smul`. -/
scoped notation "cellTransport_cellLiftOfExt_smulY" => cellTransport_cellLiftOfExt_smul Y.M Y.xfer Y.O (corner_one
  Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res
  Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res
  Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
  Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellTransport_cellLiftOfExt_smulY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.realize_cellLiftOfExtY

set_option hygiene false in
/-- `realize_cellLiftOfExtY` abbreviates a term built from `realize_cellLiftOfExt`. -/
scoped notation "realize_cellLiftOfExtY" => realize_cellLiftOfExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg'
  Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res
  Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res
  Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.realize_cellLiftOfExtY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellExtOfCompress_actualY

set_option hygiene false in
/-- `cellExtOfCompress_actualY` abbreviates a term built from `cellExtOfCompress_actual`. -/
scoped notation "cellExtOfCompress_actualY" => cellExtOfCompress_actual Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
  (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
  Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellExtOfCompress_actualY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellExtOfCompress_smul_idemY

set_option hygiene false in
/-- `cellExtOfCompress_smul_idemY` abbreviates a term built from `cellExtOfCompress_smul_idem`. -/
scoped notation "cellExtOfCompress_smul_idemY" => cellExtOfCompress_smul_idem Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
  (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
  Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellExtOfCompress_smul_idemY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cell_wordObj_coisoY

set_option hygiene false in
/-- `cell_wordObj_coisoY` abbreviates a term built from `cell_wordObj_coiso`. -/
scoped notation "cell_wordObj_coisoY" => cell_wordObj_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg'
  Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res
  Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res
  Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cell_wordObj_coisoY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellExt_whiskerLeft_transportY

set_option hygiene false in
/-- `cellExt_whiskerLeft_transportY` abbreviates a term built from `cellExt_whiskerLeft_transport`. -/
scoped notation "cellExt_whiskerLeft_transportY" => cellExt_whiskerLeft_transport Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
  (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
  Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellExt_whiskerLeft_transportY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellExt_whiskerRight_transportY

set_option hygiene false in
/-- `cellExt_whiskerRight_transportY` abbreviates a term built from `cellExt_whiskerRight_transport`. -/
scoped notation "cellExt_whiskerRight_transportY" => cellExt_whiskerRight_transport Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
  (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
  Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cellExt_whiskerRight_transportY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jCY

set_option hygiene false in
open scoped «RngY» in
/-- `jCY` abbreviates `fun a => ((RngY) a).j`. -/
scoped notation "jCY" => fun a => ((RngY) a).j

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DWY

set_option hygiene false in
open scoped «PcY» «passcY» in
/-- `DWY` abbreviates a term built from `Fine.wordData`. -/
scoped notation "DWY" => Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DWY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TrWY

set_option hygiene false in
open scoped «PcY» «passcY» in
/-- `TrWY` abbreviates a term built from `Fine.wordTransport`. -/
scoped notation "TrWY" => Fine.wordTransport Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TrWY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CompY

set_option hygiene false in
open scoped «BBY» «PcY» «passcY» in
/-- `CompY` abbreviates a term built from `FrameBank.compress`. -/
scoped notation "CompY" => FrameBank.compress Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)
  (BBY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CompY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CTinjY

set_option hygiene false in
/-- `CTinjY` abbreviates a term built from `cellTransport_injective`. -/
scoped notation "CTinjY" => cellTransport_injective Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CTinjY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CTcompY

set_option hygiene false in
/-- `CTcompY` abbreviates a term built from `cellTransport_comp`. -/
scoped notation "CTcompY" => cellTransport_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CTcompY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CTadjY

set_option hygiene false in
/-- `CTadjY` abbreviates a term built from `cellTransport_adjoint`. -/
scoped notation "CTadjY" => cellTransport_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CTadjY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LPosY_ArgsY

set_option hygiene false in
/-- `ArgsY` abbreviates `Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)`. -/
scoped notation "ArgsY" => Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)

set_option hygiene false in
/-- `LPosY` abbreviates a term built from `cellLastPos`. -/
scoped notation "LPosY" => cellLastPos Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LPosY_ArgsY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WLY

set_option hygiene false in
/-- `WLY` abbreviates a term built from `carrierData`. -/
scoped notation "WLY" => (carrierData Y.O.res Y.M.L1 (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.L1)).letter

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WLY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.padInclY

set_option hygiene false in
open scoped «WLY» in
/-- `padInclY` abbreviates a term built from `BimCat.cutPairIncl`. -/
scoped notation "padInclY" => BimCat.cutPairIncl (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WLY)
  (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.padInclY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.crLetterY

set_option hygiene false in
/-- `crLetterY` abbreviates a term built from `cell_letter_coiso`. -/
scoped notation "crLetterY" => cell_letter_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.crLetterY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TEY

set_option hygiene false in
/-- `TEY` abbreviates `cellTransportE Y`. -/
scoped notation "TEY" => cellTransportE Y

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TEY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb_2

set_option hygiene false in
open scoped «Eb» in
/-- `Rb` abbreviates `X.bendWireDatum (Eb) false`. -/
scoped notation "Rb" => X.bendWireDatum (Eb) false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb_2

set_option hygiene false in
open scoped «Eb» in
/-- `lawsb` abbreviates `X.bendWireDatum_laws (Eb) false`. -/
scoped notation "lawsb" => X.bendWireDatum_laws (Eb) false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.srcD

set_option hygiene false in
/-- `srcD` abbreviates `OddSupportPair.ShoreMatrices.srcU D`. -/
scoped notation "srcD" => OddSupportPair.ShoreMatrices.srcU D

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.srcD

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KW

set_option hygiene false in
/-- `KW` abbreviates `wholeHostCode Y`. -/
scoped notation "KW" => wholeHostCode Y

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PW

set_option hygiene false in
/-- `PW` abbreviates `hostLetterPassesWhole Y`. -/
scoped notation "PW" => hostLetterPassesWhole Y

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWW

set_option hygiene false in
open scoped «Eb» «HostY» in
/-- `hWW` abbreviates `cellHostWord Y N R' X (Eb) (HostY).obj`. -/
scoped notation "hWW" => cellHostWord Y N R' X (Eb) (HostY).obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eH

set_option hygiene false in
open scoped «Eb» «KW» in
/-- `eH` abbreviates `cellHostE Y N R' X (Eb) hK hO (KW)`. -/
scoped notation "eH" => cellHostE Y N R' X (Eb) hK hO (KW)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mH

set_option hygiene false in
open scoped «Eb» «KW» in
/-- `mH` abbreviates `cellHostMul Y N R' X (Eb) hK hO (KW)`. -/
scoped notation "mH" => cellHostMul Y N R' X (Eb) hK hO (KW)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uH

set_option hygiene false in
open scoped «Eb» «KW» in
/-- `uH` abbreviates `cellHostUnit Y N R' X (Eb) hK hO (KW)`. -/
scoped notation "uH" => cellHostUnit Y N R' X (Eb) hK hO (KW)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rn_2

set_option hygiene false in
open scoped «Eb» in
/-- `Rn` abbreviates `X.adjoinWireDatum (Eb) false`. -/
scoped notation "Rn" => X.adjoinWireDatum (Eb) false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rn_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TPk

set_option hygiene false in
/-- `TPk` abbreviates `typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s))`. -/
scoped notation "TPk" => typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TPk

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.W0

set_option hygiene false in
open scoped «AlphY» «HostY» in
/-- `W0` abbreviates `wireListWord Y ((AlphY).rword (HostY).obj)`. -/
scoped notation "W0" => wireListWord Y ((AlphY).rword (HostY).obj)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.W0

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UL₀

set_option hygiene false in
/-- `UL₀` abbreviates `cellSrcUL Y X`. -/
scoped notation "UL₀" => cellSrcUL Y X

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UL₀

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.p₀

set_option hygiene false in
open scoped «Eb» «KW» «PW» «UL₀» in
/-- `p₀` abbreviates `cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀)`. -/
scoped notation "p₀" => cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.p₀

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.X₀

set_option hygiene false in
open scoped «Eb» «KW» «PW» «UL₀» in
/-- `X₀` abbreviates `cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀)`. -/
scoped notation "X₀" => cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.X₀

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.c₀b

set_option hygiene false in
open scoped «Eb» in
/-- `c₀b` abbreviates `bentCentreCopy0 Y R' X (Eb) hK hO hF`. -/
scoped notation "c₀b" => bentCentreCopy0 Y R' X (Eb) hK hO hF

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.c₀b

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rH

set_option hygiene false in
open scoped «KW» Rn_2 in
/-- `rH` abbreviates a term built from `Rn`. -/
scoped notation "rH" => (Rn).conj (X.ι (KW).b_field.choose * (X.ι (zWordCode Y).b_field.choose)⁻¹)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.s₀b

set_option hygiene false in
open scoped «Eb» «rH» in
/-- `s₀b` abbreviates `bentCentreSupp0 Y R' X (Eb) hK hO hF (rH)`. -/
scoped notation "s₀b" => bentCentreSupp0 Y R' X (Eb) hK hO hF (rH)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.s₀b

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ob

set_option hygiene false in
open scoped «Eb» in
/-- `Ob` abbreviates `bentCellOrbit Y N R' X (Eb)`. -/
scoped notation "Ob" => bentCellOrbit Y N R' X (Eb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ob

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ab

set_option hygiene false in
open scoped «Eb» in
/-- `Ab` abbreviates `bentCentreLabels N R' zs X (Eb)`. -/
scoped notation "Ab" => bentCentreLabels N R' zs X (Eb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ab

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CuI_dW

set_option hygiene false in
open scoped «Eb» in
/-- `CuI` abbreviates a term built from `bentCuI`. -/
scoped notation "CuI" => bentCuI Y Np R' X (Eb) hK hO hN hper hNe hNm hNu zs hZ hF rest

set_option hygiene false in
open scoped «Eb» in
/-- `dW` abbreviates `bentWireDual R' X (Eb)`. -/
scoped notation "dW" => bentWireDual R' X (Eb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CuI_dW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixY_2

set_option hygiene false in
/-- `FixY` abbreviates a term built from `cellLastLift_fix`. -/
scoped notation "FixY" => cellLastLift_fix Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d
  Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutY_2

set_option hygiene false in
/-- `HutY` abbreviates a term built from `cellHut`. -/
scoped notation "HutY" => cellHut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY_2

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 URealY_2 in
/-- `StrandY` abbreviates a term built from `Detectors.Alpha.liftStrand`. -/
scoped notation "StrandY" => Detectors.Alpha.liftStrand (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
  (FixY) (HutY) Y.vacLaw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Bw

set_option hygiene false in
open scoped CuI_dW Rb_2 lawsb_2 in
/-- `Bw` abbreviates a term built from `dW`. -/
scoped notation "Bw" => (⟨[dW, (Rb).dual dW, dW, (Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Bw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BB

set_option hygiene false in
open scoped «Eb» in
/-- `BB` abbreviates a term built from `bentBB`. -/
scoped notation "BB" => bentBB Y Np R' X (Eb) hK hO hN hper hNe hNm hNu zs hZ hF rest

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PhiV

set_option hygiene false in
open scoped «BB» CuI_dW «Eb» «Ob» lawsb_2 in
/-- `PhiV` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "PhiV" => RecordDatum.ocomp (lawsb) (RecordDatum.pairMidO (lawsb) dW (BB).hdd)
  (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) ((BB).chart v false) ((BB).chart v true))
    ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PhiV

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.C₀

set_option hygiene false in
open scoped «AlphY» «Eb» «HostY» in
/-- `C₀ h'` abbreviates a term built from `realMat`. -/
scoped notation "C₀" h':max => realMat Y N R' X (Eb) hK hO (l := []) (l' := (AlphY).rword (HostY).obj)
  (centreCol Y (zWordCode Y) h') (hF.col h')

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.C₀

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.snake_b

set_option hygiene false in
open scoped «Eb» in
/-- `snake_b` abbreviates a term built from `RecordDatum.adjoinWire_snake`. -/
scoped notation "snake_b" => RecordDatum.adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
  (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
    (X.fusedWire_lawsSys (Eb).srt (Eb).rs (Eb).readerL false))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.snake_b

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SWB

set_option hygiene false in
open scoped «Eb» «snake_b» in
/-- `SWB` abbreviates a term built from `RecordDatum.fusedSelfPairing`. -/
scoped notation "SWB" => RecordDatum.fusedSelfPairing (laws := X.bendWireDatum_laws (Eb) false)
  RecordDatum.wireDual (X.bendWirePairD R' (Eb) (snake_b)) (X.bendWirePairW R' (Eb) (snake_b)) true

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SWB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cupW

set_option hygiene false in
open scoped «Eb» lawsb_2 in
/-- `cupW` abbreviates `RecordDatum.ocup (lawsb) (X.cellWireLetter R' (Eb) false)`. -/
scoped notation "cupW" => RecordDatum.ocup (lawsb) (X.cellWireLetter R' (Eb) false)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cupW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BI

set_option hygiene false in
open scoped «BB» in
/-- `BI` abbreviates a term built from `hN`. -/
scoped notation "BI" => (⟨hN, hper, hNe, hNm, hNu, zs, hZ, hF, rest.hcd, rest.hQs, hsym, hcpass, BB, hbp, hbpw, hbp_p⟩ :
  CellBentInputs Y Np R' X E hK hO).data

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BI

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.yE_RCo

set_option hygiene false in
open scoped CuI_dW «PhiV» Rb_2 lawsb_2 in
/-- `yE k` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "yE" k:max => RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) hH.symm rfl (PhiV))
  (RecordDatum.ocomp (lawsb) ((CuI).vacua.Q v k) ((CuI).vacua.unit v))

set_option hygiene false in
open scoped «BB» CuI_dW Rb_2 lawsb_2 in
/-- `RCo k` abbreviates a term built from `RecordDatum.rightCutOp`. -/
scoped notation "RCo" k:max => RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW])
  (X.L.complexEmbedding (cellTurnedScale Y X) • (Rb).unitValC (lawsb)
    (RecordDatum.ocomp (lawsb) (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
      (RecordDatum.otensor (lawsb) (yE k) (RecordDatum.oid (lawsb) [(Rb).dual dW]))))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.yE_RCo

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TLo

set_option hygiene false in
open scoped «BB» CuI_dW Rb_2 lawsb_2 yE_RCo in
/-- `TLo k` abbreviates a term built from `X.L.complexEmbedding`. -/
scoped notation "TLo" k:max => X.L.complexEmbedding (cellTurnedScale Y X) • (Rb).unitValC (lawsb)
  (RecordDatum.ocomp (lawsb) (RecordDatum.rightActD (lawsb) dW (BB).hdd)
    (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW]) (yE k)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TLo

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CopyCoords

set_option hygiene false in
open scoped CuI_dW Rb_2 in
/-- `CopyCoords` abbreviates a term built from `Matrix`. -/
scoped notation "CopyCoords" => Matrix ((Rb).Reg × (WordIdx (Rb).letterDim [dW] ×
  WordIdx (Rb).letterDim [(Rb).dual dW])) ((Rb).Reg × (WordIdx (Rb).letterDim [dW] ×
  WordIdx (Rb).letterDim [(Rb).dual dW])) ℂ

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CopyCoords

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VCo

set_option hygiene false in
open scoped Kronecker Rb_2 in
/-- `VCo` abbreviates `((Rb).leftMulC c₀ ⊗ₖ (A ⊗ₖ Bm)) * Θo`. -/
scoped notation "VCo" => ((Rb).leftMulC c₀ ⊗ₖ (A ⊗ₖ Bm)) * Θo

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VCo

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LX

set_option hygiene false in
open scoped CuI_dW Rb_2 in
/-- `LX T` abbreviates `leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) T`. -/
scoped notation "LX" T:max => leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) T

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HB

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `HB` abbreviates `blockWord Y true ⊗ blockWord Y false`. -/
scoped notation "HB" => blockWord Y true ⊗ blockWord Y false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wT

set_option hygiene false in
/-- `wT` abbreviates `wireListWord Y [true]`. -/
scoped notation "wT" => wireListWord Y [true]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PbS

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «Eb» «HB» Rb_2 «wT» in
/-- `PbS s` abbreviates a term built from `Matrix.of`. -/
scoped notation "PbS" s:max => ((Matrix.of fun z y => pairReadAll Y (cellSideRU Y) (s, z) (s, y)).submatrix
  (cellWordEquiv Y N R' X (Eb) (wT)) (cellWordEquiv Y N R' X (Eb) ((HB) ⊗ (wT)))).submatrix
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hv))
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hu))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PbS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HU

set_option hygiene false in
open scoped CuI_dW Rb_2 in
/-- `HU` abbreviates a term built from `WordIdx`. -/
scoped notation "HU" => WordIdx (Rb).letterDim ((CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PbC

set_option hygiene false in
open scoped CuI_dW «HU» «PbS» Rb_2 in
/-- `PbC s c` abbreviates a term built from `HMul.hMul`. -/
scoped notation "PbC" s:max c:max => HMul.hMul (α := Matrix (WordIdx (Rb).letterDim [dW]) (HU) ℂ)
  (β := Matrix (HU) (WordIdx (Rb).letterDim [dW]) ℂ)
  (γ := Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ) (PbS s) (RecordDatum.colExt [dW] c)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PbC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jk

set_option hygiene false in
open scoped «Ab» «Ob» in
/-- `jk` abbreviates `(Ab).act ((Ob).shift v)⁻¹ k`. -/
scoped notation "jk" => (Ab).act ((Ob).shift v)⁻¹ k

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jk

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Bc

set_option hygiene false in
open scoped Rn_2 «jk» in
/-- `Bc p` abbreviates a term built from `X.L.complexEmbedding`. -/
scoped notation "Bc" p:max => X.L.complexEmbedding (cellBlockRoot Y X * (hF.vec p.1 p.2).choose) •
  ((Rn).rightMul (fun t => (hF.image (jk) p.1 t).choose)).map X.L.complexEmbedding

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Bc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cc

set_option hygiene false in
open scoped «AlphY» «Eb» «HostY» Rb_2 «cw» in
/-- `Cc p s` abbreviates a term built from `Matrix.of`. -/
scoped notation "Cc" p:max s:max => Matrix.of fun
  (z : WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
  (_ : WordIdx (Rb).letterDim []) =>
  (zWordCode Y).rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X (Eb) ((AlphY).rword (HostY).obj) z) p.2

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.αv_βv_etc

set_option hygiene false in
open scoped Kronecker Rb_2 in
/-- `Mv` abbreviates `(Rb).leftMulC c₀ ⊗ₖ (A ⊗ₖ Bm)`. -/
scoped notation "Mv" => (Rb).leftMulC c₀ ⊗ₖ (A ⊗ₖ Bm)

set_option hygiene false in
open scoped Rn_2 «jk» in
/-- `Rrv` abbreviates a term built from `h`. -/
scoped notation "Rrv" => fun h : (zWordCode Y).codeR.H =>
  ((Rn).rightMul (fun t => (hF.image (jk) h t).choose)).map X.L.complexEmbedding

set_option hygiene false in
/-- `wv` abbreviates a term built from `p`. -/
scoped notation "wv" => fun p : (zWordCode Y).codeR.H × (zWordCode Y).codeR.H =>
  X.L.complexEmbedding (cellBlockRoot Y X * (hF.vec p.1 p.2).choose)

set_option hygiene false in
open scoped «Ob» Rb_2 in
/-- `αv` abbreviates `((Rb).slotAction ((Ob).shift v)).map X.L.complexEmbedding`. -/
scoped notation "αv" => ((Rb).slotAction ((Ob).shift v)).map X.L.complexEmbedding

set_option hygiene false in
open scoped «Ob» Rb_2 in
/-- `βv` abbreviates `((Rb).slotAction ((Ob).shift v)⁻¹).map X.L.complexEmbedding`. -/
scoped notation "βv" => ((Rb).slotAction ((Ob).shift v)⁻¹).map X.L.complexEmbedding

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.αv_βv_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Qv

set_option hygiene false in
open scoped «AlphY» «Eb» «HostY» «PbC» Rb_2 «cw» in
/-- `Qv` abbreviates a term built from `h'`. -/
scoped notation "Qv" => fun (h' : (zWordCode Y).codeR.H) (s : oneSlotPt S) =>
  PbC s (Matrix.of fun
    (z : WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
    (_ : WordIdx (Rb).letterDim []) =>
      (zWordCode Y).rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X (Eb) ((AlphY).rword (HostY).obj) z) h')

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Qv

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Y2_Y12

set_option hygiene false in
open scoped CuI_dW Rb_2 in
/-- `Y12` abbreviates a term built from `WordIdx`. -/
scoped notation "Y12" => WordIdx (Rb).letterDim [dW] × WordIdx (Rb).letterDim [(Rb).dual dW]

set_option hygiene false in
open scoped CuI_dW Rb_2 in
/-- `Y2` abbreviates `WordIdx (Rb).letterDim [(Rb).dual dW]`. -/
scoped notation "Y2" => WordIdx (Rb).letterDim [(Rb).dual dW]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Y2_Y12

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Y1

set_option hygiene false in
open scoped CuI_dW Rb_2 in
/-- `Y1` abbreviates `WordIdx (Rb).letterDim [dW]`. -/
scoped notation "Y1" => WordIdx (Rb).letterDim [dW]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Y1

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.x2

set_option hygiene false in
open scoped CuI_dW Rb_2 in
/-- `x2` abbreviates `[dW, (Rb).dual dW]`. -/
scoped notation "x2" => [dW, (Rb).dual dW]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.x2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.S0u_S0L_etc

set_option hygiene false in
open scoped CuI_dW Rb_2 in
/-- `S0u` abbreviates `[(Rb).dual dW] ++ (CuI).vacua.host v`. -/
scoped notation "S0u" => [(Rb).dual dW] ++ (CuI).vacua.host v

set_option hygiene false in
open scoped «BB» CuI_dW «Eb» Rb_2 lawsb_2 in
/-- `S0L` abbreviates a term built from `RecordDatum.ocast`. -/
scoped notation "S0L" => RecordDatum.ocast (Rb) (u' := S0u) (by rw [hH]; rfl) rfl
      (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb)
        (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
        (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO false) (RecordDatum.oid (lawsb) [(Rb).dual dW])))
          (RecordDatum.oadj (lawsb) (cellBlockPass Y N R' X (Eb) hK hO false false)))
        (RecordDatum.otensor (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb)
            (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
            (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO true)
              (RecordDatum.oid (lawsb) [(Rb).dual dW])))
            (RecordDatum.oadj (lawsb) (cellBlockPass Y N R' X (Eb) hK hO true false)))
          (RecordDatum.oid (lawsb) [dW, (Rb).dual dW, dW, (Rb).dual dW])) :
        (Rb).OMap (([(Rb).dual dW] ++ [dW, (Rb).dual dW, dW, (Rb).dual dW]) ++ [dW, (Rb).dual dW, dW, (Rb).dual dW])
          [(Rb).dual dW])

set_option hygiene false in
open scoped CuI_dW «eH» lawsb_2 «p₀» «x2» in
/-- `G2` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "G2" => RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW]) (S0L))
  (RecordDatum.letterCable (lawsb) (eH) (p₀) (x2))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.S0u_S0L_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eJ

set_option hygiene false in
open scoped CuI_dW Rb_2 in
/-- `eJ` abbreviates `(appendEquiv (Rb).letterDim [dW] [(Rb).dual dW]).symm`. -/
scoped notation "eJ" => (appendEquiv (Rb).letterDim [dW] [(Rb).dual dW]).symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eJ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QJ

set_option hygiene false in
open scoped «AlphY» CuI_dW «Eb» «HostY» Rb_2 «cw» «eJ» «x2» in
/-- `QJ` abbreviates a term built from `h'`. -/
scoped notation "QJ" => fun (h' : (zWordCode Y).codeR.H) (s : oneSlotPt S) =>
  (HMul.hMul (α := Matrix (WordIdx (Rb).letterDim (x2))
      (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ)
    (β := Matrix (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2)))
      (WordIdx (Rb).letterDim (x2)) ℂ)
    (γ := Matrix (WordIdx (Rb).letterDim (x2)) (WordIdx (Rb).letterDim (x2)) ℂ) (PG₂ s)
    (RecordDatum.colExt (x2) (Matrix.of fun
      (z : WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
      (_ : WordIdx (Rb).letterDim []) =>
        (zWordCode Y).rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X (Eb) ((AlphY).rword (HostY).obj) z)
          h'))).submatrix (eJ) (eJ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QJ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JCY_2

set_option hygiene false in
open scoped «RngY» in
/-- `JCY` abbreviates `ExtCoiso (fun a => ((RngY) a).j)`. -/
scoped notation "JCY" => ExtCoiso (fun a => ((RngY) a).j)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JCY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Unit₀Y

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 «UReal» «VacY» in
/-- `Unit₀Y` abbreviates a term built from `Detectors.Alpha.liftHostUnit₀`. -/
scoped notation "Unit₀Y" => Detectors.Alpha.liftHostUnit₀ (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (LiftsY) (fun k => ((UReal) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Unit₀Y

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Mul₀Y

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 «UReal» «VacY» in
/-- `Mul₀Y` abbreviates a term built from `Detectors.Alpha.liftHostMul₀`. -/
scoped notation "Mul₀Y" => Detectors.Alpha.liftHostMul₀ (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (LiftsY) (fun k => ((UReal) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Mul₀Y

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WAY

set_option hygiene false in
open scoped ExtCY_2 «RngY» «YB» in
/-- `WAY` abbreviates a term built from `wireAppendEquiv`. -/
scoped notation "WAY" => wireAppendEquiv (ExtCY) (YB) (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WAY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb_3

set_option hygiene false in
/-- `Rb` abbreviates `X.bendWireDatum E false`. -/
scoped notation "Rb" => X.bendWireDatum E false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb_3

set_option hygiene false in
/-- `lawsb` abbreviates `X.bendWireDatum_laws E false`. -/
scoped notation "lawsb" => X.bendWireDatum_laws E false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Mul₀Y_2

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 URealY_2 «VacY» in
/-- `Mul₀Y` abbreviates a term built from `Detectors.Alpha.liftHostMul₀`. -/
scoped notation "Mul₀Y" => Detectors.Alpha.liftHostMul₀ (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Mul₀Y_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Unit₀Y_2

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 URealY_2 «VacY» in
/-- `Unit₀Y` abbreviates a term built from `Detectors.Alpha.liftHostUnit₀`. -/
scoped notation "Unit₀Y" => Detectors.Alpha.liftHostUnit₀ (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Unit₀Y_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CHPY

set_option hygiene false in
/-- `CHPY` abbreviates a term built from `cellHostPass`. -/
scoped notation "CHPY" => cellHostPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CHPY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BraidedY

set_option hygiene false in
/-- `BraidedY` abbreviates a term built from `cellLastBraidedN`. -/
scoped notation "BraidedY" => cellLastBraidedN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BraidedY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PFB_WFPB_etc

set_option hygiene false in
open scoped «Eb» in
/-- `CLB` abbreviates a term built from `RecordCodeLegs.ofSlots`. -/
scoped notation "CLB" => RecordCodeLegs.ofSlots (X.bendWireDatum (Eb) false) (le_refl _)
  (X.bendWireDatum_laws (Eb) false)

set_option hygiene false in
/-- `PFB` abbreviates a term built from `Np.bendWirePhysFrame`. -/
scoped notation "PFB" => Np.bendWirePhysFrame R' cell.xfer cell.roots C cell.conj cell.keep X E false

set_option hygiene false in
/-- `WFPB` abbreviates a term built from `Np.bendWireFramePlacement`. -/
scoped notation "WFPB" => Np.bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false

set_option hygiene false in
open scoped «Eb» in
/-- `qB` abbreviates `(X.bendWireDatum (Eb) false).slotWidth`. -/
scoped notation "qB" => (X.bendWireDatum (Eb) false).slotWidth

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PFB_WFPB_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hbW_hιW

set_option hygiene false in
open scoped «Ib» in
/-- `hbW` abbreviates `RecordDatum.wemb_smBase_smSlotPiece (R := (Ib).datum)`. -/
scoped notation "hbW" => RecordDatum.wemb_smBase_smSlotPiece (R := (Ib).datum)

set_option hygiene false in
open scoped «Ib» «hWb» in
/-- `hιW` abbreviates `RecordDatum.heq_wireSmReader_smSlotPiece (Ib).laws (hWb)`. -/
scoped notation "hιW" => RecordDatum.heq_wireSmReader_smSlotPiece (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hbW_hιW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tyK

set_option hygiene false in
open scoped «rdW» in
/-- `tyK` abbreviates a term built from `B.Cw.vacua.cornerTy`. -/
scoped notation "tyK" => B.Cw.vacua.cornerTy (rdW) c₀ (B.pieceTy hP hc hζ) (B.cornerType hc)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tyK

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Pck

set_option hygiene false in
open scoped CategoryTheory «Rb» «dW» «lawsb» «rdW» in
/-- `Pck a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "Pck" a:max => (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
  RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) c₀ (rdW a)) ≫ RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl a))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Pck

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Zb_sd

set_option hygiene false in
open scoped «Rb» «dW» «lawsb» in
/-- `Zb s` abbreviates a term built from `RecordDatum.fusedX`. -/
scoped notation "Zb" s:max => (⟨[RecordDatum.fusedX (Rb) dW s, RecordDatum.fusedY (Rb) dW s]⟩ :
  RecordDatum.WordCat (lawsb))

set_option hygiene false in
open scoped «baseW» «dW» in
/-- `sd a` abbreviates `B.Fl.side dW (base := baseW) a`. -/
scoped notation "sd" a:max => B.Fl.side dW (base := baseW) a

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Zb_sd

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PHv

set_option hygiene false in
open scoped «dW» in
/-- `PHv v` abbreviates `B.Cw.vacua.hostSelfPairing dW P₁ P₂ v B.hH`. -/
scoped notation "PHv" v:max => B.Cw.vacua.hostSelfPairing dW P₁ P₂ v B.hH

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PHv

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mv

set_option hygiene false in
open scoped «Ib» «tyK» in
/-- `mv` abbreviates `(tyK ((Ib).datum.smMateAt b j)).1`. -/
scoped notation "mv" => (tyK ((Ib).datum.smMateAt b j)).1

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mv

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.sm

set_option hygiene false in
open scoped «Ib» Zb_sd in
/-- `sm` abbreviates `sd ((Ib).datum.smMateAt b j)`. -/
scoped notation "sm" => sd ((Ib).datum.smMateAt b j)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.sm

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.pj_mj

set_option hygiene false in
open scoped «Ib» in
/-- `mj` abbreviates `(Ib).datum.smMateAt b j`. -/
scoped notation "mj" => (Ib).datum.smMateAt b j

set_option hygiene false in
open scoped «Ib» in
/-- `pj` abbreviates `(Ib).datum.smPieceAt b (some j)`. -/
scoped notation "pj" => (Ib).datum.smPieceAt b (some j)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.pj_mj

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NYD

set_option hygiene false in
/-- `NYD` abbreviates `openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L`. -/
scoped notation "NYD" => openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NYD

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eID_embD_etc

set_option hygiene false in
open scoped «CBaseY» «NYD» in
/-- `aW` abbreviates a term built from `Word.tensor`. -/
scoped notation "aW" => Word.tensor pw (FrameChain.newCellWord S.outer (NYD).G (NYD).mixed Cd
  (fun t => (CBaseY) (sc t).U))

set_option hygiene false in
open scoped «Eb» «NYD» in
/-- `cwd` abbreviates `cellWord Y (NYD) R' X (Eb)`. -/
scoped notation "cwd" => cellWord Y (NYD) R' X (Eb)

set_option hygiene false in
open scoped «Eb» «NYD» in
/-- `cwe` abbreviates `cellWordEquiv Y (NYD) R' X (Eb)`. -/
scoped notation "cwe" => cellWordEquiv Y (NYD) R' X (Eb)

set_option hygiene false in
/-- `eID` abbreviates `Y.sortsCoordsD hper sc kc Dd`. -/
scoped notation "eID" => Y.sortsCoordsD hper sc kc Dd

set_option hygiene false in
/-- `embD` abbreviates `fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb`. -/
scoped notation "embD" => fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eID_embD_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DL

set_option hygiene false in
/-- `DL` abbreviates `({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true)`. -/
scoped notation "DL" => ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RLaws_2

set_option hygiene false in
open scoped «Eb» in
/-- `RLaws` abbreviates `X.adjoinWireDatum_laws (Eb) false`. -/
scoped notation "RLaws" => X.adjoinWireDatum_laws (Eb) false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RLaws_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAY

set_option hygiene false in
open scoped «CBaseY» «NYD» «YB» in
/-- `TAY` abbreviates a term built from `Fine.wordTy`. -/
scoped notation "TAY" => Fine.wordTy (YB) (FrameChain.newCellWord S.outer (NYD).G (NYD).mixed Cd
  (fun t => (CBaseY) (sc t).U))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Xc

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `Xc x` abbreviates `Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))`. -/
scoped notation "Xc" x:max => Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Xc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wv

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `Wv V` abbreviates `Fine.wordTy (YB) ((CBaseY) V)`. -/
scoped notation "Wv" V:max => Fine.wordTy (YB) ((CBaseY) V)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wv

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FExtY

set_option hygiene false in
/-- `FExtY` abbreviates a term built from `famExt`. -/
scoped notation "FExtY" => famExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FExtY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FSidesY

set_option hygiene false in
/-- `FSidesY` abbreviates a term built from `famSides`. -/
scoped notation "FSidesY" => famSides Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FSidesY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FUnitY

set_option hygiene false in
/-- `FUnitY` abbreviates a term built from `famUnitReal`. -/
scoped notation "FUnitY" => famUnitReal Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FUnitY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVacY

set_option hygiene false in
/-- `FVacY` abbreviates a term built from `famVacLift`. -/
scoped notation "FVacY" => famVacLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (cellPair₀ Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVacY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FRngY

set_option hygiene false in
/-- `FRngY` abbreviates a term built from `famRangeM`. -/
scoped notation "FRngY" => famRangeM Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FRngY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FAlphY

set_option hygiene false in
/-- `FAlphY` abbreviates a term built from `famVacAlphabet`. -/
scoped notation "FAlphY" => famVacAlphabet Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FAlphY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FObjY

set_option hygiene false in
open scoped «FExtY» «FSidesY» «FVacY» in
/-- `FObjY` abbreviates a term built from `Detectors.Alpha.lobj`. -/
scoped notation "FObjY" => Detectors.Alpha.lobj (D := FExtY) (S := FSidesY) (side := id) (FVacY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FObjY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FFixY

set_option hygiene false in
/-- `FFixY` abbreviates a term built from `famVacLift_fix`. -/
scoped notation "FFixY" => famVacLift_fix Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (cellPair₀ Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FFixY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FHutY

set_option hygiene false in
/-- `FHutY` abbreviates a term built from `famHut`. -/
scoped notation "FHutY" => famHut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FHutY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FLawY

set_option hygiene false in
/-- `FLawY` abbreviates a term built from `famVacLift_anchorLaw`. -/
scoped notation "FLawY" => famVacLift_anchorLaw Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec   Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (cellPair₀ Y) Y.lxfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FLawY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FFamY

set_option hygiene false in
open scoped «FExtY» «FFixY» «FHutY» «FLawY» «FSidesY» «FUnitY» «FVacY» in
/-- `FFamY` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "FFamY" => Detectors.Alpha.liftFamily (D := FExtY) (S := FSidesY) (side := id)
  (fun k => ((FUnitY) k).toReal) (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract)
  (FFixY) (FHutY) (FLawY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FFamY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FBWY

set_option hygiene false in
open scoped «FRngY» in
/-- `FBWY` abbreviates a term built from `ReadWords.baseWord`. -/
scoped notation "FBWY" => ReadWords.baseWord (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FBWY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FJCY

set_option hygiene false in
open scoped «FRngY» in
/-- `FJCY` abbreviates `ExtCoiso (fun a => ((FRngY) a).j)`. -/
scoped notation "FJCY" => ExtCoiso (fun a => ((FRngY) a).j)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FJCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FWAY

set_option hygiene false in
open scoped «FExtY» «FRngY» «YB» in
/-- `FWAY` abbreviates a term built from `wireAppendEquiv`. -/
scoped notation "FWAY" => wireAppendEquiv (FExtY) (YB) (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FWAY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FBaseY

set_option hygiene false in
/-- `FBaseY` abbreviates `copyBase Y`. -/
scoped notation "FBaseY" => copyBase Y

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FBaseY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FCTY

set_option hygiene false in
/-- `FCTY` abbreviates `copyTransport Y`. -/
scoped notation "FCTY" => copyTransport Y

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FCTY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FYw

set_option hygiene false in
open scoped «FBaseY» «YB» in
/-- `FYw[ U ]` abbreviates `Fine.wordTy (YB) ((FBaseY) U)`. -/
scoped notation "FYw[" U "]" => Fine.wordTy (YB) ((FBaseY) U)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FYw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FXl

set_option hygiene false in
/-- `FXl[ x ]` abbreviates `copyLiftLetter Y x`. -/
scoped notation "FXl[" x "]" => copyLiftLetter Y x

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FXl

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.passcY_2

set_option hygiene false in
/-- `passcY` abbreviates a term built from `Fine.passesCarrier_word`. -/
scoped notation "passcY" => Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _
  (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.passcY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jFY_FDagY_etc

set_option hygiene false in
open scoped «FRngY» in
/-- `FActY` abbreviates a term built from `ReadWords.extAct`. -/
scoped notation "FActY" => ReadWords.extAct (Y.M.pairFam Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)).toShores.read
  (fun a => ((FRngY) a).base) (fun a => ((FRngY) a).j) (fun a => ((FRngY) a).iso) (fun a => ((FRngY) a).proj)

set_option hygiene false in
open scoped «BBY» «PcY» passcY_2 in
/-- `FCmpY` abbreviates a term built from `FrameBank.compress`. -/
scoped notation "FCmpY" => FrameBank.compress Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) (BBY)

set_option hygiene false in
/-- `FDagY` abbreviates a term built from `BimCat.bimMonoidalDagger`. -/
scoped notation "FDagY" => BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))

set_option hygiene false in
/-- `FEDagY` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "FEDagY" => ReadWords.dagger (ReadWords.extRead (pairAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (Y.M.pairFam Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv)).toShores.read) (FDagY)

set_option hygiene false in
open scoped «PcY» passcY_2 in
/-- `FWIsoY` abbreviates a term built from `Fine.wordIso`. -/
scoped notation "FWIsoY" => Fine.wordIso Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)

set_option hygiene false in
open scoped «FRngY» in
/-- `jFY` abbreviates `fun a => ((FRngY) a).j`. -/
scoped notation "jFY" => fun a => ((FRngY) a).j

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jFY_FDagY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KB

set_option hygiene false in
/-- `KB` abbreviates `adjoinedSort S.outer Y.O (Fintype.card {a // Cd.RankZero a})`. -/
scoped notation "KB" => adjoinedSort S.outer Y.O (Fintype.card {a // Cd.RankZero a})

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XL_AD_etc

set_option hygiene false in
open scoped «TAY» in
/-- `AD` abbreviates a term built from `a`. -/
scoped notation "AD" => ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true) × (TAY)

set_option hygiene false in
open scoped «CBaseY» «PcY» eID_embD_etc in
/-- `PaV` abbreviates a term built from `Fine.wordCar`. -/
scoped notation "PaV" => (Fine.wordCar (PcY) (aW)).tensor (Fine.wordCar (PcY) ((CBaseY) V))

set_option hygiene false in
open scoped Kronecker «TAY» in
/-- `VwA` abbreviates `(pin ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * Dm`. -/
scoped notation "VwA" => (pin ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * Dm

set_option hygiene false in
open scoped «CBaseY» «NYD» «PcY» eID_embD_etc in
/-- `XL` abbreviates a term built from `FrameChain.adjoinedLift`. -/
scoped notation "XL" => FrameChain.adjoinedLift S.outer (NYD).G (NYD).mixed Cd Y.O (PcY) (embD)
  (fun t => (CBaseY) (sc t).U) (eID) Gm

set_option hygiene false in
open scoped «TAY» «Wv» in
/-- `XS` abbreviates a term built from `XL`. -/
scoped notation "XS" => (XL).submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))
  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XL_AD_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GW

set_option hygiene false in
open scoped «FBWY» «FExtY» «YB» in
/-- `GW` abbreviates `fun T => Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T))`. -/
scoped notation "GW" => fun T => Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FId

set_option hygiene false in
open scoped «FObjY» in
/-- `FId[ U ]` abbreviates `@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _ U`. -/
scoped notation "FId[" U "]" => @CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _ U

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FId

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SwD_pD_etc

set_option hygiene false in
/-- `HC1` abbreviates a term built from `t`. -/
scoped notation "HC1" => fun t => (hch t).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

set_option hygiene false in
/-- `HC2` abbreviates a term built from `t`. -/
scoped notation "HC2" => fun t => (hch t).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)

set_option hygiene false in
open scoped «CBaseY» «NYD» in
/-- `aWP` abbreviates a term built from `Word.tensor`. -/
scoped notation "aWP" => Word.tensor (pinWord (Fintype.card {a // ¬ Cd.RankZero a}))
  (FrameChain.newCellWord S.outer (NYD).G (NYD).mixed Cd (fun t => (CBaseY) (sc t).U))

set_option hygiene false in
open scoped «CBaseY» «PcY» in
/-- `PaVP` abbreviates a term built from `Fine.wordCar`. -/
scoped notation "PaVP" => (Fine.wordCar (PcY) (aWP)).tensor (Fine.wordCar (PcY) ((CBaseY) V))

set_option hygiene false in
/-- `SwD` abbreviates `fun t => (sc t).U`. -/
scoped notation "SwD" => fun t => (sc t).U

set_option hygiene false in
open scoped Kronecker «TAY» in
/-- `VwAP` abbreviates `(dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * Dm`. -/
scoped notation "VwAP" => (dPinPow Y (Cd := Cd) ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) * Dm

set_option hygiene false in
/-- `c0` abbreviates `sortedJoin S.outer Y.O Cd.RankZero cB (fun _ => cellPair₀ Y)`. -/
scoped notation "c0" => sortedJoin S.outer Y.O Cd.RankZero cB (fun _ => cellPair₀ Y)

set_option hygiene false in
/-- `pD` abbreviates `Fintype.card {a // ¬ Cd.RankZero a}`. -/
scoped notation "pD" => Fintype.card {a // ¬ Cd.RankZero a}

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SwD_pD_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PrX_NN_etc

set_option hygiene false in
open scoped Kronecker SwD_pD_etc «TAY» «Wv» «YB» in
/-- `ChainOf g` abbreviates a term built from `Fine.midPinChain`. -/
scoped notation "ChainOf" g:max => ((Fine.midPinChain (Y.M.wireCut Y.O 1) pD g).submatrix
  (Prod.map id (pinWordEquiv Y pD)) id ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ)).submatrix
  (fun r : Fin Y.O.k × ((Fine.wordTy (YB) (pinWord pD) × TAY) × Wv V) => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id

set_option hygiene false in
open scoped Kronecker «TAY» «Wv» in
/-- `NN cD` abbreviates a term built from `Matrix`. -/
scoped notation "NN" cD:max => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((dPinPow Y (Cd := Cd) ⊗ₖ
  (1 : Matrix (TAY) (TAY) ℂ)) ⊗ₖ (1 : Matrix (Wv V) (Wv V) ℂ))) *
  sortedTailMerge S.outer Y.O Cd.RankZero (TAY) (Wv V) cD

set_option hygiene false in
open scoped CategoryTheory «NYD» SwD_pD_etc in
/-- `PiU` abbreviates a term built from `copyTransport`. -/
scoped notation "PiU" => (copyTransport Y (𝟙 (cellPinU Y (NYD) Sw' pD (c0) V))).submatrix
  (Prod.map id (cellPinUEquiv Y (NYD) (SwD) Sw' pD (c0) V hr).symm)
  (Prod.map id (cellPinUEquiv Y (NYD) (SwD) Sw' pD (c0) V hr).symm)

set_option hygiene false in
open scoped CategoryTheory «NYD» SwD_pD_etc in
/-- `PrX` abbreviates a term built from `copyTransport`. -/
scoped notation "PrX" => (copyTransport Y (𝟙 (cellPinX Y (NYD) Sw' (c0) V))).submatrix
  (Prod.map id (cellPinKappa Y (NYD) (SwD) Sw' (c0) V hr).symm)
  (Prod.map id (cellPinKappa Y (NYD) (SwD) Sw' (c0) V hr).symm)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PrX_NN_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IPr_JwR

set_option hygiene false in
open scoped «CBaseY» «NYD» «PcY» eID_embD_etc in
/-- `IPr` abbreviates a term built from `FrameChain.adjoinedPresent`. -/
scoped notation "IPr" => FrameChain.adjoinedPresent S.outer (NYD).G (NYD).mixed Cd Y.O (PcY) (embD)
  (fun t => (CBaseY) (sc t).U) (eID)

set_option hygiene false in
open scoped «NYD» in
/-- `JwR` abbreviates `FrameChain.Jw S.outer (NYD).G (NYD).mixed Cd R'`. -/
scoped notation "JwR" => FrameChain.Jw S.outer (NYD).G (NYD).mixed Cd R'

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IPr_JwR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.αS

set_option hygiene false in
open scoped «DL» «KB» «TAY» in
/-- `αS` abbreviates a term built from `Equiv.prodAssoc`. -/
scoped notation "αS" => (Equiv.prodAssoc (S.outer.Tup (KB)) (DL) (TAY)).symm.trans
  (((adjoinedSplit S.outer Y.O (card_sorted_add Cd.RankZero).symm).trans
    ((Equiv.refl _).prodCongr (sortedTailEquiv S.outer Cd.RankZero))).symm.prodCongr (Equiv.refl (TAY)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.αS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.γS

set_option hygiene false in
open scoped «DL» «TAY» in
/-- `γS` abbreviates a term built from `Equiv.prodAssoc`. -/
scoped notation "γS" => (Equiv.prodAssoc (Fin Y.O.k × ({a // Cd.RankZero a} → S.outer.X false × S.outer.X true))
  (DL) (TAY)).symm.trans ((sortedColEquiv Cd.RankZero (S.outer.X false × S.outer.X true) Y.O.k).symm.prodCongr
    (Equiv.refl (TAY)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.γS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VL

set_option hygiene false in
/-- `VL` abbreviates a term built from `cellVacLift`. -/
scoped notation "VL" => cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UVF

set_option hygiene false in
/-- `UVF` abbreviates a term built from `cellVacUFalse`. -/
scoped notation "UVF" => cellVacUFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UVF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UVT

set_option hygiene false in
/-- `UVT` abbreviates a term built from `cellVacUTrue`. -/
scoped notation "UVT" => cellVacUTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UVT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Vp

set_option hygiene false in
/-- `Vp` abbreviates a term built from `cellJVacPass`. -/
scoped notation "Vp" => cellJVacPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Vp

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Lam

set_option hygiene false in
/-- `Lam` abbreviates a term built from `cellLambda`. -/
scoped notation "Lam" => cellLambda M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Lam

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.kk

set_option hygiene false in
/-- `kk` abbreviates `cellJk M d * cellJk M d`. -/
scoped notation "kk" => cellJk M d * cellJk M d

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.kk

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.endW

set_option hygiene false in
/-- `endW` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "endW" => (InducedCategory.homMk (cellEndCutPass Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos) :
  Y.probeWord ⟶ Y.probeWord)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.endW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DtS

set_option hygiene false in
/-- `DtS` abbreviates a term built from `cellCodes`. -/
scoped notation "DtS" => cellCodes Y (Y.sortsLeftD hper (Y.cellSorts Hg Hz comp) kc Dd)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DtS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AH

set_option hygiene false in
open scoped «DtS» in
/-- `AH` abbreviates a term built from `centreHeadAct`. -/
scoped notation "AH" => centreHeadAct (Dt := DtS) rfl (centreKappa Y) (zWordCode Y).eOf

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KZ

set_option hygiene false in
open scoped «DtS» in
/-- `KZ` abbreviates a term built from `openedNewCodes`. -/
scoped notation "KZ" => (openedNewCodes (DtS) L).family.code (Sum.inr RNatSort.centre)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PFB_qB_etc

set_option hygiene false in
open scoped «Ib» «Wb» «hWb» in
/-- `CLB` abbreviates a term built from `RecordCodeLegs.ofSlots`. -/
scoped notation "CLB" => RecordCodeLegs.ofSlots ((Ib).datum.adjoinWire (Wb)) (le_refl _)
  (RecordDatum.adjoinWire_laws (Ib).laws (hWb))

set_option hygiene false in
/-- `PFB` abbreviates a term built from `Np.bendAdjoinPhysFrame`. -/
scoped notation "PFB" => Np.bendAdjoinPhysFrame R' cell.xfer cell.roots C cell.conj cell.keep X E false

set_option hygiene false in
open scoped «Ib» «Wb» in
/-- `qB` abbreviates `((Ib).datum.adjoinWire (Wb)).slotWidth`. -/
scoped notation "qB" => ((Ib).datum.adjoinWire (Wb)).slotWidth

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PFB_qB_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tyKm

set_option hygiene false in
open scoped «rdW» in
/-- `tyKm a` abbreviates `B.Cw.vacua.cornerTy (rdW) e (tyM e he) (B.cornerType hc) a`. -/
scoped notation "tyKm" a:max => B.Cw.vacua.cornerTy (rdW) e (tyM e he) (B.cornerType hc) a

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tyKm

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Pf

set_option hygiene false in
open scoped «Rb» «baseW» «dW» «lawsb» in
/-- `Pf a` abbreviates a term built from `RecordDatum.fusedX`. -/
scoped notation "Pf" a:max => (⟨[RecordDatum.fusedX (Rb) dW (B.Fl.side dW (base := baseW) a),
  RecordDatum.fusedY (Rb) dW (B.Fl.side dW (base := baseW) a)]⟩ : RecordDatum.WordCat (lawsb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Pf

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.κc

set_option hygiene false in
open scoped «lawsb» in
/-- `κc` abbreviates a term built from `Y`. -/
scoped notation "κc" => fun Y : RecordDatum.WordCat (lawsb) =>
  Chains.unitLeft (RecordDatum.wordCentral (lawsb) (B.cornerInc_letterCentral hc).1) Y

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.κc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MLt_MRt

set_option hygiene false in
open scoped «baseW» «dW» «lawsb» in
/-- `MLt t a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "MLt" t:max a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ (t).1 (t).2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

set_option hygiene false in
open scoped «baseW» «dW» «lawsb» in
/-- `MRt t a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "MRt" t:max a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ (t).1 (t).2.2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MLt_MRt

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tyC

set_option hygiene false in
open scoped «rdW» in
/-- `tyC t a` abbreviates `B.Cw.vacua.cornerTy (rdW) c (t) (B.cornerType hc) a`. -/
scoped notation "tyC" t:max a:max => B.Cw.vacua.cornerTy (rdW) c (t) (B.cornerType hc) a

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tyC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PckZ

set_option hygiene false in
open scoped CategoryTheory «Rb» «dW» «lawsb» «rdW» in
/-- `PckZ z a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "PckZ" z:max a:max =>
  (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
    RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) z (rdW a)) ≫ RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl a))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PckZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NN

set_option hygiene false in
/-- `NN` abbreviates `openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L`. -/
scoped notation "NN" => openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NN

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DtD

set_option hygiene false in
/-- `DtD` abbreviates `cellCodes Y (Y.sortsLeftD hper sc kc Dd)`. -/
scoped notation "DtD" => cellCodes Y (Y.sortsLeftD hper sc kc Dd)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DtD

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_2

set_option hygiene false in
open scoped «NN» in
/-- `Cfc` abbreviates `FrameChain.frameChainOf S.outer (NN).G (NN).mixed Cd Y.O R'`. -/
scoped notation "Cfc" => FrameChain.frameChainOf S.outer (NN).G (NN).mixed Cd Y.O R'

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW_2

set_option hygiene false in
open scoped Rb_3 in
/-- `dW` abbreviates a term built from `RecordDatum.wireDual`. -/
scoped notation "dW" => (RecordDatum.wireDual (R := X.fusedDatum E) : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wF

set_option hygiene false in
/-- `wF` abbreviates `wireListWord Y [false]`. -/
scoped notation "wF" => wireListWord Y [false]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WHH_Hc0

set_option hygiene false in
open scoped «DtD» in
/-- `Hc0` abbreviates `((DtD) (RNatSort.comp 0)).code.H`. -/
scoped notation "Hc0" => ((DtD) (RNatSort.comp 0)).code.H

set_option hygiene false in
open scoped «NN» in
/-- `WHH` abbreviates `cellWord Y (NN) R' X E H ++ cellWord Y (NN) R' X E H`. -/
scoped notation "WHH" => cellWord Y (NN) R' X E H ++ cellWord Y (NN) R' X E H

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WHH_Hc0

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YPb

set_option hygiene false in
open scoped Rb_3 dW_2 in
/-- `YPb` abbreviates a term built from `WordIdx`. -/
scoped notation "YPb" => WordIdx (Rb).letterDim [RecordDatum.fusedX (Rb) dW true, RecordDatum.fusedY (Rb) dW true]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YPb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.vJ_YzJ_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «DtD» «NN» «Rn» WHH_Hc0 in
/-- `EcJ p` abbreviates a term built from `Matrix.of`. -/
scoped notation "EcJ" p:max => (Matrix.of fun (w : WordIdx (Rn).letterDim (WHH)) (_ : WordIdx (Rn).letterDim []) =>
  X.L.complexEmbedding root * (cellDiagCode (Dd 0)).cup p.1.2 p.2 *
    ((DtD) (RNatSort.comp 0)).emb (cast (congrArg (openedIdx S) (hw 0)).symm (p.1.1,
      (cellKeptEquiv Y (H ⊗ H)).symm ((cellAppendEquiv Y H H).symm
        (cellWordEquiv Y (NN) R' X E H (appendEquiv (Rn).letterDim (cellWord Y (NN) R' X E H)
          (cellWord Y (NN) R' X E H) w).1,
        cellWordEquiv Y (NN) R' X E H (appendEquiv (Rn).letterDim (cellWord Y (NN) R' X E H)
          (cellWord Y (NN) R' X E H) w).2)))) p.2)

set_option hygiene false in
open scoped Rb_3 in
/-- `vJ h` abbreviates `(fun t => (hF.image i h t).choose : (Rb).Reg → X.L.K)`. -/
scoped notation "vJ" h:max => (fun t => (hF.image i h t).choose : (Rb).Reg → X.L.K)

set_option hygiene false in
open scoped Matrix Rb_3 in
/-- `YzJ h` abbreviates a term built from `Rb`. -/
scoped notation "YzJ" h:max => ((Rb).rightMul ((Rb).prod z ((Rb).slotAction g *ᵥ vJ h))).map X.L.complexEmbedding

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.vJ_YzJ_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Hc1D

set_option hygiene false in
open scoped «DtD» in
/-- `Hc1D` abbreviates `((DtD) (RNatSort.comp 1)).code.H`. -/
scoped notation "Hc1D" => ((DtD) (RNatSort.comp 1)).code.H

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Hc1D

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb_4

set_option hygiene false in
open scoped «Ib» «hWb» in
/-- `lawsb` abbreviates `RecordDatum.adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsb" => RecordDatum.adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.baseW_2

set_option hygiene false in
open scoped «Ib» «Rb» in
/-- `baseW` abbreviates a term built from `RecordDatum.wemb`. -/
scoped notation "baseW" => (RecordDatum.wemb ∘ (Ib).datum.smBase : Fin (Ib).datum.slotMatePieces → Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.baseW_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hflW

set_option hygiene false in
open scoped «Eb» in
/-- `hflW` abbreviates a term built from `_`. -/
scoped notation "hflW" => (fun _ => X.wireFl_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb _))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hflW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PckU_YPa

set_option hygiene false in
open scoped CategoryTheory «Rb» baseW_2 «dW» «hflW» lawsb_4 «rdW» in
/-- `PckU` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "PckU" => (RecordDatum.wordRd (lawsb)
  (RecordDatum.oadj (lawsb) (I.fl.pieceφ dW (base := baseW) hflW a)) ≫
  RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) c₀ (rdW a)) ≫
    RecordDatum.wordRd (lawsb) (I.fl.pieceφ dW (base := baseW) hflW a))

set_option hygiene false in
open scoped «Eb» «Rb» baseW_2 «dW» in
/-- `YPa a` abbreviates a term built from `WordIdx`. -/
scoped notation "YPa" a:max => WordIdx (Rb).letterDim
  [RecordDatum.fusedX (X.bendWireDatum (Eb) false) dW (I.fl.side dW (base := baseW) a),
    RecordDatum.fusedY (X.bendWireDatum (Eb) false) dW (I.fl.side dW (base := baseW) a)]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PckU_YPa

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AtI

set_option hygiene false in
/-- `AtI c` abbreviates a term built from `RecordDatum.WireCell.lifts`. -/
scoped notation "AtI" c:max => ((RecordDatum.WireCell.lifts I.cw).scalarLetterAlgebra
  (RecordDatum.WireCell.lifts_laws I.laws) (Set.range RecordDatum.wemb)).IsReadingAtom c

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AtI

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cwe

set_option hygiene false in
/-- `cwe` abbreviates `cellWordEquiv Y N R' X E`. -/
scoped notation "cwe" => cellWordEquiv Y N R' X E

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cwe

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cwd

set_option hygiene false in
/-- `cwd` abbreviates `cellWord Y N R' X E`. -/
scoped notation "cwd" => cellWord Y N R' X E

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cwd

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rwY

set_option hygiene false in
open scoped «AlphY» in
/-- `rwY` abbreviates `(AlphY).rword`. -/
scoped notation "rwY" => (AlphY).rword

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rwY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RA

set_option hygiene false in
/-- `RA` abbreviates `realNatAt Y N R' X E hK hO`. -/
scoped notation "RA" => realNatAt Y N R' X E hK hO

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RA

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.W2_cab_etc

set_option hygiene false in
/-- `W2` abbreviates `wireListWord Y [true, false]`. -/
scoped notation "W2" => wireListWord Y [true, false]

set_option hygiene false in
open scoped «PW» in
/-- `cab` abbreviates `treeHostCab Y (PW) (WireTree.ofList [true, false])`. -/
scoped notation "cab" => treeHostCab Y (PW) (WireTree.ofList [true, false])

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «HostY» in
/-- `g2` abbreviates a term built from `cab`. -/
scoped notation "g2" => cab ≫ (α_ (wireLetterWord Y true) (wireListWord Y [false]) (HostY).obj).hom ≫
  (wireLetterWord Y true ◁ cellSideLU Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.W2_cab_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PhiB

set_option hygiene false in
open scoped «BB» CuI_dW «Eb» lawsb_2 in
/-- `PhiB` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "PhiB" => RecordDatum.ocomp (lawsb) (RecordDatum.pairMidO (lawsb) dW (BB).hdd)
  (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO false)
    (cellChartRec Y N R' X (Eb) hK hO true)) (cellCross Y N R' X (Eb) hK hO true false))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PhiB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.epsAt

set_option hygiene false in
open scoped Matrix «Ab» «Ob» Rb_2 in
/-- `epsAt` abbreviates a term built from `Rb`. -/
scoped notation "epsAt" => (Rb).slotAction ((Ob).shift v) *ᵥ ε ((Ab).act ((Ob).shift v)⁻¹ i)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.epsAt

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CX

set_option hygiene false in
/-- `CX b` abbreviates `(⟨FineProbeLabel S T b⟩ : Coord)`. -/
scoped notation "CX" b:max => (⟨FineProbeLabel S T b⟩ : Coord)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRY_2

set_option hygiene false in
/-- `CRY` abbreviates a term built from `cellRead`. -/
scoped notation "CRY" => cellRead Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRadj

set_option hygiene false in
/-- `CRadj` abbreviates a term built from `cellRead_adjoint`. -/
scoped notation "CRadj" => cellRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRadj

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BWY

set_option hygiene false in
open scoped «RngY» in
/-- `BWY` abbreviates a term built from `ReadWords.baseWord`. -/
scoped notation "BWY" => ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BWY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TUPY

set_option hygiene false in
/-- `TUPY` abbreviates `S.outer.Tup (Fine.lastTwo Y.O.sort)`. -/
scoped notation "TUPY" => S.outer.Tup (Fine.lastTwo Y.O.sort)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TUPY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WTY

set_option hygiene false in
open scoped «BWY» «YB» in
/-- `WTY X` abbreviates `Fine.wordTy (YB) ((BWY) X)`. -/
scoped notation "WTY" X => Fine.wordTy (YB) ((BWY) X)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WTY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRcomp

set_option hygiene false in
/-- `CRcomp` abbreviates a term built from `cellRead_comp`. -/
scoped notation "CRcomp" => cellRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRcomp

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRwl

set_option hygiene false in
/-- `CRwl` abbreviates a term built from `cellRead_whiskerLeft_wire`. -/
scoped notation "CRwl" => cellRead_whiskerLeft_wire Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRwl

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRaph

set_option hygiene false in
/-- `CRaph` abbreviates a term built from `cellRead_appendIso_hom`. -/
scoped notation "CRaph" => cellRead_appendIso_hom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRaph

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRapi

set_option hygiene false in
/-- `CRapi` abbreviates a term built from `cellRead_appendIso_inv`. -/
scoped notation "CRapi" => cellRead_appendIso_inv Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRapi

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CLcoiso

set_option hygiene false in
/-- `CLcoiso` abbreviates a term built from `cell_letter_coiso`. -/
scoped notation "CLcoiso" => cell_letter_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CLcoiso

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CWcoiso

set_option hygiene false in
/-- `CWcoiso` abbreviates a term built from `cell_wordObj_coiso`. -/
scoped notation "CWcoiso" => cell_wordObj_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CWcoiso

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XWU

set_option hygiene false in
open scoped «AlphY» ExtCY_2 in
/-- `XWU` abbreviates `(ExtCY).wordObj ((AlphY).rword U)`. -/
scoped notation "XWU" => (ExtCY).wordObj ((AlphY).rword U)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XWU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Z1

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «LObjY» in
/-- `Z1` abbreviates a term built from `cellWordEquiv`. -/
scoped notation "Z1" => cellWordEquiv Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Z1

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cU

set_option hygiene false in
open scoped «AlphY» «PcY» in
/-- `cU` abbreviates a term built from `S.outer.compPass`. -/
scoped notation "cU" => S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TcY_aaY

set_option hygiene false in
open scoped «AlphY» in
/-- `TcY` abbreviates `treeHostCab Y Pp (WireTree.ofList ((AlphY).rword U))`. -/
scoped notation "TcY" => treeHostCab Y Pp (WireTree.ofList ((AlphY).rword U))

set_option hygiene false in
/-- `aaY` abbreviates a term built from `RecordDatum.appendIdx`. -/
scoped notation "aaY" => RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TcY_aaY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.W0_2

set_option hygiene false in
open scoped «AlphY» in
/-- `W0` abbreviates `wireListWord Y ((AlphY).rword U)`. -/
scoped notation "W0" => wireListWord Y ((AlphY).rword U)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.W0_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UC

set_option hygiene false in
open scoped «LObjY» «RY» in
/-- `UC c` abbreviates `Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList c)).obj`. -/
scoped notation "UC" c:max => Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList c)).obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WC

set_option hygiene false in
open scoped «RY» in
/-- `WC c` abbreviates `(RY).wire (Y.sortList c)`. -/
scoped notation "WC" c:max => (RY).wire (Y.sortList c)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FmY

set_option hygiene false in
/-- `FmY` abbreviates a term built from `Y.M.pairFam`. -/
scoped notation "FmY" => Y.M.pairFam Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
  (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FmY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.c0Y

set_option hygiene false in
open scoped «FmY» in
/-- `c0Y` abbreviates `((Y.lastSlotL, Y.lastSlotR) : Fin (FmY).hL × Fin (FmY).hR)`. -/
scoped notation "c0Y" => ((Y.lastSlotL, Y.lastSlotR) : Fin (FmY).hL × Fin (FmY).hR)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.c0Y

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtF

set_option hygiene false in
open scoped «c0Y» in
/-- `ExtF` abbreviates a term built from `famExt`. -/
scoped notation "ExtF" => famExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.hw (c0Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hLY

set_option hygiene false in
open scoped «c0Y» in
/-- `hLY` abbreviates a term built from `famCellLetter_real`. -/
scoped notation "hLY" => famCellLetter_real Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
    Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hLY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWY

set_option hygiene false in
open scoped ExtCY_2 «ExtF» «hLY» in
/-- `hWY` abbreviates `wordReal_eq (ExtF) (ExtCY) (hLY)`. -/
scoped notation "hWY" => wordReal_eq (ExtF) (ExtCY) (hLY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TC

set_option hygiene false in
open scoped «AlphY» «WC» in
/-- `TC c` abbreviates `(AlphY).rword (WC c).obj`. -/
scoped notation "TC" c:max => (AlphY).rword (WC c).obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uLY

set_option hygiene false in
open scoped «c0Y» in
/-- `uLY` abbreviates a term built from `famLetterTwist`. -/
scoped notation "uLY" => famLetterTwist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uLY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WTF

set_option hygiene false in
open scoped «ExtF» «uLY» in
/-- `WTF` abbreviates `BimCat.wordTwist (ExtF) (ExtF) (uLY)`. -/
scoped notation "WTF" => BimCat.wordTwist (ExtF) (ExtF) (uLY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WTF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ActF

set_option hygiene false in
/-- `ActF` abbreviates a term built from `pairAct`. -/
scoped notation "ActF" => pairAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots C finite

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ActF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SidesF

set_option hygiene false in
open scoped «c0Y» in
/-- `SidesF` abbreviates a term built from `famSides`. -/
scoped notation "SidesF" => famSides Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.hw (c0Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SidesF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FRealF

set_option hygiene false in
open scoped «c0Y» in
/-- `FRealF` abbreviates a term built from `famUnitReal`. -/
scoped notation "FRealF" => famUnitReal Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
    Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.hw (c0Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FRealF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftF

set_option hygiene false in
open scoped «ActF» «c0Y» in
/-- `LiftF` abbreviates a term built from `Y.M.famLift`. -/
scoped notation "LiftF" => Y.M.famLift Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL)
  (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (ActF)
  (famRangeM Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (famCup_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
  (famCap_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
  (famSeed_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
  (famZL_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (famZR_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (fam_shore_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (pairAct_finite Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots) (c0Y)
  (famHb Y.M Y.xfer Y.d Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacF

set_option hygiene false in
open scoped «c0Y» in
/-- `VacF` abbreviates a term built from `famVacLift`. -/
scoped notation "VacF" => famVacLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.hw Y.d (c0Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BothF

set_option hygiene false in
open scoped «FmY» «LiftF» «SidesF» «VacF» in
/-- `BothF` abbreviates a term built from `x`. -/
scoped notation "BothF" => fun (x : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)) =>
  Sum.rec (motive := fun x => TotalZeroLift ((SidesF) (Sum.elim id id x))) (fun k => (LiftF) k) (fun k => (VacF) k) x

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BothF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FB

set_option hygiene false in
open scoped «BothF» «ExtF» «FRealF» «SidesF» «c0Y» in
/-- `FB` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "FB" => Detectors.Alpha.liftFamily (D := ExtF) (S := SidesF) (side := Sum.elim id id)
  (fun k => ((FRealF) k).toReal) (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract)
  (famBoth_fix Y.M Y.xfer Y.d Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y)
    (famVacLift_fix Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (c0Y)))
  (famHut Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y))
  (famBoth_law Y.M Y.xfer Y.d Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GC

set_option hygiene false in
/-- `GC` abbreviates `Y.gradeSortCode Hd`. -/
scoped notation "GC" => Y.gradeSortCode Hd

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZC

set_option hygiene false in
/-- `ZC` abbreviates `Y.centreSortCode Hz`. -/
scoped notation "ZC" => Y.centreSortCode Hz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WL

set_option hygiene false in
open scoped «RY» in
/-- `WL l` abbreviates `(RY).wire l`. -/
scoped notation "WL" l:max => (RY).wire l

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TL

set_option hygiene false in
open scoped «AlphY» «RY» in
/-- `TL l` abbreviates `(AlphY).rword ((RY).wire l).obj`. -/
scoped notation "TL" l:max => (AlphY).rword ((RY).wire l).obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TZR'

set_option hygiene false in
open scoped «c0Y» in
/-- `TZR'` abbreviates a term built from `famLiftTwistKR`. -/
scoped notation "TZR'" => famLiftTwistKR Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g
    Y.lastSlotL lj hlj (.inr Y.lastSlotL) (.inr lj) rfl rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TZR'

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TZL'

set_option hygiene false in
open scoped «c0Y» in
/-- `TZL'` abbreviates a term built from `famLiftTwistKL`. -/
scoped notation "TZL'" => famLiftTwistKL Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g
    Y.lastSlotR rj hrj (.inl Y.lastSlotR) (.inl rj) rfl rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TZL'

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TVR'

set_option hygiene false in
open scoped «c0Y» in
/-- `TVR'` abbreviates a term built from `famVacLiftTwistR`. -/
scoped notation "TVR'" => famVacLiftTwistR Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g
    Y.lastSlotL lj hlj (.inr Y.lastSlotL) (.inr lj) rfl rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TVR'

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TVL'

set_option hygiene false in
open scoped «c0Y» in
/-- `TVL'` abbreviates a term built from `famVacLiftTwistL`. -/
scoped notation "TVL'" => famVacLiftTwistL Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g
    Y.lastSlotR rj hrj (.inl Y.lastSlotR) (.inl rj) rfl rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TVL'

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FamY

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 URealY_2 in
/-- `FamY` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "FamY" => Detectors.Alpha.liftFamily (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
  (FixY) (HutY) Y.vacLaw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FamY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRdY

set_option hygiene false in
/-- `CRdY` abbreviates a term built from `cellRead`. -/
scoped notation "CRdY" => cellRead Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRdY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TT

set_option hygiene false in
open scoped «AlphY» in
/-- `TT x` abbreviates `WireTree.ofList ((AlphY).rword (cellLiftLetter Y x))`. -/
scoped notation "TT" x:max => WireTree.ofList ((AlphY).rword (cellLiftLetter Y x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TxW

set_option hygiene false in
open scoped «RY» «TT» in
/-- `TxW x` abbreviates `((RY).evalTree (TT x)).obj`. -/
scoped notation "TxW" x:max => ((RY).evalTree (TT x)).obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TxW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RRc

set_option hygiene false in
open scoped «EWY» ExtCY_2 «WTY» in
/-- `RRc c x` abbreviates a term built from `Equiv.prodAssoc`. -/
scoped notation "RRc" c:max x:max => (Equiv.prodAssoc _ _ _).trans ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast
  (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.rword_sortL c x)))).symm.trans
    (cellAppendEquiv Y (c).U (cellLiftLetter Y x))).symm)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RRc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CCc

set_option hygiene false in
open scoped «EWY» ExtCY_2 «WTY» in
/-- `CCc c x` abbreviates a term built from `Equiv.refl`. -/
scoped notation "CCc" c:max x:max => (Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
    (congrArg (ExtCY).wordObj (Y.rword_sortR c x)))).symm.trans (cellAppendEquiv Y (cellLiftLetter Y x) (c).U)).symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CCc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BXc

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `BXc x` abbreviates `Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))`. -/
scoped notation "BXc" x:max => Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BXc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WuC

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `WuC c` abbreviates `Fine.wordTy (YB) ((CBaseY) (c).U)`. -/
scoped notation "WuC" c:max => Fine.wordTy (YB) ((CBaseY) (c).U)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WuC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ALc

set_option hygiene false in
open scoped Kronecker in
/-- `ALc α m` abbreviates `α ⊗ₖ (1 : Matrix m m ℂ)`. -/
scoped notation "ALc" α:max m:max => α ⊗ₖ (1 : Matrix m m ℂ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ALc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ARc

set_option hygiene false in
open scoped Kronecker Matrix in
/-- `ARc α m` abbreviates `αᴴ ⊗ₖ (1 : Matrix m m ℂ)`. -/
scoped notation "ARc" α:max m:max => αᴴ ⊗ₖ (1 : Matrix m m ℂ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ARc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RHc

set_option hygiene false in
open scoped «RRc» in
/-- `RHc c x` abbreviates `(Equiv.prodAssoc _ _ _).symm.trans (RRc c x)`. -/
scoped notation "RHc" c:max x:max => (Equiv.prodAssoc _ _ _).symm.trans (RRc c x)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RHc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HFc

set_option hygiene false in
open scoped Matrix «CCc» «CTY» «RRc» «TT» in
/-- `HFc L c x` abbreviates a term built from `CTY`. -/
scoped notation "HFc" L:max c:max x:max => (((CTY) (((L).U (TT x)).hom))ᴴ.submatrix (RRc c x) (CCc c x))ᴴ.submatrix id
  (Equiv.prodAssoc _ _ _).symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HFc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LtSc

set_option hygiene false in
open scoped Matrix «CCc» «CTY» «RRc» in
/-- `LtSc c x` abbreviates a term built from `CTY`. -/
scoped notation "LtSc" c:max x:max => (((CTY) (Y.sortG1 c x))ᴴ.submatrix (RRc c x) (CCc c x))ᴴ.submatrix id
  (Equiv.prodAssoc _ _ _).symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LtSc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GAc

set_option hygiene false in
open scoped «ALc» «ARc» «BXc» «LtSc» «WuC» in
/-- `GAc α c x` abbreviates `(ALc α (BXc x × WuC c)) * LtSc c x * (ARc α (WuC c × BXc x))`. -/
scoped notation "GAc" α:max c:max x:max => (ALc α (BXc x × WuC c)) * LtSc c x * (ARc α (WuC c × BXc x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GAc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HAc

set_option hygiene false in
open scoped «ALc» «ARc» «BXc» «HFc» «WuC» in
/-- `HAc α L c x` abbreviates a term built from `ALc`. -/
scoped notation "HAc" α:max L:max c:max x:max => (ALc α (BXc x × WuC c)) * HFc L c x * (ARc α (WuC c × BXc x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HAc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AAc

set_option hygiene false in
open scoped «ALc» «ARc» «BXc» «CTY» «WuC» in
/-- `AAc α c x` abbreviates a term built from `ALc`. -/
scoped notation "AAc" α:max c:max x:max => (ALc α (WuC c × BXc x)) * openWhiskerRight (BXc x) ((CTY) (c).e) *
  (ARc α (WuC c × BXc x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AAc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AQc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «ALc» «ARc» «BXc» «CTY» «RHc» «TxW» «WuC» in
/-- `AQc α L c x` abbreviates a term built from `ALc`. -/
scoped notation "AQc" α:max L:max c:max x:max => (ALc α (WuC c × BXc x)) *
  ((CTY) ((L).Q.hom ▷ TxW x)).submatrix (RHc c x) (RHc c x) * (ARc α (WuC c × BXc x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AQc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CBc

set_option hygiene false in
open scoped «CCc» «CTY» «RHc» «RY» in
/-- `CBc c x` abbreviates a term built from `CTY`. -/
scoped notation "CBc" c:max x:max => ((CTY) (strandCabT Y x ((RY).wire (Y.sortList c)).obj)).submatrix (CCc c x)
  (RHc c x)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CBc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TDc

set_option hygiene false in
open scoped CategoryTheory «PcY» in
/-- `TDc c x d` abbreviates a term built from `ltensorMat`. -/
scoped notation "TDc" c:max x:max d:max => (ltensorMat (S.outer.compPass (Fine.wordCar (PcY)
  (copyBase Y (copyWordAt Y d (c).U))) Y.O.sort Y.O.res.ι) (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (c).U).symm.prodCongr (liftBaseEquiv Y x).symm))
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (c).U).symm.prodCongr (liftBaseEquiv Y x).symm))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TDc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KXc

set_option hygiene false in
open scoped Matrix «YB» in
/-- `KXc c x d` abbreviates a term built from `pairsRead`. -/
scoped notation "KXc" c:max x:max d:max => ((pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y)
  (copyAppendEquiv Y) (copyStrandPassF Y x (copyWordAt Y d (c).U))).submatrix
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (c).U).symm.prodCongr (liftBaseEquiv Y x).symm))
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((liftBaseEquiv Y x).symm.prodCongr (copyBaseEquiv Y d (c).U).symm)))ᴴ

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KXc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BTY

set_option hygiene false in
open scoped «FBWY» «FExtY» «PcY» in
/-- `BTY[ g , T ]` abbreviates a term built from `Fine.baseWordTwist`. -/
scoped notation "BTY[" g ", " T "]" => Fine.baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (copyUnit_hVV Y) g (PcY)
  (Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _
    (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR)))
  ((FBWY) ((FExtY).wordObj T))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BTY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CFamY

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 URealY_2 in
/-- `CFamY` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "CFamY" => Detectors.Alpha.liftFamily (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
  (FixY) (HutY) Y.vacLaw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CFamY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KX

set_option hygiene false in
/-- `KX[ x ]` abbreviates `cellLiftSide Y.M Y.O (cellPair₀ Y) x`. -/
scoped notation "KX[" x "]" => cellLiftSide Y.M Y.O (cellPair₀ Y) x

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EF

set_option hygiene false in
open scoped «FRngY» in
/-- `EF` abbreviates `ReadWords.extHom (fun a => ((FRngY) a).j)`. -/
scoped notation "EF" => ReadWords.extHom (fun a => ((FRngY) a).j)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EC

set_option hygiene false in
open scoped «RngY» in
/-- `EC` abbreviates `ReadWords.extHom (fun a => ((RngY) a).j)`. -/
scoped notation "EC" => ReadWords.extHom (fun a => ((RngY) a).j)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LFX

set_option hygiene false in
open scoped «FFamY» KX in
/-- `LFX[ x ]` abbreviates `(FFamY).letter KX[x]`. -/
scoped notation "LFX[" x "]" => (FFamY).letter KX[x]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LFX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QFX

set_option hygiene false in
open scoped «FFamY» KX in
/-- `QFX[ x ]` abbreviates `(FFamY).q KX[x]`. -/
scoped notation "QFX[" x "]" => (FFamY).q KX[x]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QFX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LCX

set_option hygiene false in
open scoped «CFamY» in
/-- `LCX[ x ]` abbreviates `(CFamY).letter x`. -/
scoped notation "LCX[" x "]" => (CFamY).letter x

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LCX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QCX

set_option hygiene false in
open scoped «CFamY» in
/-- `QCX[ x ]` abbreviates `(CFamY).q x`. -/
scoped notation "QCX[" x "]" => (CFamY).q x

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QCX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FEDagY

set_option hygiene false in
open scoped «FmY» in
/-- `FEDagY` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "FEDagY" => ReadWords.dagger (ReadWords.extRead (pairAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res
  Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite) ((FmY).toShores.read))
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FEDagY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uX

set_option hygiene false in
open scoped «FAlphY» in
/-- `uX x` abbreviates `(FAlphY).rincl (copyLiftLetter Y x)`. -/
scoped notation "uX" x:max => (FAlphY).rincl (copyLiftLetter Y x)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TLX

set_option hygiene false in
open scoped «AlphY» «TL» in
/-- `TLX x` abbreviates `TL ((AlphY).rword (cellLiftLetter Y x))`. -/
scoped notation "TLX" x:max => TL ((AlphY).rword (cellLiftLetter Y x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TLX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CWE

set_option hygiene false in
/-- `CWE T` abbreviates `(Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv T)`. -/
scoped notation "CWE" T:max => (Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv T)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CWE

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RZg

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «CWE» «ExtF» «FB» «FEDagY» «GC» «TC» «TLX» «uX» in
/-- `RZg x d` abbreviates a term built from `copyTransportE`. -/
scoped notation "RZg" x:max d:max => (copyTransportE Y (((ExtF).appendIso (TC (GC)) (TLX x)).hom ≫
  ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ ((FEDagY).adjoint (uX x) ≫ uX x)) ≫
  ((ExtF).appendIso (TC (GC)) (TLX x)).inv)).submatrix (CWE (TC (GC) ++ TLX x)) (CWE (TC (GC) ++ TLX x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RZg

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RPg

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «CWE» «ExtF» «FB» «GC» «TC» «TLX» in
/-- `RPg x d` abbreviates a term built from `copyTransportE`. -/
scoped notation "RPg" x:max d:max => (copyTransportE Y (((ExtF).appendIso (TC (GC)) (TLX x)).hom ≫
  ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ 𝟙 ((ExtF).wordObj (TLX x))) ≫
  ((ExtF).appendIso (TC (GC)) (TLX x)).inv)).submatrix (CWE (TC (GC) ++ TLX x)) (CWE (TC (GC) ++ TLX x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RPg

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.REg

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «CWE» «ExtF» «FEDagY» «GC» «TC» «TLX» «uX» in
/-- `REg x` abbreviates a term built from `copyTransportE`. -/
scoped notation "REg" x:max => (copyTransportE Y (((ExtF).appendIso (TC (GC)) (TLX x)).hom ≫
  (𝟙 ((ExtF).wordObj (TC (GC))) ⊗ₘ ((FEDagY).adjoint (uX x) ≫ uX x)) ≫
  ((ExtF).appendIso (TC (GC)) (TLX x)).inv)).submatrix (CWE (TC (GC) ++ TLX x)) (CWE (TC (GC) ++ TLX x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.REg

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XPg

set_option hygiene false in
open scoped CategoryTheory «CWE» «ExtF» «FB» «GC» «TC» «TLX» in
/-- `XPg x d` abbreviates a term built from `copyTransportE`. -/
scoped notation "XPg" x:max d:max => (copyTransportE Y (((ExtF).appendIso (TC (GC)) (TLX x)).hom ≫
  (FB).pairRealPass (.inl (.inr d.1)) (.inl (.inl d.2)) (TLX x) ≫ ((ExtF).appendIso (TLX x) (TC (GC))).inv)).submatrix
  (CWE (TLX x ++ TC (GC))) (CWE (TC (GC) ++ TLX x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XPg

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KTg

set_option hygiene false in
open scoped «CWE» «GC» «TC» «TLX» in
/-- `KTg x d` abbreviates a term built from `copyTransport`. -/
scoped notation "KTg" x:max d:max => (copyTransport Y (copyStrandPassFAdj Y x (copyWordAt Y d
  (GC).U))).submatrix (CWE (TLX x ++ TC (GC))) (CWE (TC (GC) ++ TLX x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KTg

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PJXg

set_option hygiene false in
open scoped CategoryTheory «FAlphY» LFX in
/-- `PJXg x` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "PJXg" x:max => (ReadWords.dagger _ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one
  Y.O.res)))).adjoint ((FAlphY).ι (LFX[x])) ≫ (FAlphY).ι (LFX[x])

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PJXg

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WY

set_option hygiene false in
/-- `WY` abbreviates a term built from `carrierData`. -/
scoped notation "WY" => (carrierData Y.O.res Y.M.L1 (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.L1)).letter

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.padIncl_2

set_option hygiene false in
open scoped «WY» in
/-- `padIncl` abbreviates a term built from `BimCat.cutPairIncl`. -/
scoped notation "padIncl" => BimCat.cutPairIncl (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
  (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.padIncl_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.padιY

set_option hygiene false in
open scoped «WY» in
/-- `padιY` abbreviates a term built from `BimCat.cutι`. -/
scoped notation "padιY" => BimCat.cutι (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
  (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.padιY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.posY

set_option hygiene false in
/-- `posY` abbreviates a term built from `BimCat.centralUnit`. -/
scoped notation "posY" => BimCat.centralUnit (F := cornerRefFrobenius (corner_one Y.O.res))
  (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.posY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.chiY

set_option hygiene false in
/-- `chiY` abbreviates a term built from `Y.M.cellPadChart`. -/
scoped notation "chiY" => Y.M.cellPadChart Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
  (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.chiY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostY_2

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 URealY_2 «VacY» in
/-- `HostY` abbreviates a term built from `Detectors.Alpha.liftHost`. -/
scoped notation "HostY" => Detectors.Alpha.liftHost (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.sY

set_option hygiene false in
/-- `sY` abbreviates a term built from `hadamardClassScale`. -/
scoped notation "sY" => (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
  chartUnitScale (Fin q) pair.leftSupport)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.sY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dB

set_option hygiene false in
/-- `dB` abbreviates a term built from `BimCat.bimMonoidalDagger`. -/
scoped notation "dB" => BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtY

set_option hygiene false in
/-- `ExtY` abbreviates a term built from `cellExt`. -/
scoped notation "ExtY" => cellExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PassY

set_option hygiene false in
open scoped «ExtY» FixY_2 HutY_2 LiftsY_2 URealY_2 «VacY» in
/-- `PassY` abbreviates a term built from `Detectors.Alpha.liftVacPassages`. -/
scoped notation "PassY" => Detectors.Alpha.liftVacPassages (D := ExtY) (S := (ExtY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PassY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BWL_MPL

set_option hygiene false in
open scoped «Rn» «cw» in
/-- `BWL` abbreviates `[cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]`. -/
scoped notation "BWL" => [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]

set_option hygiene false in
open scoped «Rn» «cw» in
/-- `MPL` abbreviates `[(Rn).dual (cw true), cw true]`. -/
scoped notation "MPL" => [(Rn).dual (cw true), cw true]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BWL_MPL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RN

set_option hygiene false in
/-- `RN` abbreviates `realNat Y N R' X E hK hO`. -/
scoped notation "RN" => realNat Y N R' X E hK hO

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RN

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.κY

set_option hygiene false in
open scoped «PassY» in
/-- `κY` abbreviates `(PassY).nativeTwist`. -/
scoped notation "κY" => (PassY).nativeTwist

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.κY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mulY

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «EDagY» «LObjY» LiftsY_2 «VacY» in
/-- `mulY b` abbreviates a term built from `VacY`. -/
scoped notation "mulY" b:max => (((VacY) b).ιW ⊗ₘ ((VacY) b).ιW) ≫ (Detectors.Alpha.wordChain (LiftsY) b).mul ≫
  (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint ((VacY) b).ιW

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mulY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Mul₀Y_3

set_option hygiene false in
open scoped «ExtY» FixY_2 HutY_2 LiftsY_2 URealY_2 «VacY» in
/-- `Mul₀Y` abbreviates a term built from `Detectors.Alpha.liftHostMul₀`. -/
scoped notation "Mul₀Y" => Detectors.Alpha.liftHostMul₀ (D := ExtY) (S := (ExtY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Mul₀Y_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MP

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `MP` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "MP" => (InducedCategory.homMk (cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos).mul : Y.probeWord ⊗
      Y.probeWord ⟶ Y.probeWord)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PckU_YPa_2

set_option hygiene false in
open scoped CategoryTheory «Rb» «dW» «hflW» lawsb_4 «rdW» in
/-- `PckU` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "PckU" => (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (I.fl.pieceφ dW hflW a)) ≫
  RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) c₀ (rdW a)) ≫ RecordDatum.wordRd (lawsb) (I.fl.pieceφ dW hflW a))

set_option hygiene false in
open scoped «Rb» baseW_2 «dW» in
/-- `YPa a` abbreviates a term built from `WordIdx`. -/
scoped notation "YPa" a:max => WordIdx (Rb).letterDim
  [RecordDatum.fusedX (Rb) dW (I.fl.side dW (base := baseW) a),
    RecordDatum.fusedY (Rb) dW (I.fl.side dW (base := baseW) a)]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PckU_YPa_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

set_option hygiene false in
open scoped «Rb» «dW» lawsb_4 in
/-- `PWc b` abbreviates a term built from `RecordDatum.fusedX`. -/
scoped notation "PWc" b:max => (⟨[RecordDatum.fusedX (Rb) dW b, RecordDatum.fusedY (Rb) dW b]⟩ :
  RecordDatum.WordCat (lawsb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Fs

set_option hygiene false in
open scoped «Cfc» in
/-- `Fs s` abbreviates a term built from `frobRight`. -/
scoped notation "Fs" s:max => frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Fs

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Qv_2

set_option hygiene false in
open scoped «AlphY» CuI_dW «Eb» «HU» «HostY» «PbS» Rb_2 «cw» in
/-- `Qv` abbreviates a term built from `h'`. -/
scoped notation "Qv" => fun (h' : (zWordCode Y).codeR.H) (s : oneSlotPt S) =>
  HMul.hMul (α := Matrix (WordIdx (Rb).letterDim [dW]) (HU) ℂ)
    (β := Matrix (HU) (WordIdx (Rb).letterDim [dW]) ℂ)
    (γ := Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (PbS s) (RecordDatum.colExt ([dW] : List (Fin (Rb).letters)) (Matrix.of fun
    (z : WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
    (_ : WordIdx (Rb).letterDim []) =>
      (zWordCode Y).rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X (Eb) ((AlphY).rword (HostY).obj) z) h'))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Qv_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.T0c

set_option hygiene false in
/-- `T0c` abbreviates a term built from `cellT0`. -/
scoped notation "T0c" => cellT0 M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.T0c

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.T0Y_2

set_option hygiene false in
/-- `T0Y` abbreviates a term built from `cellT0`. -/
scoped notation "T0Y" => cellT0 Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.T0Y_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostJY

set_option hygiene false in
/-- `HostJY` abbreviates a term built from `cellJHost`. -/
scoped notation "HostJY" => cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostJY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWY

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «LObjY» in
/-- `PWY` abbreviates a term built from `FreeMonoidalCategory.of`. -/
scoped notation "PWY" => (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗
  FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) : Detectors.Alpha.AWords (LObjY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWcY

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `PWcY` abbreviates a term built from `FreeMonoidalCategory.of`. -/
scoped notation "PWcY" => (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗
  FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) : FreeMonoidalCategory (Bool ⊕ Bool ⊕ Bool))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWcY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QPY

set_option hygiene false in
open scoped ExtCY_2 in
/-- `QPY c` abbreviates a term built from `ExtCY`. -/
scoped notation "QPY" c:max => ((((ExtCY).side true).letterPassage c).tensorLeft (((ExtCY).side false).letterPassage c))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QPY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΛW

set_option hygiene false in
open scoped «LamY» «PWY» in
/-- `ΛW` abbreviates `(InducedCategory.homMk (LamY) : PWY ⟶ PWY)`. -/
scoped notation "ΛW" => (InducedCategory.homMk (LamY) : PWY ⟶ PWY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΛW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TW

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «PWY» T0Y_2 in
/-- `TW` abbreviates `(InducedCategory.homMk (T0Y) : PWY ⊗ PWY ⟶ PWY ⊗ PWY)`. -/
scoped notation "TW" => (InducedCategory.homMk (T0Y) : PWY ⊗ PWY ⟶ PWY ⊗ PWY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MW

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «HostJY» «PWY» in
/-- `MW` abbreviates `(InducedCategory.homMk (HostJY).mul : PWY ⊗ PWY ⟶ PWY)`. -/
scoped notation "MW" => (InducedCategory.homMk (HostJY).mul : PWY ⊗ PWY ⟶ PWY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.gW

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «TW» «ΛW» in
/-- `gW` abbreviates `(((ΛW) ⊗ₘ (ΛW)) ≫ (TW))`. -/
scoped notation "gW" => (((ΛW) ⊗ₘ (ΛW)) ≫ (TW))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.gW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YPs_csd_etc

set_option hygiene false in
open scoped Matrix «DtD» in
/-- `SL0 b u` abbreviates a term built from `placeSlice`. -/
scoped notation "SL0" b:max u:max =>
  (placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) b 0) u)ᴴ

set_option hygiene false in
open scoped Rb_3 dW_2 in
/-- `YPs s` abbreviates a term built from `WordIdx`. -/
scoped notation "YPs" s:max => WordIdx (Rb).letterDim [RecordDatum.fusedX (Rb) dW s, RecordDatum.fusedY (Rb) dW s]

set_option hygiene false in
open scoped Rb_3 in
/-- `aYc x` abbreviates a term built from `Rb`. -/
scoped notation "aYc" x:max => ((Rb).rightMul ((Rb).prod (Rb).unit (yL x))).map X.L.complexEmbedding

set_option hygiene false in
open scoped Rb_3 in
/-- `bYc x` abbreviates a term built from `Rb`. -/
scoped notation "bYc" x:max => ((Rb).rightMul ((Rb).prod (Rb).unit (yR x))).map X.L.complexEmbedding

set_option hygiene false in
open scoped Rb_3 dW_2 in
/-- `csd` abbreviates a term built from `Equiv.cast`. -/
scoped notation "csd" => Equiv.cast (congrArg (fun b => WordIdx (Rb).letterDim
  [RecordDatum.fusedX (Rb) dW b, RecordDatum.fusedY (Rb) dW b]) hs)

set_option hygiene false in
open scoped «DtD» in
/-- `opa0` abbreviates a term built from `openedPointAction`. -/
scoped notation "opa0" => openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 0

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YPs_csd_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Hc1_opa1_etc

set_option hygiene false in
open scoped «DtD» in
/-- `Hc1` abbreviates `((DtD) (RNatSort.comp 1)).code.H`. -/
scoped notation "Hc1" => ((DtD) (RNatSort.comp 1)).code.H

set_option hygiene false in
open scoped Matrix «DtD» in
/-- `SL1 b u` abbreviates a term built from `placeSlice`. -/
scoped notation "SL1" b:max u:max =>
  (placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) b 1) u)ᴴ

set_option hygiene false in
open scoped «DtD» in
/-- `opa1` abbreviates a term built from `openedPointAction`. -/
scoped notation "opa1" => openedPointAction (DtD) L (fun j x => c • Y.cellLegsAct (DtD) χ hw j x) 1

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Hc1_opa1_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.c₀b_2

set_option hygiene false in
open scoped «Eb» Rb_2 in
/-- `c₀b` abbreviates a term built from `j`. -/
scoped notation "c₀b" => fun j : Fin ((Rb).slots (Sum.inr zs)) =>
  centreCopy (Eb) hK hO hF (cellBlockRoot Y X) j

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.c₀b_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.s₀b_2

set_option hygiene false in
open scoped «Eb» Rb_2 «rH» in
/-- `s₀b` abbreviates a term built from `j`. -/
scoped notation "s₀b" => fun j : Fin ((Rb).slots (Sum.inr zs)) =>
  (rH) • centreSupp (Eb) hK hO hF (cellBlockRoot Y X) j (hostDB Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.s₀b_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eV

set_option hygiene false in
open scoped Matrix «Ob» Rb_2 in
/-- `eV` abbreviates `(Rb).slotAction ((Ob).shift v) *ᵥ x`. -/
scoped notation "eV" => (Rb).slotAction ((Ob).shift v) *ᵥ x

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eV

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XC

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `XC` abbreviates `Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))`. -/
scoped notation "XC" => Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WT_WR_etc

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `WR` abbreviates `Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)`. -/
scoped notation "WR" => Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `WT` abbreviates `Fine.wordTy (YB) ((CBaseY) (Sw t))`. -/
scoped notation "WT" => Fine.wordTy (YB) ((CBaseY) (Sw t))

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `WTT` abbreviates a term built from `Fine.wordTy`. -/
scoped notation "WTT" => Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (t :: ts))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WT_WR_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PP

set_option hygiene false in
/-- `PP` abbreviates `S.outer.X false × S.outer.X true`. -/
scoped notation "PP" => S.outer.X false × S.outer.X true

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZR_ZT

set_option hygiene false in
/-- `ZR` abbreviates `Fin ts.length → S.outer.X false × S.outer.X true`. -/
scoped notation "ZR" => Fin ts.length → S.outer.X false × S.outer.X true

set_option hygiene false in
/-- `ZT` abbreviates `Fin (ts.length + 1) → S.outer.X false × S.outer.X true`. -/
scoped notation "ZT" => Fin (ts.length + 1) → S.outer.X false × S.outer.X true

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZR_ZT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ONEX

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `ONEX` abbreviates a term built from `Matrix`. -/
scoped notation "ONEX" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
  (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ONEX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ONEW

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `ONEW` abbreviates a term built from `Matrix`. -/
scoped notation "ONEW" => (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
  (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ONEW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ONEWT

set_option hygiene false in
open scoped WT_WR_etc in
/-- `ONEWT` abbreviates `(1 : Matrix WTT WTT ℂ)`. -/
scoped notation "ONEWT" => (1 : Matrix WTT WTT ℂ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ONEWT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VTT_VRR_etc

set_option hygiene false in
/-- `PIT` abbreviates `S.outer.compPass (N.newCodeCarrier t) Y.O.sort Y.O.res.ι`. -/
scoped notation "PIT" => S.outer.compPass (N.newCodeCarrier t) Y.O.sort Y.O.res.ι

set_option hygiene false in
open scoped Kronecker «ONEX» in
/-- `VRR` abbreviates a term built from `listPresentProj`. -/
scoped notation "VRR" => listPresentProj Y N Sw x ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX)

set_option hygiene false in
open scoped Kronecker «ONEX» in
/-- `VTT` abbreviates a term built from `listPresentProj`. -/
scoped notation "VTT" => listPresentProj Y N Sw x (t :: ts) * (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEX)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VTT_VRR_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EposC

set_option hygiene false in
open scoped CategoryTheory in
/-- `EposC` abbreviates `M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀`. -/
scoped notation "EposC" => M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EposC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SplR

set_option hygiene false in
/-- `SplR` abbreviates a term built from `M.cellSplitCalARight`. -/
scoped notation "SplR" => M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SplR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SplL

set_option hygiene false in
/-- `SplL` abbreviates a term built from `M.cellSplitCalALeft`. -/
scoped notation "SplL" => M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SplL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Corec

set_option hygiene false in
/-- `Corec` abbreviates a term built from `cellChainCore`. -/
scoped notation "Corec" => cellChainCore M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Corec

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagC

set_option hygiene false in
/-- `EDagC` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "EDagC" => ReadWords.dagger (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
  pDR positive conj keep roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObj

set_option hygiene false in
/-- `LObj` abbreviates a term built from `Detectors.Alpha.lobj`. -/
scoped notation "LObj" => Detectors.Alpha.lobj (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
  conj keep roots l₀ hl₀ r₀ hr₀ hw) (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw).side) (side := id)
  (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObj

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AW

set_option hygiene false in
open scoped «EDagC» «LObj» in
/-- `AW` abbreviates `Detectors.Alpha.AWords.dagger (EDagC) (LObj)`. -/
scoped notation "AW" => Detectors.Alpha.AWords.dagger (EDagC) (LObj)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BraidedN

set_option hygiene false in
/-- `BraidedN` abbreviates a term built from `cellLastBraidedN`. -/
scoped notation "BraidedN" => cellLastBraidedN M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw vacLaw symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BraidedN

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostN

set_option hygiene false in
/-- `HostN` abbreviates a term built from `cellLastHostN`. -/
scoped notation "HostN" => cellLastHostN M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀
  r₀ hr₀ hw vacLaw symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostN

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WFPB

set_option hygiene false in
/-- `WFPB` abbreviates a term built from `Np.bendWireFramePlacement`. -/
scoped notation "WFPB" => Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WFPB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PFB

set_option hygiene false in
/-- `PFB` abbreviates a term built from `Np.bendWirePhysFrame`. -/
scoped notation "PFB" => Np.bendWirePhysFrame R' Y.xfer Y.roots C Y.conj Y.keep X E false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PFB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WFP

set_option hygiene false in
open scoped «Eb» in
/-- `WFP` abbreviates a term built from `Np.familyRanges`. -/
scoped notation "WFP" => (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).adjoinWireFramePlacement
      (Np.familyRanges_full Y.xfer Y.roots C Y.conj Y.keep) (local_emptyWire Y.xfer S.charts Y.roots C Y.conj Y.keep)
      Cd R' X (Eb) false C Y.positive

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WFP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CuI_PhiV

set_option hygiene false in
open scoped «Ab» «Eb» «KW» «Ob» «PW» Rb_2 «UL₀» «X₀» c₀b_2 lawsb_2 «p₀» s₀b_2 in
/-- `CuI` abbreviates a term built from `cellWireCell`. -/
scoped notation "CuI" => cellWireCell Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) (Ab) (p₀) (X₀) (c₀b) (s₀b) Unit
  (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) rest.hcd rest.hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
  (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
  (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF)
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CuI_PhiV

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW_3

set_option hygiene false in
open scoped «Eb» Rb_2 in
/-- `dW` abbreviates a term built from `RecordDatum.wireDual`. -/
scoped notation "dW" => (RecordDatum.wireDual (R := X.fusedDatum (Eb)) : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BB_2

set_option hygiene false in
/-- `BB` abbreviates a term built from `cellBentInputsBP`. -/
scoped notation "BB" => cellBentInputsBP Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BB_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CuI_PhiV

set_option hygiene false in
open scoped BB_2 «Eb» «Ob» dW_3 lawsb_2 in
/-- `PhiV` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "PhiV" => RecordDatum.ocomp (lawsb) (RecordDatum.pairMidO (lawsb) dW (BB).hdd)
  (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) ((BB).chart v false) ((BB).chart v true))
    ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CuI_PhiV

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Bw_2

set_option hygiene false in
open scoped Rb_2 dW_3 lawsb_2 in
/-- `Bw` abbreviates a term built from `dW`. -/
scoped notation "Bw" => (⟨[dW, (Rb).dual dW, dW, (Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Bw_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BI_yE_etc

set_option hygiene false in
open scoped BB_2 in
/-- `BI` abbreviates a term built from `hN`. -/
scoped notation "BI" => (⟨hN, hper, hNe, hNm, hNu, zs, hZ, hF, rest.hcd, rest.hQs, hsym, hcpass, BB, hbp, hbpw, hbp_p⟩ :
  CellBentInputs Y Np R' X E hK hO).data

set_option hygiene false in
open scoped Rb_2 dW_3 in
/-- `CopyCoords` abbreviates a term built from `Matrix`. -/
scoped notation "CopyCoords" => Matrix ((Rb).Reg × (WordIdx (Rb).letterDim [dW] ×
  WordIdx (Rb).letterDim [(Rb).dual dW])) ((Rb).Reg × (WordIdx (Rb).letterDim [dW] ×
  WordIdx (Rb).letterDim [(Rb).dual dW])) ℂ

set_option hygiene false in
open scoped Rb_2 dW_3 in
/-- `LX T` abbreviates `leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) T`. -/
scoped notation "LX" T:max => leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) T

set_option hygiene false in
open scoped CuI_PhiV Rb_2 lawsb_2 in
/-- `yE k` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "yE" k:max => RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) hH.symm rfl (PhiV))
  (RecordDatum.ocomp (lawsb) ((CuI).vacua.Q v k) ((CuI).vacua.unit v))

set_option hygiene false in
open scoped BB_2 Rb_2 dW_3 lawsb_2 in
/-- `RCo k` abbreviates a term built from `RecordDatum.rightCutOp`. -/
scoped notation "RCo" k:max => RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW])
  (X.L.complexEmbedding (cellTurnedScale Y X) • (Rb).unitValC (lawsb)
    (RecordDatum.ocomp (lawsb) (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
      (RecordDatum.otensor (lawsb) (yE k) (RecordDatum.oid (lawsb) [(Rb).dual dW]))))

set_option hygiene false in
open scoped BB_2 Rb_2 dW_3 lawsb_2 in
/-- `TLo k` abbreviates a term built from `X.L.complexEmbedding`. -/
scoped notation "TLo" k:max => X.L.complexEmbedding (cellTurnedScale Y X) • (Rb).unitValC (lawsb)
  (RecordDatum.ocomp (lawsb) (RecordDatum.rightActD (lawsb) dW (BB).hdd)
    (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW]) (yE k)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BI_yE_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Qv_3

set_option hygiene false in
open scoped «AlphY» «Eb» «HostY» «PbS» Rb_2 «cw» dW_3 in
/-- `Qv` abbreviates a term built from `h'`. -/
scoped notation "Qv" => fun (h' : (zWordCode Y).codeR.H) (s : oneSlotPt S) =>
  PbS s * RecordDatum.colExt [dW] (Matrix.of fun
    (z : WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
    (_ : WordIdx (Rb).letterDim []) =>
      (zWordCode Y).rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X (Eb) ((AlphY).rword (HostY).obj) z) h')

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Qv_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Y2_Y12_2

set_option hygiene false in
open scoped Rb_2 dW_3 in
/-- `Y12` abbreviates a term built from `WordIdx`. -/
scoped notation "Y12" => WordIdx (Rb).letterDim [dW] × WordIdx (Rb).letterDim [(Rb).dual dW]

set_option hygiene false in
open scoped Rb_2 dW_3 in
/-- `Y2` abbreviates `WordIdx (Rb).letterDim [(Rb).dual dW]`. -/
scoped notation "Y2" => WordIdx (Rb).letterDim [(Rb).dual dW]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Y2_Y12_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.bwl_ADY_etc

set_option hygiene false in
open scoped «RLaws» «cw» in
/-- `ADY` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "ADY" => RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
  (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellChartRec Y N R' X E hK hO b))

set_option hygiene false in
open scoped «RLaws» «Rn» «cw» in
/-- `ADvY` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "ADvY" => RecordDatum.ocomp (RLaws) (RecordDatum.leftActDv (RLaws) (cw true) rfl)
  (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO b)
    (RecordDatum.oid (RLaws) [(Rn).dual (cw true)]))

set_option hygiene false in
open scoped «Rn» «cw» in
/-- `bwl` abbreviates `[cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]`. -/
scoped notation "bwl" => [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.bwl_ADY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BW_MW

set_option hygiene false in
open scoped Rb_3 dW_2 lawsb_3 in
/-- `BW` abbreviates a term built from `dW`. -/
scoped notation "BW" => (⟨[dW, (Rb).dual dW, dW, (Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))

set_option hygiene false in
open scoped dW_2 lawsb_3 in
/-- `MW` abbreviates `RecordDatum.midEnd (lawsb) dW rfl`. -/
scoped notation "MW" => RecordDatum.midEnd (lawsb) dW rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BW_MW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PdW_PvW

set_option hygiene false in
open scoped dW_2 lawsb_3 in
/-- `PdW` abbreviates `(⟨[dW]⟩ : RecordDatum.WordCat (lawsb))`. -/
scoped notation "PdW" => (⟨[dW]⟩ : RecordDatum.WordCat (lawsb))

set_option hygiene false in
open scoped Rb_3 dW_2 lawsb_3 in
/-- `PvW` abbreviates `(⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))`. -/
scoped notation "PvW" => (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PdW_PvW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Pf_adjA

set_option hygiene false in
/-- `Pf` abbreviates `wireListWord Y [false]`. -/
scoped notation "Pf" => wireListWord Y [false]

set_option hygiene false in
open scoped «EDagY» «LObjY» in
/-- `adjA` abbreviates `(Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint`. -/
scoped notation "adjA" => (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Pf_adjA

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.bw

set_option hygiene false in
open scoped «YB» in
/-- `bw a` abbreviates `Fine.wordTy (YB) (wireBase Y a)`. -/
scoped notation "bw" a:max => Fine.wordTy (YB) (wireBase Y a)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.bw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAY_2

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `TAY` abbreviates a term built from `Fine.wordTy`. -/
scoped notation "TAY" => Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostLY

set_option hygiene false in
open scoped «ExtY» FixY_2 HutY_2 LiftsY_2 URealY_2 «VacY» in
/-- `HostLY` abbreviates a term built from `Detectors.Alpha.liftHost`. -/
scoped notation "HostLY" => Detectors.Alpha.liftHost (D := ExtY) (S := (ExtY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostLY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Unit₀Y_3

set_option hygiene false in
open scoped «ExtY» FixY_2 HutY_2 LiftsY_2 URealY_2 «VacY» in
/-- `Unit₀Y` abbreviates a term built from `Detectors.Alpha.liftHostUnit₀`. -/
scoped notation "Unit₀Y" => Detectors.Alpha.liftHostUnit₀ (D := ExtY) (S := (ExtY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Unit₀Y_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hg2

set_option hygiene false in
open scoped «EActY» «KW» «PW» in
/-- `hg2` abbreviates a term built from `EActY`. -/
scoped notation "hg2" => (EActY).comp_mem (hostCable_actual Y (KW) (PW) [true, false])
  ((EActY).comp_mem ((EActY).associator_mem _ _ _) ((EActY).whiskerLeft_mem _ (cellSideLU_actual Y hcup)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hg2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagY_2

set_option hygiene false in
/-- `EDagY` abbreviates a term built from `cellEDag`. -/
scoped macro "EDagY" : term => `(cellEDag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotR)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY_2

set_option hygiene false in
/-- `EActY` abbreviates a term built from `cellEAct`. -/
scoped macro "EActY" : term => `(cellEAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AlphY_2

set_option hygiene false in
/-- `AlphY` abbreviates a term built from `cellLastAlphabet`. -/
scoped macro "AlphY" : term => `(cellLastAlphabet Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AlphY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RngY_2

set_option hygiene false in
/-- `RngY` abbreviates a term built from `cellRange`. -/
scoped macro "RngY" : term => `(cellRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RngY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GP

set_option hygiene false in
/-- `GP` abbreviates a term built from `cellGradePass`. -/
scoped macro "GP" : term => `(cellGradePass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GEY

set_option hygiene false in
/-- `GEY` abbreviates a term built from `cellGradeE`. -/
scoped macro "GEY" : term => `(cellGradeE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.d)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GEY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CEY

set_option hygiene false in
/-- `CEY` abbreviates a term built from `cellCodeProj`. -/
scoped macro "CEY" : term => `(cellCodeProj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CEY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UReal_2

set_option hygiene false in
/-- `UReal` abbreviates a term built from `cellUnitReal`. -/
scoped macro "UReal" : term => `(cellUnitReal Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UReal_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY_2

set_option hygiene false in
/-- `LObjY` abbreviates a term built from `cellLObj`. -/
scoped macro "LObjY" : term => `(cellLObj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RY_2

set_option hygiene false in
/-- `RY` abbreviates `onePairRead Y`. -/
scoped macro "RY" : term => `(onePairRead Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EWY_2

set_option hygiene false in
/-- `EWY` abbreviates a term built from `ReadWords.Words`. -/
scoped macro "EWY" : term => `(ReadWords.Words (ReadWords.extRead (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores.read))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EWY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FullCY_2

set_option hygiene false in
/-- `FullCY` abbreviates a term built from `cellExtFullAct`. -/
scoped macro "FullCY" : term =>
  `(cellExtFullAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
  Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
  Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
  Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FullCY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YB_2

set_option hygiene false in
/-- `YB` abbreviates a term built from `baseY`. -/
scoped macro "YB" : term => `(baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YB_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PcY_2

set_option hygiene false in
/-- `PcY` abbreviates a term built from `baseCar`. -/
scoped macro "PcY" : term =>
  `(baseCar (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer (rightFine Y.M
  Y.xfer)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PcY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.passcY_3

set_option hygiene false in
open scoped PcY_2 in
/-- `passcY` abbreviates a term built from `Fine.passesCarrier_word`. -/
scoped macro "passcY" : term => `(Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY)
  (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
  (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
  (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.passcY_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BBY_2

set_option hygiene false in
/-- `BBY` abbreviates a term built from `baseFrameBank`. -/
scoped macro "BBY" : term => `(baseFrameBank (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer
  (rightFine Y.M Y.xfer)) Y.xfer C Y.positive Y.conj Y.keep Y.roots finite Y.O.sort)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BBY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FmY_2

set_option hygiene false in
/-- `FmY` abbreviates a term built from `Y.M.pairFam`. -/
scoped macro "FmY" : term => `(Y.M.pairFam Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FmY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.c0Y_2

set_option hygiene false in
open scoped FmY_2 in
/-- `c0Y` abbreviates `((Y.lastSlotL, Y.lastSlotR) : Fin (FmY).hL × Fin (FmY).hR)`. -/
scoped macro "c0Y" : term => `(((Y.lastSlotL, Y.lastSlotR) : Fin (FmY).hL × Fin (FmY).hR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.c0Y_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtF_2

set_option hygiene false in
open scoped c0Y_2 in
/-- `ExtF` abbreviates a term built from `famExt`. -/
scoped macro "ExtF" : term => `(famExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj
  Y.keep Y.roots Y.hw (c0Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtF_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hLY_2

set_option hygiene false in
open scoped c0Y_2 in
/-- `hLY` abbreviates a term built from `famCellLetter_real`. -/
scoped macro "hLY" : term => `(famCellLetter_real Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hLY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWY_2

set_option hygiene false in
open scoped «ExtCY» ExtF_2 hLY_2 in
/-- `hWY` abbreviates `wordReal_eq (ExtF) (ExtCY) (hLY)`. -/
scoped macro "hWY" : term => `(wordReal_eq (ExtF) (ExtCY) (hLY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uLY_2

set_option hygiene false in
open scoped c0Y_2 in
/-- `uLY` abbreviates a term built from `famLetterTwist`. -/
scoped macro "uLY" : term => `(famLetterTwist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uLY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WTF_2

set_option hygiene false in
open scoped ExtF_2 uLY_2 in
/-- `WTF` abbreviates `BimCat.wordTwist (ExtF) (ExtF) (uLY)`. -/
scoped macro "WTF" : term => `(BimCat.wordTwist (ExtF) (ExtF) (uLY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WTF_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ActF_2

set_option hygiene false in
/-- `ActF` abbreviates a term built from `pairAct`. -/
scoped macro "ActF" : term => `(pairAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
    Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj
  Y.keep Y.roots C finite)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ActF_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SidesF_2

set_option hygiene false in
open scoped c0Y_2 in
/-- `SidesF` abbreviates a term built from `famSides`. -/
scoped macro "SidesF" : term =>
  `(famSides Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj
  Y.keep Y.roots Y.hw (c0Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SidesF_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FRealF_2

set_option hygiene false in
open scoped c0Y_2 in
/-- `FRealF` abbreviates a term built from `famUnitReal`. -/
scoped macro "FRealF" : term => `(famUnitReal Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
    Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res
    Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.hw (c0Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FRealF_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftF_2

set_option hygiene false in
open scoped ActF_2 c0Y_2 in
/-- `LiftF` abbreviates a term built from `Y.M.famLift`. -/
scoped macro "LiftF" : term =>
  `(Y.M.famLift Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
  (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (ActF)
  (famRangeM Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (famCup_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
  (famCap_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
  (famSeed_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
  (famZL_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (famZR_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (fam_shore_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (pairAct_finite Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots) (c0Y)
  (famHb Y.M Y.xfer Y.d Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftF_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacF_2

set_option hygiene false in
open scoped c0Y_2 in
/-- `VacF` abbreviates a term built from `famVacLift`. -/
scoped macro "VacF" : term => `(famVacLift Y.M Y.xfer Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (c0Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacF_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BothF_2

set_option hygiene false in
open scoped FmY_2 LiftF_2 SidesF_2 VacF_2 in
/-- `BothF` abbreviates a term built from `x`. -/
scoped macro "BothF" : term => `(fun (x : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)) =>
  Sum.rec (motive := fun x => TotalZeroLift ((SidesF) (Sum.elim id id x))) (fun k => (LiftF) k) (fun k => (VacF) k) x)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BothF_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FB_2

set_option hygiene false in
open scoped BothF_2 ExtF_2 FRealF_2 SidesF_2 c0Y_2 in
/-- `FB` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped macro "FB" : term => `(Detectors.Alpha.liftFamily (D := ExtF) (S := SidesF) (side := Sum.elim id id)
  (fun k => ((FRealF) k).toReal) (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract)
  (famBoth_fix Y.M Y.xfer Y.d Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y)
    (famVacLift_fix Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (c0Y)))
  (famHut Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y))
  (famBoth_law Y.M Y.xfer Y.d Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FB_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.symmB

set_option hygiene false in
open scoped c0Y_2 in
/-- `symmB` abbreviates a term built from `famBothLifts_symm`. -/
scoped macro "symmB" : term => `(famBothLifts_symm Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.symmB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GC_2

set_option hygiene false in
/-- `GC` abbreviates `Y.gradeSortCode Hd`. -/
scoped macro "GC" : term => `(Y.gradeSortCode Hd)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GC_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZC_2

set_option hygiene false in
/-- `ZC` abbreviates `Y.centreSortCode Hz`. -/
scoped macro "ZC" : term => `(Y.centreSortCode Hz)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZC_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lI

set_option hygiene false in
/-- `lI` abbreviates `Y.cellSlotImage g false Y.lastSlotL`. -/
scoped macro "lI" : term => `(Y.cellSlotImage g false Y.lastSlotL)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lI

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rI

set_option hygiene false in
/-- `rI` abbreviates `Y.cellSlotImage g true Y.lastSlotR`. -/
scoped macro "rI" : term => `(Y.cellSlotImage g true Y.lastSlotR)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rI

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hlI

set_option hygiene false in
/-- `hlI` abbreviates `(Y.cellSlotImage_spec g false Y.lastSlotL).symm`. -/
scoped macro "hlI" : term => `((Y.cellSlotImage_spec g false Y.lastSlotL).symm)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hlI

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hrI

set_option hygiene false in
/-- `hrI` abbreviates `(Y.cellSlotImage_spec g true Y.lastSlotR).symm`. -/
scoped macro "hrI" : term => `((Y.cellSlotImage_spec g true Y.lastSlotR).symm)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hrI

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TZR

set_option hygiene false in
open scoped c0Y_2 hlI lI in
/-- `TZR` abbreviates a term built from `famLiftTwistKR`. -/
scoped macro "TZR" : term => `(famLiftTwistKR Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g
    Y.lastSlotL (lI) (hlI)
  (.inr Y.lastSlotL) (.inr (lI)) rfl rfl)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TZR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TZL

set_option hygiene false in
open scoped c0Y_2 hrI rI in
/-- `TZL` abbreviates a term built from `famLiftTwistKL`. -/
scoped macro "TZL" : term => `(famLiftTwistKL Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g
    Y.lastSlotR (rI) (hrI)
  (.inl Y.lastSlotR) (.inl (rI)) rfl rfl)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TZL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TVR

set_option hygiene false in
open scoped c0Y_2 hlI lI in
/-- `TVR` abbreviates a term built from `famVacLiftTwistR`. -/
scoped macro "TVR" : term => `(famVacLiftTwistR Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g
    Y.lastSlotL (lI) (hlI)
  (.inr Y.lastSlotL) (.inr (lI)) rfl rfl)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TVR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TVL

set_option hygiene false in
open scoped c0Y_2 hrI rI in
/-- `TVL` abbreviates a term built from `famVacLiftTwistL`. -/
scoped macro "TVL" : term => `(famVacLiftTwistL Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y) g
    Y.lastSlotR (rI) (hrI)
  (.inl Y.lastSlotR) (.inl (rI)) rfl rfl)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TVL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rng

set_option hygiene false in
/-- `Rng` abbreviates a term built from `cellRange`. -/
scoped notation "Rng" => cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rng

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObj_2

set_option hygiene false in
/-- `LObj` abbreviates a term built from `cellLObj`. -/
scoped notation "LObj" => cellLObj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObj_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Alph

set_option hygiene false in
/-- `Alph` abbreviates a term built from `cellLastAlphabet`. -/
scoped notation "Alph" => cellLastAlphabet M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Alph

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YB_3

set_option hygiene false in
/-- `YB` abbreviates `baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))`. -/
scoped notation "YB" => baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YB_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CBase

set_option hygiene false in
/-- `CBase` abbreviates a term built from `cellLastBase`. -/
scoped notation "CBase" => cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CBase

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CR

set_option hygiene false in
/-- `CR` abbreviates a term built from `cellLastRead`. -/
scoped notation "CR" => cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PB

set_option hygiene false in
/-- `PB` abbreviates a term built from `baseCar`. -/
scoped notation "PB" => baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PBY

set_option hygiene false in
/-- `PBY` abbreviates a term built from `baseCar`. -/
scoped notation "PBY" => baseCar (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer
  (rightFine Y.M Y.xfer))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PBY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PassY_2

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 URealY_2 «VacY» in
/-- `PassY` abbreviates a term built from `Detectors.Alpha.liftVacPassages`. -/
scoped notation "PassY" => Detectors.Alpha.liftVacPassages (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PassY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NativeY

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 URealY_2 «VacY» in
/-- `NativeY` abbreviates a term built from `Detectors.Alpha.liftVacuaNative`. -/
scoped notation "NativeY" => Detectors.Alpha.liftVacuaNative (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NativeY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ePos

set_option hygiene false in
open scoped CategoryTheory in
/-- `ePos` abbreviates `M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀`. -/
scoped notation "ePos" => M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ePos

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hostL

set_option hygiene false in
/-- `hostL` abbreviates a term built from `M.leftSide.shoreHost`. -/
scoped notation "hostL" => M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
  (M.outerFamily.sort_slotAt true r₀)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hostL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hostRR

set_option hygiene false in
/-- `hostRR` abbreviates a term built from `M.rightSide.shoreHost`. -/
scoped notation "hostRR" => M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
  (M.outerFamily.sort_slotAt false l₀)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hostRR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jA_jD

set_option hygiene false in
/-- `jA` abbreviates `cellJA M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz`. -/
scoped notation "jA" => cellJA M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz

set_option hygiene false in
/-- `j_d` abbreviates `cellJD M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz`. -/
scoped notation "j_d" => cellJD M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jA_jD

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.iL_iR_etc

set_option hygiene false in
/-- `iL` abbreviates `M.outerFamily.slotAt O.sort true r₀`. -/
scoped notation "iL" => M.outerFamily.slotAt O.sort true r₀

set_option hygiene false in
/-- `iR` abbreviates `M.outerFamily.slotAt O.sort false l₀`. -/
scoped notation "iR" => M.outerFamily.slotAt O.sort false l₀

set_option hygiene false in
/-- `swR` abbreviates a term built from `carrierHom`. -/
scoped notation "swR" => carrierHom O.res hV hp (M.srcR1_hom.smul (hadamardClassScale (Fin q))) pR1 pL1

set_option hygiene false in
/-- `ιL` abbreviates a term built from `BimCat.cutι`. -/
scoped notation "ιL" => BimCat.cutι (M.leftSide.pos O hV (iL)) (M.leftSide.pos_central O hV (iL))
  (carrierData O.res M.L1 hV hp pL1).letter (M.leftSide.pos_idem O hV (iL)) (M.leftSide.pos_star O hV (iL))

set_option hygiene false in
/-- `ιR` abbreviates a term built from `BimCat.cutι`. -/
scoped notation "ιR" => BimCat.cutι (M.rightSide.pos O hV (iR)) (M.rightSide.pos_central O hV (iR))
  (carrierData O.res M.R1 hV hp pR1).letter (M.rightSide.pos_idem O hV (iR)) (M.rightSide.pos_star O hV (iR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.iL_iR_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SL_QL

set_option hygiene false in
/-- `QL` abbreviates `cellSquaresL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀`. -/
scoped notation "QL" => cellSquaresL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀

set_option hygiene false in
/-- `SL` abbreviates `cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀`. -/
scoped notation "SL" => cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SL_QL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CentresOne

set_option hygiene false in
/-- `CentresOne` abbreviates a term built from `cellHostCentresOne`. -/
scoped notation "CentresOne" => cellHostCentresOne M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CentresOne

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostR

set_option hygiene false in
/-- `HostR` abbreviates a term built from `cellHostRange`. -/
scoped notation "HostR" => cellHostRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw vacLaw symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LitU

set_option hygiene false in
/-- `LitU` abbreviates a term built from `cellLiteralUnits`. -/
scoped notation "LitU" => cellLiteralUnits M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
      l₀ hl₀ r₀ hr₀ hw vacLaw symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LitU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CCY_WdY_etc

set_option hygiene false in
/-- `CCY` abbreviates `c`. -/
scoped notation "CCY" => c

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CCY_WdY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LxY

set_option hygiene false in
open scoped «AlphY» in
/-- `LxY` abbreviates `(AlphY).rword (cellLiftLetter Y x)`. -/
scoped notation "LxY" => (AlphY).rword (cellLiftLetter Y x)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LxY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CCY_WdY_etc

set_option hygiene false in
open scoped «LxY» «RY» in
/-- `AY` abbreviates a term built from `RY`. -/
scoped notation "AY" => ((RY).tensorEquiv ((RY).evalTree (listPassive S (LxY)).tree)
  ((RY).wire (Y.sortRealized (CCY) hper).l)).trans (((listPassive S (LxY)).coord (RY)).prodCongr
    (wireWordCoords (RY) (Y.sortRealized (CCY) hper).l (Y.sortRealized (CCY) hper).word))

set_option hygiene false in
open scoped «LxY» «RY» in
/-- `BY` abbreviates a term built from `RY`. -/
scoped notation "BY" => ((RY).tensorEquiv ((RY).wire (Y.sortRealized (CCY) hper).l)
  ((RY).evalTree (listPassive S (LxY)).tree)).trans
    ((wireWordCoords (RY) (Y.sortRealized (CCY) hper).l (Y.sortRealized (CCY) hper).word).prodCongr
      ((listPassive S (LxY)).coord (RY)))

set_option hygiene false in
open scoped «RY» in
/-- `WdY` abbreviates `((RY).wire (Y.sortList c)).obj`. -/
scoped notation "WdY" => ((RY).wire (Y.sortList c)).obj

set_option hygiene false in
/-- `κY` abbreviates a term built from `Equiv.refl`. -/
scoped notation "κY" => (Equiv.refl (S.outer.X false × S.outer.X true)).prodCongr
  (cellKeptEquiv Y c.U)

set_option hygiene false in
/-- `ΨY` abbreviates a term built from `κY`. -/
scoped notation "ΨY" => (((κY).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _)).trans
  ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr
    (cellAppendEquiv Y c.U (cellLiftLetter Y x)).symm))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CCY_WdY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TxY

set_option hygiene false in
open scoped «AlphY» «RY» in
/-- `TxY` abbreviates a term built from `RY`. -/
scoped notation "TxY" => ((RY).evalTree (WireTree.ofList ((AlphY).rword (cellLiftLetter Y x)))).obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TxY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BXY

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `BXY` abbreviates `Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))`. -/
scoped notation "BXY" => Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BXY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SSY

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `SSY U` abbreviates a term built from `slotSpan`. -/
scoped notation "SSY" U:max => slotSpan Y.O (cellSlots Y) (Fine.wordTy (YB) ((CBaseY) U))
  (Fine.wordTy (YB) ((CBaseY) U))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SSY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Bv

set_option hygiene false in
open scoped «BB» CuI_dW Rb_2 lawsb_2 yE_RCo in
/-- `Bv i` abbreviates a term built from `X.L.complexEmbedding`. -/
scoped notation "Bv" i:max => X.L.complexEmbedding (cellTurnedScale Y X) • (Rb).unitValC (lawsb)
  (RecordDatum.ocomp (lawsb) (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
    (RecordDatum.otensor (lawsb) (yE i) (RecordDatum.oid (lawsb) [(Rb).dual dW])))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Bv

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FRY

set_option hygiene false in
open scoped «BWY» «PBY» in
/-- `FRY X` abbreviates a term built from `S.outer.framePassage`. -/
scoped notation "FRY" X => S.outer.framePassage (wordCar (PBY) ((BWY) X)) (Fine.lastTwo Y.O.sort)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FRY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CL

set_option hygiene false in
/-- `CL` abbreviates a term built from `cellLastRead`. -/
scoped notation "CL" => cellLastRead Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hostc

set_option hygiene false in
/-- `hostc` abbreviates a term built from `M.leftSide.shoreHost`. -/
scoped notation "hostc" => M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
  (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hostc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hostR

set_option hygiene false in
/-- `hostR` abbreviates a term built from `M.rightSide.shoreHost`. -/
scoped notation "hostR" => M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
  (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hostR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jL

set_option hygiene false in
/-- `jL` abbreviates a term built from `M.cellSplitCalALeft`. -/
scoped notation "jL" => (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jR

set_option hygiene false in
/-- `jR` abbreviates a term built from `M.cellSplitCalARight`. -/
scoped notation "jR" => (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CJ

set_option hygiene false in
/-- `CJ` abbreviates a term built from `cellCarJ`. -/
scoped notation "CJ" => cellCarJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CJ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PsJ

set_option hygiene false in
/-- `PsJ` abbreviates a term built from `cellPassJ`. -/
scoped notation "PsJ" => cellPassJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PsJ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PsJJ

set_option hygiene false in
/-- `PsJJ` abbreviates a term built from `cellPassJJ`. -/
scoped notation "PsJJ" => cellPassJJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PsJJ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uW

set_option hygiene false in
/-- `uW` abbreviates a term built from `cellGaugeW`. -/
scoped notation "uW" => cellGaugeW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IncC

set_option hygiene false in
/-- `IncC` abbreviates a term built from `cellInc`. -/
scoped notation "IncC" => cellInc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IncC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IPow

set_option hygiene false in
/-- `IPow` abbreviates a term built from `cellIncPow`. -/
scoped notation "IPow" => cellIncPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IPow

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PsJJc

set_option hygiene false in
/-- `PsJJc` abbreviates a term built from `cellPassJJc`. -/
scoped notation "PsJJc" => cellPassJJc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PsJJc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PsJcJJ

set_option hygiene false in
/-- `PsJcJJ` abbreviates a term built from `cellPassJcJJ`. -/
scoped notation "PsJcJJ" => cellPassJcJJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PsJcJJ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostW

set_option hygiene false in
/-- `HostW` abbreviates a term built from `cellHostW`. -/
scoped notation "HostW" => cellHostW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsW_WFPW_etc

set_option hygiene false in
/-- `PremI` abbreviates a term built from `I.premises`. -/
scoped notation "PremI" => I.premises rd hδ hX (I.readers rd hδ hX hw) (I.physVacua rd hδ hav hX hc₀) hcounts

set_option hygiene false in
/-- `WFPW` abbreviates a term built from `Np.bendWireFramePlacement`. -/
scoped notation "WFPW" => Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false

set_option hygiene false in
open scoped «Eb» in
/-- `lawsW` abbreviates `X.bendWireDatum_laws (Eb) false`. -/
scoped notation "lawsW" => X.bendWireDatum_laws (Eb) false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsW_WFPW_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AtI_2

set_option hygiene false in
/-- `AtI c` abbreviates a term built from `RecordDatum.WireCell.lifts`. -/
scoped notation "AtI" c:max => ((RecordDatum.WireCell.lifts I.cw).scalarLetterAlgebra
  (RecordDatum.WireCell.lifts_laws I.laws) (Set.range RecordDatum.wemb)).IsAtom c

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AtI_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.crComp

set_option hygiene false in
/-- `crComp` abbreviates a term built from `cellRead_comp`. -/
scoped notation "crComp" => cellRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.crComp

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.crId_crAppHom_etc

set_option hygiene false in
/-- `crAppHom` abbreviates a term built from `cellRead_appendIso_hom`. -/
scoped notation "crAppHom" => cellRead_appendIso_hom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])

set_option hygiene false in
/-- `crAppInv` abbreviates a term built from `cellRead_appendIso_inv`. -/
scoped notation "crAppInv" => cellRead_appendIso_inv Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])

set_option hygiene false in
/-- `crAssocComp` abbreviates a term built from `cellRead_associator_hom_comp'`. -/
scoped notation "crAssocComp" => cellRead_associator_hom_comp' Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])

set_option hygiene false in
/-- `crAssocInv` abbreviates a term built from `cellRead_associator_inv_wire`. -/
scoped notation "crAssocInv" => cellRead_associator_inv_wire Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])

set_option hygiene false in
/-- `crId` abbreviates a term built from `cellRead_id_of_coiso`. -/
scoped notation "crId" => cellRead_id_of_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])

set_option hygiene false in
/-- `crRUnitComp` abbreviates a term built from `cellRead_rightUnitor_inv_comp'`. -/
scoped notation "crRUnitComp" => cellRead_rightUnitor_inv_comp' Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])

set_option hygiene false in
/-- `crTensor` abbreviates a term built from `cellRead_tensorHom`. -/
scoped notation "crTensor" => cellRead_tensorHom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])

set_option hygiene false in
/-- `crUnitary` abbreviates `cellWordPass_unitary Y.M Y.xfer Y.O`. -/
scoped notation "crUnitary" => cellWordPass_unitary Y.M Y.xfer Y.O

set_option hygiene false in
/-- `crWhiskerLeft` abbreviates a term built from `cellRead_whiskerLeft_wire`. -/
scoped notation "crWhiskerLeft" => cellRead_whiskerLeft_wire Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.crId_crAppHom_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QPY_2

set_option hygiene false in
open scoped ExtCY_2 in
/-- `QPY c` abbreviates a term built from `ExtCY`. -/
scoped notation "QPY" c:max => (((ExtCY).side true).letterPassage c).tensorLeft (((ExtCY).side false).letterPassage c)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QPY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dltY

set_option hygiene false in
open scoped «CrossEY» «EDagCY» ExtCY_2 in
/-- `dltY` abbreviates a term built from `EDagCY`. -/
scoped notation "dltY" => (EDagCY).adjoint (Fine.twistedMul (ExtCY).Q (ExtCY).P (CrossEY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dltY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.muCY

set_option hygiene false in
open scoped «CrossEY» ExtCY_2 in
/-- `muCY` abbreviates `Fine.twistedMul (ExtCY).Q (ExtCY).P (CrossEY)`. -/
scoped notation "muCY" => Fine.twistedMul (ExtCY).Q (ExtCY).P (CrossEY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.muCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RCoY_2

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory ExtCY_2 «RlY» in
/-- `RCoY` abbreviates `RlY (ExtCY).Q.obj ⊗ RlY (ExtCY).P.obj`. -/
scoped notation "RCoY" => RlY (ExtCY).Q.obj ⊗ RlY (ExtCY).P.obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RCoY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dBY

set_option hygiene false in
/-- `dBY` abbreviates a term built from `BimCat.bimMonoidalDagger`. -/
scoped notation "dBY" => BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dBY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VY

set_option hygiene false in
open scoped RCoY_2 «RvY» «dBY» in
/-- `VY` abbreviates a term built from `ReadWords.realPassage`. -/
scoped notation "VY" => (ReadWords.realPassage (cellJVacCable
  Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer) :
  Structure.Passage (dBY) (RvY) (RCoY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LawY

set_option hygiene false in
/-- `LawY` abbreviates a term built from `cellVacLift_anchorLaw`. -/
scoped notation "LawY" => cellVacLift_anchorLaw Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LawY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FamY_2

set_option hygiene false in
open scoped «LawY» in
/-- `FamY` abbreviates a term built from `cellLastFamily`. -/
scoped notation "FamY" => cellLastFamily Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (LawY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FamY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VCY_RwY

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory LiftsY_2 in
/-- `RwY` abbreviates `((LiftsY) true).range ⊗ ((LiftsY) false).range`. -/
scoped notation "RwY" => ((LiftsY) true).range ⊗ ((LiftsY) false).range

set_option hygiene false in
/-- `VCY` abbreviates a term built from `cellJVacCable`. -/
scoped notation "VCY" => cellJVacCable Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VCY_RwY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wQP

set_option hygiene false in
/-- `wQP` abbreviates a term built from `FreeMonoidalCategory.tensor`. -/
scoped notation "wQP" => FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)))
  (FreeMonoidalCategory.of (Sum.inr (Sum.inl false)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wQP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HvY

set_option hygiene false in
/-- `HvY` abbreviates a term built from `CellJVacReads`. -/
scoped notation "HvY" => CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HvY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Yc

set_option hygiene false in
/-- `Yc` abbreviates `baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))`. -/
scoped notation "Yc" => baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Yc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Bc_2

set_option hygiene false in
/-- `Bc` abbreviates a term built from `baseFrameBank`. -/
scoped notation "Bc" => baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots finite O.sort

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Bc_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hacR

set_option hygiene false in
/-- `hacR` abbreviates a term built from `cellRightActual`. -/
scoped notation "hacR" => cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hacR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hunitR

set_option hygiene false in
/-- `hunitR` abbreviates a term built from `cellRightInputs`. -/
scoped notation "hunitR" =>
  (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).endUnit

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hunitR
