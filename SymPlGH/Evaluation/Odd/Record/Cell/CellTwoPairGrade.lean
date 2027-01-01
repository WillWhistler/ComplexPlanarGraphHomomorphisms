module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCutBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwoPairRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotConjSquare
public import SymPlGH.Evaluation.Odd.Detectors.BridgeSymmProj
public import SymPlGH.Evaluation.Odd.Detectors.BridgeRealize
public import SymPlGH.Evaluation.Odd.Detectors.BridgeRealizeLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The two-pair symmetry of the grade code at the cell (Lemma 15.17)

Lemma 15.17 (the relative crossing between the transports at two independent slot pairs is an
actual ordinary crossing whose square with the reverse is the identity; the crossings of the codes on their ranges
are the crossings of the lifts), Lemma 13.27 and Section 15.

The grade code is the anchored range `ι'' = k K` of the word `L` of the two total-zero lifts, realized in the word `U`
of the code by the isometry `K = j ι` (`gradeLiftReal_iso`). Its cut crossing through `U` is bridged, with `U` as its own
realization, to the passages of `L` read in `U`, `l_U = (Kᴴ ▷ U) P (U ◁ K)` (`gradeCutCab_bridgeU`), which carry the
projection `Π` of the code (`gradeLiftU_carried`) and are natural for every idempotent supported over the whole bank
(`gradeLiftU_natural`). The slot conjugates of `Π`, of the crossing and of `l_U` satisfy the same equations, so the
realized identity of `twoPairSymm_of_realized` follows from the double crossing of `l_U` with its slot conjugate on
the ranges `Q = Kᴴ K` of the lift words (`GradeLiftCore`): this is **the two-pair symmetry of the grade code**
(`gradeTwoPairSymm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] (dg : MonoidalDagger 𝒞)

/-- A composite of isometries is an isometry. -/
theorem iso_comp_iso {X Y Z : 𝒞} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ dg.adjoint f = 𝟙 X)
    (hg : g ≫ dg.adjoint g = 𝟙 Y) : (f ≫ g) ≫ dg.adjoint (f ≫ g) = 𝟙 X := by
  rw [dg.adjoint_comp, Category.assoc, ← Category.assoc g, hg, Category.id_comp, hf]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.GP_2 Notation.GEY_2
  Notation.CEY_2 Notation.LP Notation.UReal

/-! ### The realizations of the probes and of the total-zero lifts -/

open scoped Notation.LObjY Notation.RY Notation.EWY Notation.FullCY Notation.YB Notation.PcY Notation.passcY
  Notation.BBY

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)

/-! ### The word of the grade code and the realization of the lift word in it -/

set_option hygiene false in
local notation "UA" => Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList (Y.gradeSortCode Hd))).obj

set_option hygiene false in
local notation "TA" => Y.treeObj (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd)))

set_option hygiene false in
local notation "EA" => (Y.sortProj (Y.gradeSortCode Hd)).hom.hom

set_option hygiene false in
local notation "KA" => Y.gradeLiftInclW Hd ≫ (Y.sortIota (Y.gradeSortCode Hd)).hom

set_option hygiene false in
local notation "KhA" => (EDagY).adjoint (Y.gradeLiftInclW Hd ≫ (Y.sortIota (Y.gradeSortCode Hd)).hom)

set_option hygiene false in
local notation "PA" => Y.liftCab (Y.liftPairPass (.inr true) (.inr false))
  (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd)))

set_option hygiene false in
local notation "WG" => (RY).wire (Y.sortList (Y.gradeSortCode Hd))

/-- Maps of words in the wire with equal maps in the ambient are equal. -/
theorem homW_ext {A B : (RY).𝒜} {f g : A ⟶ B} (h : f.hom.hom = g.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (InducedCategory.hom_ext h)

/-! ### The realization and the ranges -/

/-- The realization of the lift word is an isometry. -/
theorem gradeLiftReal_iso : KA ≫ KhA = 𝟙 _ :=
  iso_comp_iso (EDagY) Y.gradeLiftIncl_iso (Y.sortIota_iso (Y.gradeSortCode Hd))

/-! ### The bridge with the word of the code as its own realization -/

/-! ### Actuality -/

/-- The realized grade lift is actual. -/
theorem gradeLiftReal_actual : KA ∈ (EActY).actual :=
  (EActY).comp_mem Y.gradeLiftIncl_actual (Y.sortIota_actual (Y.gradeSortCode Hd))

/-- **The cable of actual passages through a tree of letters is actual.** -/
theorem liftCab_actual {W : EWY} (Pb : ∀ b, W ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ W)
    (h : ∀ b, Pb b ∈ (EActY).actual) : ∀ x : WireTree, Y.liftCab Pb x ∈ (EActY).actual
  | .unit => (EActY).comp_mem ((EActY).rightUnitor_mem _) (ActualClass.leftUnitor_inv_mem _)
  | .letter b => h b
  | .tensor x y => (EActY).comp_mem (actual_associator_inv' _ _ _) ((EActY).comp_mem
      ((EActY).whiskerRight_mem _ (liftCab_actual Pb h x)) ((EActY).comp_mem ((EActY).associator_mem _ _ _)
        ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (liftCab_actual Pb h y)) (actual_associator_inv' _ _ _))))

/-! ### The equations as maps of words -/

/-! ### The two-pair symmetry -/

set_option maxHeartbeats 900000 in
/-- A map of words in the wire with an opened transport in the compressed bank has slot conjugates. -/
theorem exists_slotConj_act {U V : (RY).𝒜} {h : U ⟶ V} (hh : (RY).act h)
    (g : SlotPerm (S.outer.slotCount Y.O.sort)) :
    ∃ ψ : U ⟶ V, OpenedTr Y ψ.hom (kronConj (Y.O.res.α g) (cmpFM Y h)) :=
  let ⟨ψ, tψ, _⟩ := Y.exists_openedTr_of_mem₂ (Fine.compress_mem_kronConj (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (PcY) (passcY) (BBY) g (bank_slotExchange_cell Y g) (openedTr_of_act Y hh).2)
  ⟨ψ, tψ⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
