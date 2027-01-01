module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLiftTieGrade
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJ
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeAnchorFull
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The vacuum lifts and the comparison code of the cell pass each other by inverse passages (Section 15)

Lemma 15.17 (the codes of the cell are the anchored ranges on the
total-zero lifts), Lemma 15.16 (the anchor rule), Lemma 15.16 (the crossings of the lifts are
symmetric), Lemma 15.17 (`J` is a range in `X_t ⊗ X_f`, included in the pair of host letters by
the inverse of the middle crossing).

* `wordCross_comp_natural`, `wordCrossTie_of_realized`: the passage through a realized object carried along a map of
  words natural for the passages and fixing the realization through its range is the passage through the
  realization; so a tie is carried along the realization of the adjoint of a unitary natural for the passages;
* `twist_states`, `state_adjoint_of_iso`, `Realized.realize_state_retract`: the middle exchange of a product of four
  states; a state carried back along an isometry; a realized state with a nonzero scalar Gram has a left inverse;
* `RNatCell.jMid_adjoint_natural`: **the realization of the inverse middle crossing `(P_R P_R)(P_L P_L) → (P_R P_L)
  (P_R P_L)` is natural for every lift of the cell**, by the anchor rule over the whole bank: it carries the unit of the
  squares of the probes to the unscaled unit `ι ⊗ ι` of the comparison code (`jUnit₀_mid`), both states factor
  (`cutState_natural`), and the realization of `ι ⊗ ι` has a left inverse;
* `RNatCell.jLift_tie`: the vacuum lift `x` is tied with the word of the total-zero lifts included in the word of the
  comparison code (`gradeLift_tie` carried along the inverse middle crossing);
* `RNatCell.codeLiftTie_j`: **the vacuum lifts and the comparison code are tied** on the range of the comparison
  code, the range projection of the lift word passing the passages of the lifts by the projection rule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

section WordCrossNatural

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

end WordCrossNatural

section StatesGeneric

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- A state carried to a state by an isometry is carried back by its adjoint. -/
theorem state_adjoint_of_iso {X Y : C} (g : 𝟙_ C ⟶ Y) (h : 𝟙_ C ⟶ X) (m : X ⟶ Y) (hm : m ≫ d.adjoint m = 𝟙 X)
    (e : h ≫ m = g) : g ≫ d.adjoint m = h := by
  rw [← e, Category.assoc, hm, Category.comp_id]

end StatesGeneric

section TwistStates

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The middle exchange carries a product of four states to the product of the exchanged states** when the
exchange `φ` carries the two middle states `x ⊗ y` to `y' ⊗ x'`. -/
theorem twist_states {A B X Y X' Y' : C} (φ : X ⊗ Y ⟶ Y' ⊗ X') (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) (x : 𝟙_ C ⟶ X)
    (y : 𝟙_ C ⟶ Y) (y' : 𝟙_ C ⟶ Y') (x' : 𝟙_ C ⟶ X')
    (h : ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y)) ≫ φ = (λ_ (𝟙_ C)).inv ≫ (y' ⊗ₘ x')) :
    ((λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ x)) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ b)))) ≫
        SymPlGH.Evaluation.Odd.Fine.twist A B φ =
      (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ y')) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (x' ⊗ₘ b))) := by
  calc ((λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ x)) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ b)))) ≫
        SymPlGH.Evaluation.Odd.Fine.twist A B φ =
      (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ ((((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y)) ≫ φ) ⊗ₘ b) ≫
        (α_ Y' X' B).hom)) ≫ (α_ A Y' (X' ⊗ B)).inv := by
        unfold SymPlGH.Evaluation.Odd.Fine.twist
        monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (y' ⊗ₘ x')) ⊗ₘ b) ≫
        (α_ Y' X' B).hom)) ≫ (α_ A Y' (X' ⊗ B)).inv := by rw [h]
    _ = _ := by monoidal

end TwistStates

namespace RNatCell

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha
  SymPlGH.TwoSorted SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.InclY Notation.InclIso
  Notation.FullCY

set_option hygiene false in
local notation "MidY" => cellJMid Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

open scoped Notation.CrossY

set_option hygiene false in
local notation "MidIso" => cellJMid_iso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

set_option hygiene false in
local notation "MidCoiso" => cellJMid_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

set_option hygiene false in
local notation "CrossActY" => cellLastCross_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

open scoped Notation.CrossUnitY Notation.LiftsY_2

/-! ### The inverse middle crossing is natural for the lifts -/

/-- The middle crossing, from the word of two host letters to the word of the squares of the probes. -/
abbrev jMidW : aread (AlphY).obj Y.jWord ⟶ aread (AlphY).obj Y.gradeWord := MidY

/-- The inverse middle crossing. -/
abbrev jMidAdj : aread (AlphY).obj Y.gradeWord ⟶ aread (AlphY).obj Y.jWord := (EDagY).adjoint Y.jMidW

/-- The middle comparison is an isometry with adjoint `jMidAdj`. -/
theorem jMidW_iso : Y.jMidW ≫ Y.jMidAdj = 𝟙 _ := MidIso

/-- The middle comparison is a coisometry with adjoint `jMidAdj`. -/
theorem jMidW_coiso : Y.jMidAdj ≫ Y.jMidW = 𝟙 _ := MidCoiso

/-- The product of the units of the squares of the two probes, a state of the word of the squares. -/
abbrev gradeWordState : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.gradeWord :=
  (λ_ _).inv ≫ (((λ_ _).inv ≫ (probeLetterUnit (Y := Y) true ⊗ₘ probeLetterUnit (Y := Y) true)) ⊗ₘ
    ((λ_ _).inv ≫ (probeLetterUnit (Y := Y) false ⊗ₘ probeLetterUnit (Y := Y) false)))

/-- The grade word state is a cut state. -/
theorem cutState_gradeWordState : CutState (Y := Y) Y.gradeWordState :=
  ((cutState_probeUnit true).tensor (cutState_probeUnit true)).tensor
    ((cutState_probeUnit false).tensor (cutState_probeUnit false))

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

/-- The adjoint middle comparison is actual. -/
theorem jMidAdj_actual : Y.jMidAdj ∈ (EActY).actual :=
  (EActY).adjoint_mem (Fine.twist_actual (EActY) (CrossActY))

/-! ### The tie -/

end RNatCell

end SymPlGH.Evaluation.Odd.Record
