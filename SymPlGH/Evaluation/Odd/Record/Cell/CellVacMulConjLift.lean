module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeUnitConj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# B2 at the unscaled product of a vacuum of the cell (Lemma 15.16 and Section 15)

Section 15 (for a product the two units are fed and their nonzero output is the anchor),
Lemma 15.16 (the vacuum algebra on the letter of a lift, the product `(ι ⊗ ι) m ι^*` of
the split closed range), Section 15.

The unscaled product of the vacuum `b` of the cell, `(ι ⊗ ι) m ι^*` on the letter of its lift (`ι` the inclusion of
the letter into the probe, `m` the product of the probe), carries the tensor of two unscaled units of the vacuum to
the unscaled unit (`RNatCell.vacMul_anchor`): the unscaled unit lands on the unit of the probe
(`RNatCell.vacUnit₀_ιW`). The unscaled unit factors (`cutState_vacUnit₀`) and has the actual map back of the Gram of
the unit of the probe, so B2 holds at the unscaled product in the form of the slot-conjugate class carried by the
lifts (`RNatCell.conjLift_vacMul`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.EWY Notation.JCY_2 Notation.TEY Notation.RY Notation.crLetterY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y


set_option hygiene false in
set_option hygiene false in
local notation "WCY" b:max => Detectors.Alpha.wordChain (LiftsY) b

open scoped Notation.mulY

/-- **A unit carried by an inclusion to the unit of an algebra is carried by the compressed product to itself**: if
`u ι = η`, `η` is a left unit of `m` and `η ι' = u`, then `(u ⊗ u)(ι ⊗ ι) m ι' = u`. -/
theorem unit_anchor_of_incl {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {A B : 𝒞} {u : 𝟙_ 𝒞 ⟶ A} {ι : A ⟶ B} {η : 𝟙_ 𝒞 ⟶ B}
    {m : B ⊗ B ⟶ B} {ι' : B ⟶ A} (h1 : u ≫ ι = η)
    (hl : (λ_ B).inv ≫ (η ▷ B) ≫ m = 𝟙 B) (h3 : η ≫ ι' = u) :
    ((λ_ (𝟙_ 𝒞)).inv ≫ (u ⊗ₘ u)) ≫ (ι ⊗ₘ ι) ≫ m ≫ ι' = u := by
  have hl' : (λ_ B).inv ≫ (η ⊗ₘ 𝟙 B) ≫ m = 𝟙 B := by
    rw [MonoidalCategory.tensorHom_id]
    exact hl
  have h2 := unit_mul_anchor (Category.comp_id η) hl'
  calc ((λ_ (𝟙_ 𝒞)).inv ≫ (u ⊗ₘ u)) ≫ (ι ⊗ₘ ι) ≫ m ≫ ι'
      = (((λ_ (𝟙_ 𝒞)).inv ≫ ((u ≫ ι) ⊗ₘ (u ≫ ι))) ≫ m) ≫ ι' := by
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
    _ = u := by rw [h1, h2, h3]

/-- **The unscaled unit of a vacuum of the cell, carried into the probe, is the unit of the probe.** -/
theorem vacUnit₀_ιW (b : Bool) : vacUnit₀ Y b ≫ ((VacY) b).ιW = (WCY b).unit :=
  InducedCategory.hom_ext ((congrArg (· ≫ ((VacY) b).ι) ((VacY) b).unit).trans ((VacY) b).state)

/-- **The unscaled product of a vacuum carries the tensor of two unscaled units to the unscaled unit**
(Section 15). -/
theorem vacMul_anchor (b : Bool) :
    ((λ_ _).inv ≫ (vacUnit₀ Y b ⊗ₘ vacUnit₀ Y b)) ≫ mulY b = vacUnit₀ Y b := by
  have a := unit_anchor_of_incl (u := vacUnit₀ Y b) (ι := ((VacY) b).ιW) (η := (WCY b).unit) (m := (WCY b).mul)
    (ι' := (AWY).adjoint ((VacY) b).ιW) (vacUnit₀_ιW Y b) (WCY b).unit_mul rfl
  exact a

/-- The unscaled product of a vacuum of the cell is actual. -/
theorem vacMul_actual (b : Bool) : (mulY b).hom ∈ (EActY).actual :=
  (EActY).comp_mem (actual_tensorHom_mem (EActY) ((VacY) b).actual ((VacY) b).actual)
    ((EActY).comp_mem (probeMul_actual Y b) ((EActY).adjoint_mem ((VacY) b).actual))

/-- **B2 at the unscaled product of a vacuum of the cell** (Section 15): the anchors `u ⊗ u → u` of the
unscaled unit `u` of the vacuum carry their slot conjugates, with the map back of the adjoint of the unscaled unit. -/
theorem conjLift_vacMul (b : Bool) : ConjLiftForm (Y := Y) (Y.realizeWire (mulY b)) :=
  conjLift_of_conjAnchor Y (realizeWire_act' (vacMul_actual Y b)) _ _
    ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire (vacMul_anchor Y b)))
    (conjAnc_of_retract (conjNat_tensorStates (cutState_vacUnit₀ Y b).conj_nat (cutState_vacUnit₀ Y b).conj_nat)
      (cutState_vacUnit₀ Y b).conj_nat (realizeWire_act' (vacUnitRetr_actual Y b)) (cellVacSupport_ne Y b)
      (realizeWire_back (vacUnit₀_back Y b)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
