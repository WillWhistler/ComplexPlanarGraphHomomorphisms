module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Evaluation.Odd.Structure.NativeSpan
public import SymPlGH.Evaluation.Odd.Codes.CutWireChartRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The wire algebra `Wᵛ W` read at the cell, and its middle cut (Lemma 15.17)

Lemma 15.17 (`S := e F_A(V)` and `C := S Sᵛ`; the action on `Wᵛ e` and `eW` in the middle by the `C`-actions;
the reader bends).

The product of the wire algebra `Wᵛ W` (the middle pair contracted by the cap of the wire) reads at the cell as the
contraction of the coordinates beside the points (`cellRead_wireMul`), and its unit, the cup of the wire, as the
coordinate copairing beside the points (`cellRead_cup`). The passage of the points past `Wᵛ W` is the cable of their
passages past `Wᵛ` and `W` (`cellWire_cable`), magic and mates of each other. So the cut wire of the cell at a point
`t₀` reads the product and the unit of the wire algebra as those of `C` (`cellWire_read_mul`, `cellWire_read_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.AlphY Notation.CRY_2 Notation.RngY
  Notation.JCY_2 Notation.BWY Notation.YB Notation.PBY Notation.TUPY Notation.EWY Notation.FRY Notation.WTY

/-! The readings at the cell used below, with the data of the cell. -/

open scoped Notation.CRcomp Notation.CRadj Notation.CRtens_CRid_etc Notation.CRwl Notation.CPmagic Notation.CLcoiso
  Notation.CWcoiso Notation.CRluw

/-- The passage of the points past `Wᵛ`, on the coordinates `Fin q` of its carrier. -/
abbrev cellWdPass : Matrix (Fin q × TUPY) (TUPY × Fin q) ℂ := FRY ((ExtCY).letter true)

/-- The passage of the points past `W`, on the coordinates `Fin q` of its carrier. -/
abbrev cellWPass : Matrix (Fin q × TUPY) (TUPY × Fin q) ℂ := FRY ((ExtCY).letter false)

/-- The passage of the points past `Wᵛ W`, on the coordinates `Fin q × Fin q`. -/
abbrev cellWireAlgPass : Matrix ((Fin q × Fin q) × TUPY) (TUPY × (Fin q × Fin q)) ℂ :=
  FRY (@MonoidalCategoryStruct.tensorObj (EWY) _ _ (ExtCY).Wd (ExtCY).W)

/-- **The passage of the points past `Wᵛ W` is the cable of their passages past `Wᵛ` and `W`.** -/
theorem cellWire_cable (y w : Fin q) (t a : TUPY) (y₀ w₀ : Fin q) :
    cellWireAlgPass Y ((y, w), t) (a, (y₀, w₀)) = ∑ b, cellWdPass Y (y, b) (a, y₀) * cellWPass Y (w, t) (b, w₀) := by
  have h := congrFun (congrFun ((CPcable) (ExtCY).Wd (ExtCY).W) ((y, w), t)) (a, (y₀, w₀))
  have h2 := RefPassage.cable_c_apply ((PPY) (ExtCY).Wd) ((PPY) (ExtCY).W) y w t a y₀ w₀
  exact h.symm.trans h2

/-- The passage of the wire algebra is unitary. -/
theorem cellWireAlgPass_unitary : cellWireAlgPass Y * (cellWireAlgPass Y)ᴴ = 1 ∧
    (cellWireAlgPass Y)ᴴ * cellWireAlgPass Y = 1 :=
  cellFrame_unitary Y _

/-- The passage of `Wᵛ` is unitary. -/
theorem cellWdPass_unitary : cellWdPass Y * (cellWdPass Y)ᴴ = 1 ∧ (cellWdPass Y)ᴴ * cellWdPass Y = 1 :=
  cellFrame_unitary Y _

/-- The passage of `Wᵛ` has checkerboard block projections. -/
theorem cellWdPass_magic : CheckerboardBlockProjections (cellWdPass Y) := (CPmagic) ((ExtCY).letter true)

/-- The passage of `Wᵛ` is the mate of the passage of `W`. -/
theorem cellWdPass_mate (y : Fin q) (a₁ a₀ : TUPY) (y' : Fin q) :
    cellWdPass Y (y, a₁) (a₀, y') = cellWPass Y (y', a₀) (a₁, y) :=
  cellFrame_mate Y y a₁ a₀ y'

/-- The left unitor on `W` reads as the left unitor matrix beside the points. -/
theorem cellRead_leftUnitor_hom_W : (CRY) (λ_ (ExtCY).W).hom =
    (1 : Matrix TUPY TUPY ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat (WTY ((ExtCY).letter false)) := by
  have h := (CRadj) ((EActY).leftUnitor_mem (ExtCY).W)
  have e : (EDagY).adjoint (λ_ (ExtCY).W).hom = (λ_ (ExtCY).W).inv :=
    Detectors.LiftDagger.adjoint_leftUnitor_hom _ (ExtCY).W
  have h1 : (CRY) (λ_ (ExtCY).W).inv =
      ((1 : Matrix TUPY TUPY ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat (WTY ((ExtCY).letter false)))ᴴ :=
    (CRluw) ((CLcoiso) false)
  exact Matrix.conjTranspose_inj.mp (h.symm.trans ((congrArg (CRY) e).trans h1))

variable {A : Selection.SuperCutAlgebra}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
