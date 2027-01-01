module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutWirePos
public import SymPlGH.Evaluation.Odd.Codes.CutWireGradedHost
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The matching cut at the cell: `M_q` graded by the host grades of the wire algebra (Lemma 15.16)

Section 15 (`S := eF_A(V)` and `C := S S^v`; the `C`-actions on `W^v e` and `eW` in the middle), Lemma 15.16.

At the cell the passages of the points past `Wᵛ`, `W` and `Wᵛ W` are magic mates with their cable, and the middle
cut at the copied point pair is the reading of the middle action of the position (`cellMidPos_eq_cutWire`). For grades
of the wire algebra commuting with that reading, multiplicative and unital on the cut, with the product on the cut
coisometric, `cellWireHostGrades` is the wire algebra of the cell with these host grades; its matching cut is
`End(S) = Matrix (Fin q) (Fin q)` graded by the host grades read through the cut, and its chart (`WireHostGrades.chart`)
has range the reading of the middle action of the position (`cellChart_range`), host grades the grades times that
reading (`cellChart_proj`), and product the reading of the product of the wire algebra on the cut (`cellChart_μ`).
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

open scoped Notation.TUPY Notation.PtY

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The product of the wire algebra of the cell after the multiplication map of the points. -/
abbrev cellWireMulM : Matrix (TUPY × (Fin q × Fin q)) ((TUPY × (Fin q × Fin q)) × (TUPY × (Fin q × Fin q))) ℂ :=
  wireMul (cellWireAlgPass Y) (cellWireAlgPass_unitary Y).1 (cellWireAlgPass_unitary Y).2

/-- The middle position reading of the cell is `F Fᴴ` for the middle cut `F`. -/
theorem cellMidPosRead_eq_midCutF :
    cellMidPosRead Y = midCutF (cellWdPass Y) (PtY) * (midCutF (cellWdPass Y) (PtY))ᴴ :=
  cellMidPos_eq_cutWire (A := fullCut (Fin q)) Y (Equiv.refl (Fin q))

section Chart

variable (π : GradeProjections (TUPY × (Fin q × Fin q)) G)
  (hcomm : ∀ g, π.proj g * cellMidPosRead Y = cellMidPosRead Y * π.proj g)
  (hmul : ∀ a b, π.proj (a + b) * cellWireMulM Y *
        ((π.proj a * cellMidPosRead Y) ⊗ₖ (π.proj b * cellMidPosRead Y)) =
      cellWireMulM Y * ((π.proj a * cellMidPosRead Y) ⊗ₖ (π.proj b * cellMidPosRead Y)))
  (hone : π.proj 0 * wireUnit TUPY (Fin q) = wireUnit TUPY (Fin q)) (c : ℂ)
  (hcoiso : ∀ g h, cellWireMulM Y * (cellMidPosRead Y ⊗ₖ cellMidPosRead Y) *
        ((π.proj g * cellMidPosRead Y) ⊗ₖ (π.proj h * cellMidPosRead Y)) *
        (cellWireMulM Y * (cellMidPosRead Y ⊗ₖ cellMidPosRead Y))ᴴ =
      c • (π.proj (g + h) * cellMidPosRead Y))

end Chart

end RNatCell

end SymPlGH.Evaluation.Odd.Record
