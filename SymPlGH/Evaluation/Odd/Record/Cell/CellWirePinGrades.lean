module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireHostGrades
public import SymPlGH.Evaluation.Odd.Codes.WirePinGrades
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The position grades of the wire algebra of the cell at the copied point pair (Lemma 15.16)

Section 15 (the `C`-actions on `W^v e` and `eW` in the middle), Lemma 15.16 (the position codes grade `C` by the
product `G` of the two position groups; the product on `C_g ⊗ C_h` is a coisometry onto `C_(g+h)`).

At the cell the points of the last two slots are the pairs `TUPY`; with an equivalence `e : TUPY ≃ G` onto an abelian
group, `cellPinGrades` are the grades of the wire algebra `Wᵛ W` by the shift of the outer point at the copied point
pair `t₀`: on the middle cut `End(S)`, `S = e W`, the grade `g` is `Σ_a B_a · B_(a+g)`, `B_a` the block of the passage
of the points past `Wᵛ` from `a` into `t₀`. They commute with the reading of the middle action of the position, are
multiplicative for the product of the wire algebra on it with the unit in grade `0`, and, when the blocks `B_a` have a
common trace `c`, the product on the cut is coisometric with Gram `c`: these are the premises of `cellWireHostGrades`
(`cellPinGrades_comm`, `_mul`, `_one`, `_coiso`), and `cellPinHostGrades` is the wire algebra of the cell with them.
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

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (e : TUPY ≃ G)

/-- **The position grades of the wire algebra of the cell** (Lemma 15.16): the grades by the shift of
the outer point at the copied point pair. -/
def cellPinGrades : GradeProjections (TUPY × (Fin q × Fin q)) G :=
  wirePinGrades (cellWdPass_unitary Y).1 (cellWdPass_magic Y) (PtY) e

/-- The pin grades commute with the middle position reading. -/
theorem cellPinGrades_comm (g : G) :
    (cellPinGrades Y e).proj g * cellMidPosRead Y = cellMidPosRead Y * (cellPinGrades Y e).proj g := by
  rw [cellMidPosRead_eq_midCutF]
  exact wirePinGrades_comm (cellWdPass_unitary Y).1 (cellWdPass_magic Y) (PtY) e g

/-- The pin grades are multiplicative for the wire multiplication. -/
theorem cellPinGrades_mul (a b : G) :
    (cellPinGrades Y e).proj (a + b) * cellWireMulM Y *
        (((cellPinGrades Y e).proj a * cellMidPosRead Y) ⊗ₖ ((cellPinGrades Y e).proj b * cellMidPosRead Y)) =
      cellWireMulM Y *
        (((cellPinGrades Y e).proj a * cellMidPosRead Y) ⊗ₖ ((cellPinGrades Y e).proj b * cellMidPosRead Y)) := by
  rw [cellMidPosRead_eq_midCutF]
  exact wirePinGrades_mul (cellWdPass_unitary Y).1 (cellWdPass_magic Y) (PtY) e (cellWdPass_mate Y)
    (cellWireAlgPass_unitary Y).1 (cellWireAlgPass_unitary Y).2 (cellWire_cable Y) a b

/-- The pin grade at `0` fixes the wire unit. -/
theorem cellPinGrades_one : (cellPinGrades Y e).proj 0 * wireUnit TUPY (Fin q) = wireUnit TUPY (Fin q) :=
  wirePinGrades_one (cellWdPass_unitary Y).1 (cellWdPass_magic Y) (PtY) e

/-- The pin grades are compatible with the adjoint multiplication when the block traces are constant. -/
theorem cellPinGrades_coiso (c : ℂ) (htr : ∀ a, (passageBlock (cellWdPass Y) (PtY) a).trace = c) (g h : G) :
    cellWireMulM Y * (cellMidPosRead Y ⊗ₖ cellMidPosRead Y) *
        (((cellPinGrades Y e).proj g * cellMidPosRead Y) ⊗ₖ ((cellPinGrades Y e).proj h * cellMidPosRead Y)) *
        (cellWireMulM Y * (cellMidPosRead Y ⊗ₖ cellMidPosRead Y))ᴴ =
      c • ((cellPinGrades Y e).proj (g + h) * cellMidPosRead Y) := by
  rw [cellMidPosRead_eq_midCutF]
  exact wirePinGrades_coiso (cellWdPass_unitary Y).1 (cellWdPass_magic Y) (PtY) e (cellWdPass_mate Y)
    (cellWireAlgPass_unitary Y).1 (cellWireAlgPass_unitary Y).2 (cellWire_cable Y) c htr g h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
