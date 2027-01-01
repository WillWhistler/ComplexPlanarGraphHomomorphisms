module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePinTrace

/-!
# The grades form a group, and the doubled wire is graded

At a cell of the odd route the points of the last two slots are the pairs of points
`T = S.outer.Tup (Fine.lastTwo Y.O.sort)`. Identify them with a finite abelian group `G` (an
equivalence `e : T ≃ G`); a point `a` shifted by a grade `g` is `a + g := e⁻¹(e a + g)`
(`Codes.pinShift`). The doubled wire at the copied point pair is the wire algebra `Wᵛ W`, read on
the middle cut; its piece of grade `g` is cut out by the projection `(cellPinGrades Y e).proj g`,
the elements carrying the outer point `a + g` of `W` to the outer point `a` of `Wᵛ`.

* `cellPinShift_group`: **the grades form a group**: the shifts of the points by the grades compose
  as the grades add, the shift by `0` is the identity and the shift by `-g` undoes the shift by `g`;
  the shifts are the image of an injective homomorphism from the grades into the permutations of the
  points;
* `cellWire_graded`: **the doubled wire is graded**: the projections onto the pieces are
  self-adjoint, orthogonal and sum to the identity, so the wire is the direct sum of its pieces;
  they commute with the middle cut; the product carries the pieces of grades `g` and `h` into the
  piece of grade `g + h`, the unit lies in grade `0`, and the product restricted to the pieces of
  grades `g` and `h` is a coisometry onto the piece of grade `g + h`, with Gram `|S| |T| / q`.

Section 15.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Grades

open SymPlGH SymPlGH.Evaluation SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Record.RNatCell
open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted
    SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
  {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
    {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  (e : S.outer.Tup (Fine.lastTwo Y.O.sort) ≃ G)

/-- The shift of the points of the last two slots by a grade, as a permutation of the points. -/
def cellPinShiftPerm (g : G) : Equiv.Perm (S.outer.Tup (Fine.lastTwo Y.O.sort)) where
  toFun a := pinShift e a g
  invFun a := pinShift e a (-g)
  left_inv a := by
    change pinShift e (pinShift e a g) (-g) = a
    rw [pinShift_shift, add_neg_cancel, pinShift_zero]
  right_inv a := by
    change pinShift e (pinShift e a (-g)) g = a
    rw [pinShift_shift, neg_add_cancel, pinShift_zero]

/-- **The grades form a group** (Section 15.7): the shifts of the points of the last two slots by
the grades are the image of an injective homomorphism from the grades into the permutations of the
points; so the shift by `g + h` is the shift by `h` followed by the shift by `g`, the shift by `0`
is the identity, and the shift by `-g` undoes the shift by `g`. -/
theorem cellPinShift_group :
    ∃ φ : Multiplicative G →* Equiv.Perm (S.outer.Tup (Fine.lastTwo Y.O.sort)),
      Function.Injective φ ∧
      ∀ (g : G) (a : S.outer.Tup (Fine.lastTwo Y.O.sort)), φ (Multiplicative.ofAdd g) a =
        pinShift e a g := by
  refine ⟨⟨⟨fun g => cellPinShiftPerm Y e (Multiplicative.toAdd g), ?_⟩, ?_⟩, ?_, fun g a => rfl⟩
  · refine Equiv.ext fun a => ?_
    exact pinShift_zero e a
  · intro g h
    refine Equiv.ext fun a => ?_
    change pinShift e a (Multiplicative.toAdd g + Multiplicative.toAdd h) =
      pinShift e (pinShift e a (Multiplicative.toAdd h)) (Multiplicative.toAdd g)
    rw [pinShift_shift, add_comm]
  · intro g h hgh
    have ha := congrArg (fun σ : Equiv.Perm (S.outer.Tup (Fine.lastTwo Y.O.sort)) =>
      σ (e.symm 0)) hgh
    change pinShift e (e.symm 0) (Multiplicative.toAdd g) =
      pinShift e (e.symm 0) (Multiplicative.toAdd h) at ha
    exact Multiplicative.toAdd.injective ((pinShift_eq_iff e _ _ _).mp ha)

/-- **The doubled wire is graded** (Section 15.12): at the copied point pair
of the cell, the projections onto the pieces of the wire algebra by grade are self-adjoint, pairwise
orthogonal and sum to the identity, so that the wire is the direct sum of its pieces; they commute
with the middle cut; the product carries the pieces of grades `g` and `h` into the piece of grade
`g + h`, and the unit lies in the piece of grade `0`; on the middle cut the product restricted to
the pieces of grades `g` and `h` is a coisometry onto the piece of grade `g + h`, with Gram
`|S| |T| / q`. -/
theorem cellWire_graded :
    (∀ g, ((cellPinGrades Y e).proj g).IsHermitian) ∧
      (∀ g h, (cellPinGrades Y e).proj g * (cellPinGrades Y e).proj h =
        if g = h then (cellPinGrades Y e).proj g else 0) ∧
      ∑ g, (cellPinGrades Y e).proj g = 1 ∧
      (∀ g, (cellPinGrades Y e).proj g * cellMidPosRead Y =
        cellMidPosRead Y * (cellPinGrades Y e).proj g) ∧
      (∀ g h, (cellPinGrades Y e).proj (g + h) * cellWireMulM Y *
          (((cellPinGrades Y e).proj g * cellMidPosRead Y) ⊗ₖ
            ((cellPinGrades Y e).proj h * cellMidPosRead Y)) =
        cellWireMulM Y *
          (((cellPinGrades Y e).proj g * cellMidPosRead Y) ⊗ₖ
            ((cellPinGrades Y e).proj h * cellMidPosRead Y))) ∧
      (cellPinGrades Y e).proj 0 * wireUnit (S.outer.Tup (Fine.lastTwo Y.O.sort)) (Fin q) =
        wireUnit (S.outer.Tup (Fine.lastTwo Y.O.sort)) (Fin q) ∧
      ∀ g h, cellWireMulM Y * (cellMidPosRead Y ⊗ₖ cellMidPosRead Y) *
          (((cellPinGrades Y e).proj g * cellMidPosRead Y) ⊗ₖ
            ((cellPinGrades Y e).proj h * cellMidPosRead Y)) *
          (cellWireMulM Y * (cellMidPosRead Y ⊗ₖ cellMidPosRead Y))ᴴ =
        ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) •
          ((cellPinGrades Y e).proj (g + h) * cellMidPosRead Y) :=
  ⟨(cellPinGrades Y e).herm, (cellPinGrades Y e).mul, (cellPinGrades Y e).sum,
    cellPinGrades_comm Y e,
    cellPinGrades_mul Y e, cellPinGrades_one Y e, cellPinGrades_coiso Y e _ (cellWdPass_trace Y)⟩

end SymPlGH.Paper.Grades
