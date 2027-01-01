module

public import SymPlGH.Paper.Grades
public import SymPlGH.Paper.ComponentGrades.Host

/-!
# The grades of a cell from the grades of a component

At a cell of the odd route the shifts of the points of the last two slots and the grading of the
doubled wire at the copied point pair are stated for an identification of the points with a finite
abelian group (`Paper.Grades.cellPinShift_group`, `Paper.Grades.cellWire_graded`). Here the group is
the grading group of a component of the unit: the product of the groups of grades of the two sides,
each constructed on the component and unique (`ComponentGrades.StrandComponent.existsUnique_grades`).
For every identification of the points with the grades of the component:

* `cellPinShift_group_ofComponent`: the shifts of the points by the grades form a group;
* `cellWire_graded_ofComponent`: the doubled wire at the copied point pair is graded by the grades,
  with the product a positive multiple of a coisometry on each pair of parts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.ComponentGrades

open SymPlGH SymPlGH.Evaluation SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Record.RNatCell
open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted
    SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Symmetric SymPlGH.Paper.Grades

universe u v

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
  {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
    {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {Dg : MonoidalDagger 𝒞} {Rd : PositiveRead Dg}

attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

set_option hygiene false in
local notation "TUPY" => S.outer.Tup (Fine.lastTwo Y.O.sort)

/-- **The shifts of the points of a cell by the grades of a component form a group**: for every
identification `e` of the points of the last two slots with the grades of a component of the unit,
the shifts are the image of an injective homomorphism from the grades into the permutations of the
points. -/
theorem cellPinShift_group_ofComponent (K : SymPlGH.Evaluation.Odd.Fine.CutStrands Rd)
    (e : TUPY ≃ K.KR.ι × K.KL.ι) :
    ∃ φ : Multiplicative (K.KR.ι × K.KL.ι) →* Equiv.Perm TUPY, Function.Injective φ ∧
      ∀ (g : K.KR.ι × K.KL.ι) (a : TUPY), φ (Multiplicative.ofAdd g) a = pinShift e a g :=
  cellPinShift_group Y e

/-- **The doubled wire of a cell is graded by the grades of a component**: for every identification
`e` of the points of the last two slots with the grades of a component of the unit, the projections
onto the parts are self-adjoint, orthogonal and sum to the identity, commute with the middle cut, the
product carries the parts of grades `g` and `h` into the part of grade `g + h`, the unit lies in the
part of grade `0`, and the product on the parts of grades `g` and `h` is `|S| |T| / q` times a
coisometry onto the part of grade `g + h`. -/
theorem cellWire_graded_ofComponent (K : SymPlGH.Evaluation.Odd.Fine.CutStrands Rd)
    (e : TUPY ≃ K.KR.ι × K.KL.ι) :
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
      (cellPinGrades Y e).proj 0 * wireUnit TUPY (Fin q) = wireUnit TUPY (Fin q) ∧
      ∀ g h, cellWireMulM Y * (cellMidPosRead Y ⊗ₖ cellMidPosRead Y) *
          (((cellPinGrades Y e).proj g * cellMidPosRead Y) ⊗ₖ
            ((cellPinGrades Y e).proj h * cellMidPosRead Y)) *
          (cellWireMulM Y * (cellMidPosRead Y ⊗ₖ cellMidPosRead Y))ᴴ =
        ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) •
          ((cellPinGrades Y e).proj (g + h) * cellMidPosRead Y) :=
  cellWire_graded Y e

end SymPlGH.Paper.ComponentGrades
