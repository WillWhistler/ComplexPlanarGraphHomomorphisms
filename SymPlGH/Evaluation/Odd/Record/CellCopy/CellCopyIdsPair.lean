module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyIds
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The identities of the letters carried to the pair of the cell (Section 15)

Lemma 15.17 (the transported `X^c`; at the pair of the cell it is `X`), Section 15 (the anchored realizations of the
probes and of the vacuum lifts).

At the pair of the cell the probes and the vacuum lifts of all the shores at the slots of the cell are realized as the
probes and the vacuum lifts of the cell, so the transports of their identities agree:

* `submatrix_cast_self`: a matrix read through the cast of its coordinates along an equality of a type with itself;
* `copyTransport_id_probe_pair₀`, `copyTransport_id_lift_pair₀`: the transports of the identities of the probes and
  of the vacuum lifts carried to the pair of the cell are those of the cell;
* `carriedAt_id_pair₀`: **the identity of every letter of the cell is carried to the pair of the cell**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker



/-- A matrix read through the cast of its coordinates along an equality of a type with itself. -/
theorem submatrix_cast_self {X A : Type} (h : A = A) (M : Matrix (X × A) (X × A) ℂ) :
    M.submatrix ((Equiv.refl X).prodCongr (Equiv.cast h).symm) ((Equiv.refl X).prodCongr (Equiv.cast h).symm) = M := by
  cases h
  rfl


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY
set_option maxHeartbeats 210000 in
/-- **At the pair of the cell the transport of the identity of a probe of the cell is that of the cell**: the probes
of all the shores at the slots of the cell are realized as the probes of the cell. -/
theorem copyTransport_id_probe_pair₀ (b : Bool) :
    copyTransport Y (𝟙 (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inl b))))) =
      (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _
        (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)))) := by
  cases b <;> rfl

set_option maxHeartbeats 850000 in
/-- **At the pair of the cell the transport of the identity of a vacuum lift of the cell is that of the cell**: the
vacuum lifts of all the shores at the slots of the cell are realized as the vacuum lifts of the cell. -/
theorem copyTransport_id_lift_pair₀ (b : Bool) :
    copyTransport Y (𝟙 (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr b))))) =
      (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _
        (FreeMonoidalCategory.of (Sum.inr (Sum.inr b)))) := by
  cases b <;> rfl

/-- **The identity of a letter of the cell is carried to the pair of the cell.** -/
theorem carriedAt_id_pair₀ (l : Bool ⊕ (Bool ⊕ Bool)) :
    CarriedAt Y (cellPair₀ Y) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (FreeMonoidalCategory.of l))
      (𝟙 (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of l))) := by
  rcases l with b | b | b
  · exact carriedAt_id_wire Y _ b
  · exact (carriedAt_pair₀_iff Y _ _).mpr ((submatrix_cast_self _ _).trans (copyTransport_id_probe_pair₀ Y b))
  · exact (carriedAt_pair₀_iff Y _ _).mpr ((submatrix_cast_self _ _).trans (copyTransport_id_lift_pair₀ Y b))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
