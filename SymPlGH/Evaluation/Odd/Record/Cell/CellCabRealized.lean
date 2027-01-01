module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairReadAt
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realization of a map of words of the cell as a map of the reading at the pair (Section 15)

Lemma 15.16 (the realisations of the probes in words on `W` and `Wᵛ`), Lemma 15.17 (every structural map lifts to the
transported objects).

* `wire_aread`: the reading of the word of a list in the reading at the pair is the realization word of the list;
* `realizeWire`: the realization of a map of words over the alphabet of the cell, as a map of the reading at the pair
  between the words of the realization lists.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EDagY Notation.AWY Notation.RY Notation.ExtCY_2

/-- **The reading of the word of a list in the reading at the pair is the realization word of the list.** -/
theorem wire_aread (l : List Bool) : Detectors.Alpha.aread (LObjY) ((RY).wire l).obj = (ExtCY).wordObj l := by
  have h : ((RY).wire l).obj = wire (LObjY) l := wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _
  rw [h]
  exact aread_wire _ _

/-- **The realization of a map of words over the alphabet of the cell as a map of the reading at the pair**, between
the words of the realization lists. -/
def realizeWire {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) :
    (RY).wire ((AlphY).rword U) ⟶ (RY).wire ((AlphY).rword W) :=
  ObjectProperty.homMk (InducedCategory.homMk
    (eqToHom (Y.wire_aread _) ≫ (AlphY).realize g.hom ≫ eqToHom (Y.wire_aread _).symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
