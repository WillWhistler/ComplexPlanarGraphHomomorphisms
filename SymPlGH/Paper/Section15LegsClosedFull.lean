module

public import SymPlGH.Paper.Section15LegsClosedToInputProgram
public import SymPlGH.Paper.Section15LegsDiagramsFull

/-!
# Lemma 15.6 (legs), with the closed diagrams

* `FramedCyclicPresentation.legs_diagrams`: **Lemma 15.6(a)**, second clause. The closed diagrams
  of the normalised block and the instances of the local palette are each evaluated by one query
  to the other;
* `FramedCyclicPresentation.legs_residue_to_diagramBits`: an instance of the local palette is
  evaluated by one closed diagram, written with its numbers of tensors;
* `FramedCyclicPresentation.lemma_15_6_full_diagrams`: **Lemma 15.6**: both clauses of (a) for the
  diagrams, and (b).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open Section15LegsPerList
open Matrix
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {entryPeriod : ℕ} (C : FramedCyclicPresentation D entryPeriod)

/-- **Lemma 15.6(a)**, second clause. The closed diagrams of the normalised block, each given by
the list of its tensors, its weights and its wires, and the instances of the local palette are each
evaluated by one query to the other. -/
theorem legs_diagrams :
    Nonempty (StructuredFiniteQuery (ClosedLegDiagram.listedBits C.palette C.tagPeriod)
      (residueInputBits (localPalette D entryPeriod)) (ValueBits C.field) (ValueBits P.field)
      ClosedLegDiagram.value (residueValue (localPalette D entryPeriod))) ∧
    Nonempty (StructuredFiniteQuery (residueInputBits (localPalette D entryPeriod))
      (ClosedLegDiagram.listedBits C.palette C.tagPeriod) (ValueBits P.field) (ValueBits C.field)
      (residueValue (localPalette D entryPeriod)) ClosedLegDiagram.value) := by
  obtain ⟨back⟩ := C.exists_fromLocalFiniteQuery
  exact ⟨⟨C.toLocalFiniteQuery.comp
      (ClosedLegDiagram.toClosedInputQuery C.tag_period_positive C.leftDivides' C.rightDivides' C.bundleIdentity)⟩,
    ⟨(CyclicTaggedInput.toClosedDiagramQuery C.tag_period_positive C.leftDivides' C.rightDivides').comp back⟩⟩

/-- An instance of the local palette is evaluated by one closed diagram of the normalised block,
written with its numbers of tensors. -/
theorem legs_residue_to_diagramBits :
    Nonempty (StructuredFiniteQuery (residueInputBits (localPalette D entryPeriod))
      (ClosedLegDiagram.bits C.palette C.tagPeriod) (ValueBits P.field) (ValueBits C.field)
      (residueValue (localPalette D entryPeriod)) ClosedLegDiagram.value) := by
  obtain ⟨back⟩ := C.exists_fromLocalFiniteQuery
  exact ⟨(CyclicTaggedInput.toClosedDiagramQueryBinary C.tag_period_positive C.leftDivides' C.rightDivides').comp back⟩

/-- **Lemma 15.6 (legs).** (a) For every list of sides and of degrees modulo the period, the
values of the gadgets with such terminals lie on finitely many lines if and only if the values of
the diagrams on such legs do; and the closed diagrams, each given by the list of its tensors, its
weights and its wires, and the instances are each evaluated by one query to the other. (b) For a
leg of degree `u` and `k ≥ 1` with `k ≡ u` for a left leg, the map `e_x ↦ e_x^{⊗k}`, and with
`k ≡ -u` for a right leg, the map `e_y ↦ (C̃ e_y)^{⊗k}`, `C̃ = C/√n` the normalised weighted matrix,
is an isometry into `k` legs `L_1`. No hypothesis of finite type is used. -/
theorem lemma_15_6_full_diagrams :
    (∀ (n : ℕ) (word : Fin n → Bool) (tags : Fin n → Fin C.tagPeriod),
      (unmarkedRaysAt (localPalette D entryPeriod) word
          (tagCharge (localPalette D entryPeriod) word fun i => (tags i).val)).Finite ↔
        (LegDiagram.raysAt C.palette C.tagPeriod word tags).Finite) ∧
    Nonempty (StructuredFiniteQuery (ClosedLegDiagram.listedBits C.palette C.tagPeriod)
      (residueInputBits (localPalette D entryPeriod)) (ValueBits C.field) (ValueBits P.field)
      ClosedLegDiagram.value (residueValue (localPalette D entryPeriod))) ∧
    Nonempty (StructuredFiniteQuery (residueInputBits (localPalette D entryPeriod))
      (ClosedLegDiagram.listedBits C.palette C.tagPeriod) (ValueBits P.field) (ValueBits C.field)
      (residueValue (localPalette D entryPeriod)) ClosedLegDiagram.value) ∧
    (∀ (u : Fin C.tagPeriod) (k : ℕ), 1 ≤ k → k % C.tagPeriod = u.val →
      (copyLeft (q := q) k)ᴴ * copyLeft (q := q) k = (1 : Matrix (Fin q) (Fin q) ℂ)) ∧
    (∀ (u : Fin C.tagPeriod) (k : ℕ), 1 ≤ k → (k + u.val) % C.tagPeriod = 0 →
      (C.copyRight k)ᴴ * C.copyRight k = (1 : Matrix (Fin q) (Fin q) ℂ)) :=
  ⟨fun _ word tags => C.legs_diagrams_lines word tags, C.legs_diagrams.1, C.legs_diagrams.2,
    C.lemma_15_6_full.2⟩

/-- **Lemma 15.6 (legs).** The printed statement: `SymPlGH.TwoSorted.FramedCyclicPresentation.lemma_15_6_full_diagrams`. -/
alias _root_.SymPlGH.Paper.PrintedFirstB.lemma_15_6_printed := SymPlGH.TwoSorted.FramedCyclicPresentation.lemma_15_6_full_diagrams

end SymPlGH.TwoSorted.FramedCyclicPresentation
