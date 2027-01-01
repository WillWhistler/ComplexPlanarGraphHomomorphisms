module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPaletteCodeRows
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyDecoder
public import SymPlGH.Bridge.ActualBoundarySubstitution

/-!
# Printed palette code as an exact copy-label realization

The source-paid labelled-code printer emits the same actual palette
code used by this local substitution certificate. The scalar is one;
the reversed-port table law uses Boolean equality's reversal
invariance.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

private theorem labelledCode_relabelColour
    {K : Type} [Field K] {palette : Palette K 2}
    {n : ℕ} {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).cert.labelledCode =
      diagram.cert.labelledCode := by
  cases h
  rfl

private theorem labelledCode_castPortCount
    {K : Type} [Field K] {palette : Palette K 2}
    {m n : ℕ} {word : Fin m → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (h : m = n) :
    (diagram.castPortCount h).cert.labelledCode =
      diagram.cert.labelledCode := by
  cases h
  rfl

/-- The actual fixed incidence copy row has exactly the palette code
printed by the uniform unary-degree writer. -/
theorem printedFixedCopyBoundary_labelledCode
    {K : Type} [Field K]
    (problem : WeightedInstance K 2)
    (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)
    (v : problem.Variable) :
    (printedFixedCopyBoundary problem palette resource v).cert.labelledCode =
      printedCopyPaletteCode palette resource
        (booleanCopyDegree problem v) := by
  unfold printedFixedCopyBoundary printedCopyPaletteCode
  rw [labelledCode_relabelColour,
    labelledCode_castPortCount]

/-- A temporary direct-copy label has the printed actual palette code
as its scalar-one oriented replacement. -/
noncomputable def booleanPrintedFixedCopyRealization
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanFiniteCopyResource P.palette)
    (newLeft newRight : List (Statement.Signature P.K 2))
    (v : problem.Variable) (labelNumber : ℕ)
    (htable : ∀ ports : Fin (booleanLeftArity problem v) → Fin 2,
      closedPaletteSignature (P.palette.extend newLeft newRight)
        (booleanLeftArity problem v) (false, labelNumber) ports =
        booleanLeftSignature problem
          (numbering.copyPortOrder problem) v ports) :
    AdjoinedGadgetRealization P newLeft newRight
      (booleanLeftArity problem v) (false, labelNumber) :=
  AdjoinedGadgetRealization.ofActualBoundary P newLeft newRight
    (booleanLeftArity problem v) (false, labelNumber)
    (printedFixedCopyBoundary problem P.palette resource v)
    (by
      intro ports
      calc
        (printedFixedCopyBoundary problem P.palette resource v).sourceValue
            ports =
          booleanLeftSignature problem
            (numbering.copyPortOrder problem) v
            (ports ∘ Fin.revPerm) :=
          printedFixedCopyBoundary_reversed_value
            problem numbering P.palette resource v ports
        _ = closedPaletteSignature (P.palette.extend newLeft newRight)
              (booleanLeftArity problem v) (false, labelNumber)
              (ports ∘ Fin.revPerm) :=
          (htable (ports ∘ Fin.revPerm)).symm)

/-- The gadget of the printed fixed copy realization is the printed copy palette code of the copy
    degree of `v`. -/
theorem booleanPrintedFixedCopyRealization_gadget
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanFiniteCopyResource P.palette)
    (newLeft newRight : List (Statement.Signature P.K 2))
    (v : problem.Variable) (labelNumber : ℕ)
    (htable : ∀ ports : Fin (booleanLeftArity problem v) → Fin 2,
      closedPaletteSignature (P.palette.extend newLeft newRight)
        (booleanLeftArity problem v) (false, labelNumber) ports =
        booleanLeftSignature problem
          (numbering.copyPortOrder problem) v ports) :
    (booleanPrintedFixedCopyRealization P problem numbering resource
      newLeft newRight v labelNumber htable).gadget =
        printedCopyPaletteCode P.palette resource
          (booleanCopyDegree problem v) := by
  unfold booleanPrintedFixedCopyRealization
    AdjoinedGadgetRealization.ofActualBoundary
  exact printedFixedCopyBoundary_labelledCode
    problem P.palette resource v

end SymPlGH.Bridge
