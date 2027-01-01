module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOnePinProjectiveSource
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOrderedCopyTraceNamed

/-!
# One named outside-affine row with one actual right pin

The right row is selected by its original palette index. The copy
bound `max 4 arity` provides every equality fan used by the physical
readout. The actual right equality wire remains an explicit resource.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- Keep a named original right row at exactly the same index and with
the same ordered table in any direct-copy palette. -/
def CaiFuNamedRightTableResource.inBoundedCopy
    (P : Presentation 2) (arity bound : ℕ)
    (table : (Fin arity → Fin 2) → P.K)
    (right : CaiFuNamedRightTableResource P.palette arity table) :
    CaiFuNamedRightTableResource
      (caiFuBoundedCopyPalette P.palette.right bound)
      arity table :=
  ⟨right.label, right.arityEq, right.tableEq⟩

/-- The shared Lemmas 3.9/3.10 source package. A single actual right
pin of either colour turns through the named left EQ₂, and the source
row's outside-affine property selects a paid nontrivial projective
right unary. The physical source and target use one fixed copy bound.
The query removes the adjoined unary with exactly one original-bound
oracle instance. -/
theorem CaiFuNamedRightTableResource.projectiveTerminal_of_actualRightPin
    (P : Presentation 2) (arity : ℕ)
    (table : (Fin arity → Fin 2) → P.K)
    (right : CaiFuNamedRightTableResource P.palette arity table)
    (pinColour : Fin 2)
    (rightPin : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin 1 => false))
    (pinScalar : P.K) (hpinScalar : pinScalar ≠ 0)
    (hpin : ∀ state : Fin 2,
      rightPin.sourceValue ![state] =
        if state = pinColour then pinScalar else 0)
    (rightEquality : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin 2 => false))
    (hequality : ∀ x y : Fin 2,
      rightEquality.sourceValue ![x, y] =
        if x = y then 1 else 0)
    (houtside : ¬ IsCFGWBinaryAffine Complex.I
      ⟨arity, fun bits => presentationComplexEmbedding P (table bits)⟩) :
    CaiFuPhysicalProjectiveTerminal
      (caiFuBoundedCopyPresentation P (max 4 arity)) := by
  let bound := max 4 arity
  let Q := caiFuBoundedCopyPresentation P bound
  let wideRight := right.inBoundedCopy P arity bound table
  let source := wideRight.boundary
  have hsource (bits : Fin arity → Fin 2) :
      source.sourceValue bits = table bits :=
    wideRight.boundary_table bits
  have houtsideSource : ¬ IsCFGWBinaryAffine Complex.I
      ⟨arity, fun bits => presentationComplexEmbedding P
        (source.sourceValue bits)⟩ := by
    have htable : source.sourceValue = table := funext hsource
    simpa only [htable] using houtside
  let copyTwo := caiFuBoundedCopyNamedTwoAtBound
    P.palette.right bound (by dsimp [bound]; omega)
  let leftPin := turnOneNegativePort
    (caiFuBoundedCopyPalette P.palette.right bound) rightPin
    copyTwo.boundary
  have hleft (state : Fin 2) :
      leftPin.sourceValue ![state] =
        if state = pinColour then pinScalar else 0 := by
    change (turnOneNegativePort
      (caiFuBoundedCopyPalette P.palette.right bound) rightPin
      copyTwo.boundary).sourceValue ![state] = _
    rw [caiFuNamedCopyTwo_turnRightUnary_value]
    exact hpin state
  fin_cases pinColour
  · exact caiFuBoundedCopy_actualLeftZeroPin_projectiveTerminal
      P arity source leftPin pinScalar hpinScalar hleft
      rightEquality hequality houtsideSource
  · exact caiFuBoundedCopy_actualLeftOnePin_projectiveTerminal
      P arity source leftPin pinScalar hpinScalar hleft
      rightEquality hequality houtsideSource

end SymPlGH.Bridge
