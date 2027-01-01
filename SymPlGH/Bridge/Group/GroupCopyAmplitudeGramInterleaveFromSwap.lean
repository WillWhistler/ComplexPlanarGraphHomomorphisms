module

public import SymPlGH.Bridge.Group.GroupCopyAmplitudeGramInterleaveRoute
public import SymPlGH.Bridge.Group.GroupCopyAmplitudeGramLayeredMatrix
public import SymPlGH.Bridge.Group.GroupCopyCableShuffleFromSwap

/-!
# The four-block Gram route from an actual constant-scalar swap

An actual two-wire crossing can be placed at each adjacent slot.
The positive adjacent word for the four-block permutation gives a
physical route. Its scalar and item count are explicit; extraction of
the word is not claimed to be a costed compiler here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Core

variable {F : Type} [Field F] {d : ℕ}

/-- At width zero the empty physical identity is the Gram route. -/
def actualCableGramInterleaveRouteZero (palette : Palette F d) :
    ActualCableGramInterleaveRoute palette 0 where
  code := OrderedGadget.identity F d 0
  actual := (paletteRectangularGadgetClass palette).identity_mem 0
  scalar := 1
  table := by
    intro row column
    have hrow : row = cableGramInterleaveAssignment 0 column := by
      funext index
      exact Fin.elim0 index
    have hsame : row = column := by
      funext index
      exact Fin.elim0 index
    rw [OrderedGadget.rectangularOperatorMatrix_square,
      OrderedGadget.operatorMatrix_identity]
    rw [Matrix.one_apply, ite_eq_left hsame, ite_eq_left hrow]
    simp

/-- The interleave route of width zero has no items. -/
@[simp] theorem actualCableGramInterleaveRoute_zero_itemCount
    (palette : Palette F d) :
    (actualCableGramInterleaveRouteZero palette).code.itemCount = 0 := by
  simp [actualCableGramInterleaveRouteZero]

namespace ActualCableAmplitudeGramLocals

variable {width : ℕ}
variable {palette : Palette F d}
variable {combine : (Fin width → Domain d) →
  (Fin width → Domain d) → (Fin width → Domain d)}
variable {mark conjugateMark : (Fin width → Domain d) → F}

end ActualCableAmplitudeGramLocals

end SymPlGH.Bridge
