module

public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenStack
public import SymPlGH.Problem.BlackLeaf.BlackLeafProjectedCut

/-!
# The frozen stack replay at an actual black-leaf cut

The two numbered marks follow from the placed inverse face.
They justify the two stack openings even inside saved passages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation SymPlGH.NativeOwner
open SymPlGH.TwoSorted.NativeFringeEntry

attribute [local irreducible] blackLeafResolvedFreezeProgram blackLeafFrozenStackRuntimeProgram
  blackLeafStackRuntimeProgram blackBigonStackReplayRetainedProgram

end SymPlGH.Record
