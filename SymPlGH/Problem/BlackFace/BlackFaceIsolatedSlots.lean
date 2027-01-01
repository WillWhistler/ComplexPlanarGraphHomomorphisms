module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalShapeRows
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue

/-!
# Isolated vertices are nullary in the written exterior

An original zero-degree site has no dart in either orientation.
The written site nevertheless retains its original vertex row, so
its mark value goes in one zero-arity coupon.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)

attribute [local irreducible] publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots

end SymPlGH.Record
