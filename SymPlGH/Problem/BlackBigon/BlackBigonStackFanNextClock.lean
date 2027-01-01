module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanNextPort

/-!
# Read the folded black-bigon output on the next numbered row

The retired host leaves the physical and projected banks at the
same index. The next selected cut and both grafted decoder reads
use the surviving resolved bank of this very write.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev source (x : Input D) := publicBlockFaceMap (graph D x)
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  blackBigonStackFanRootProgram blackBigonProjectedSuccessorProgram projectedLiveHostRetirementProgram

end SymPlGH.Record
