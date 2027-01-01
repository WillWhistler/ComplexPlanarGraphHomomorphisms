module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2DegreeFourActualBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2ActualBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuForwardCopyIncidence
public import SymPlGH.Bridge.OuterPairContractionKernel

/-!
# Physical degree-four M₂ transfer boundary

Each EQ₄ copy vertex has one positive external port, one port
leading to an external named generator, and two middle ports. The
two middle ports are joined pairwise by two more named generators.
The surviving cyclic boundary order is
`[top₀, bottom₀, top₁, bottom₁]`. Adjacent wrap closures give a
literal planar four-port diagram and the exact printed M₂ tensor.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram.HalfEdge
variable {K : Type} [Field K]

/-- `EQ₄` with a generator edge attached, the first branch of `M₂`. -/
def guoWilliamsM2DegreeFourBranch (a b : K) :=
  (guoWilliamsF2DegreeFourEq a b).attachTwoPortAtLast
    (guoWilliamsF2GeneratorBoundary a b) (by decide)

/-- The branch with a first path edge attached. -/
def guoWilliamsM2DegreeFourPathOne (a b : K) :=
  (guoWilliamsM2DegreeFourBranch a b).attachTwoPortAtLast
    (guoWilliamsF2GeneratorBoundary a b) (by decide)

/-- The branch with both path edges attached. -/
def guoWilliamsM2DegreeFourPathTwo (a b : K) :=
  (guoWilliamsM2DegreeFourPathOne a b).attachTwoPortAtLast
    (guoWilliamsF2GeneratorBoundary a b) (by decide)

end SymPlGH.Bridge
