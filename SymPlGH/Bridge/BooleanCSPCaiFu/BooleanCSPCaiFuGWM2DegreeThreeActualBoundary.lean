module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2ActualBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuForwardCopyIncidence
public import SymPlGH.Bridge.OuterPairContractionKernel

/-!
# Physical degree-three M₂ transfer boundary

Two EQ₃ vertices each have a named binary-generator lead on their
upper external port. A third named generator joins their remaining
ports. The cyclic boundary order is alternating
`[top₀, bottom₀, top₁, bottom₁]`, and its value equals the ordered
M₂ tensor after this explicit index assignment. All joins carry a
literal outer-plane certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram.HalfEdge
variable {K : Type} [Field K]

/-- `EQ₃` with a generator edge attached, the branch of `M₂`. -/
def guoWilliamsM2DegreeThreeBranch (a b : K) :=
  (guoWilliamsF2EqThree a b).attachTwoPortAtLast
    (guoWilliamsF2GeneratorBoundary a b) (by decide)

/-- The branch with its path edge attached. -/
def guoWilliamsM2DegreeThreePath (a b : K) :=
  (guoWilliamsM2DegreeThreeBranch a b).attachTwoPortAtLast
    (guoWilliamsF2GeneratorBoundary a b) (by decide)

end SymPlGH.Bridge
