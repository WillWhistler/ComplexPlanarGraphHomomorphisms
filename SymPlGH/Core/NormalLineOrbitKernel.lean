module

public import SymPlGH.Core.NormalCommutantEigenbasisProjector
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
/-!
# Kernel model from an arbitrary normal line stabilizer

Passing to the span of the distinguished line's orbit removes the
orbit-spanning hypothesis from the commutant kernel theorem. The
construction remains over the original field. It still assumes a
line with the specified exact stabilizer; constructing such a line
from a subspace is a separate Plücker step.
-/

@[expose] public section

namespace SymPlGH

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

/-- The span of the orbit of one vector. -/
def normalLineOrbitSpan
    (representation : G →* (V ≃ₗ[K] V)) (v : V) :
    Submodule K V :=
  Submodule.span K (Set.range (fun g : G => representation g v))

/-- The orbit span is finite dimensional. -/
theorem normalLineOrbitSpan_finiteDimensional
    (representation : G →* (V ≃ₗ[K] V)) (v : V)
    [FiniteDimensional K V] :
    FiniteDimensional K (normalLineOrbitSpan representation v) :=
  inferInstance

/-- The span of the orbit of a vector is finite-dimensional. -/
noncomputable instance normalLineOrbitSpan_fd
    (representation : G →* (V ≃ₗ[K] V)) (v : V)
    [FiniteDimensional K V] :
    FiniteDimensional K (normalLineOrbitSpan representation v) :=
  normalLineOrbitSpan_finiteDimensional representation v

end SymPlGH
