module

public import SymPlGH.Problem.Binary.BinaryFrameFieldMap

/-!
# The exact ordinary binary frame

The source consists of scaled literal planar graph tensors in the
fixed coefficient field. Parallel and series composition extend
to its polynomial closure. Membership for tensors over that
field is equivalent to membership after the complex embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial

variable {I K L : Type} [Field K] [Field L]

/-- Polynomial vanishing on the original points is tested by its
coefficient map on the extended points. -/
theorem mem_polynomialClosure_of_coefficientMap (f : K →+* L)
    {S : Set (I → K)} {x : I → K}
    (member : f ∘ x ∈ polynomialClosure ((fun z : I → K => f ∘ z) '' S)) :
    x ∈ polynomialClosure S := by
  intro p vanishes
  apply f.injective
  rw [map_zero, MvPolynomial.map_eval]
  apply member
  rintro _ ⟨z,hz,rfl⟩
  rw [← MvPolynomial.map_eval, vanishes z hz, map_zero]

end SymPlGH

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.TwoSorted PlanarHom.TwoTerminal
open scoped Classical Matrix

variable {q : ℕ} (P : Presentation q)

end SymPlGH.GHStatement
