/-
Extracted from `planar-homomorphisms-lean`, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.MixedCode

@[expose] public section

namespace PlanarHom.Complexity.MixedCode

open scoped BigOperators
noncomputable section

/-- The exact contribution of one ordered binary occurrence. All coordinates
are checked; a valid code always takes the non-default branch. -/
def binaryValue {C R : Type} [One R] (vertices binaryTypes : ℕ)
    (M : Fin binaryTypes→Matrix C C R) (σ : Fin vertices→C) (e : ℕ × (ℕ × ℕ)) : R :=
  if h : e.1<vertices ∧ e.2.1<vertices ∧ e.2.2<binaryTypes then
    M ⟨e.2.2,h.2.2⟩ (σ ⟨e.1,h.1⟩) (σ ⟨e.2.1,h.2.1⟩) else 1

/-- Every unary occurrence contributes its own fixed-language unary factor. -/
def unaryValue {C R : Type} [One R] (vertices unaryTypes : ℕ)
    (U : Fin unaryTypes→C→R) (σ : Fin vertices→C) (e : ℕ × ℕ) : R :=
  if h : e.1<vertices ∧ e.2<unaryTypes then U ⟨e.2,h.2⟩ (σ ⟨e.1,h.1⟩) else 1

/-- Exact finite assignment sum for a valid mixed instance. Binary and unary
occurrences retain order and multiplicity, and the vertex background occurs
once at every vertex, including isolated vertices. -/
def evaluate {C R : Type} [Fintype C] [CommSemiring R] {binaryTypes unaryTypes : ℕ}
    (g : MixedCode) (_valid : g.Valid binaryTypes unaryTypes)
    (M : Fin binaryTypes→Matrix C C R) (U : Fin unaryTypes→C→R) (w : C→R) : R :=
  ∑ σ : Fin g.vertices→C, (∏ v,w (σ v)) *
    (g.edges.map (binaryValue g.vertices binaryTypes M σ)).prod *
    (g.unaries.map (unaryValue g.vertices unaryTypes U σ)).prod


end
end PlanarHom.Complexity.MixedCode
