/-
Extracted from `planar-homomorphisms-lean`, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.GraphCode

@[expose] public section

namespace PlanarHom.Complexity

/-- Raw finite-language input. Each edge has two endpoint indices and one binary
label index; each unary occurrence has one vertex index and one unary label index.
The two numbers of label types are fixed parameters of `Valid`, not variable weights. -/
structure MixedCode where
  vertices : ℕ
  edges : List (ℕ × (ℕ × ℕ))
  unaries : List (ℕ × ℕ)
  deriving DecidableEq

namespace MixedCode

def Valid (binaryTypes unaryTypes : ℕ) (g : MixedCode) : Prop :=
  (∀ e ∈ g.edges, e.1 < g.vertices ∧ e.2.1 < g.vertices ∧ e.2.2 < binaryTypes) ∧
  (∀ u ∈ g.unaries, u.1 < g.vertices ∧ u.2 < unaryTypes)

def encoding : BitEncoding MixedCode :=
  (BitEncoding.unaryNat.prod
    (((BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)).list).prod
      (BitEncoding.nat.prod BitEncoding.nat).list)).retract
    (fun g => (g.vertices, (g.edges, g.unaries)))
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (by intro g; cases g; rfl)

end MixedCode

end PlanarHom.Complexity
