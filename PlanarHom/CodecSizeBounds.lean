/-
Copied from `planar-homomorphisms-lean`, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
The import points to the extracted local mixed-code module.
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.MixedCode

/-! Explicit occurrence-count size bounds for the existing binary codecs. -/

@[expose] public section

namespace PlanarHom.Complexity
namespace MixedCode

/-- Every vertex, binary occurrence, and unary occurrence is charged by the
actual mixed input encoding. Labels and endpoint values do not hide multiplicity. -/
theorem size_le_length (g : MixedCode) :
    g.vertices+g.edges.length+g.unaries.length ≤ (encoding.encode g).length := by
  have he := (BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)).list_length_le g.edges
  have hu := (BitEncoding.nat.prod BitEncoding.nat).list_length_le g.unaries
  simp only [encoding,BitEncoding.retract,BitEncoding.prod_length,BitEncoding.unaryNat_length]
  omega

theorem vertices_le_length (g : MixedCode) : g.vertices≤(encoding.encode g).length := by
  have h:=size_le_length g; omega

theorem edges_le_length (g : MixedCode) : g.edges.length≤(encoding.encode g).length := by
  have h:=size_le_length g; omega

theorem unaries_le_length (g : MixedCode) : g.unaries.length≤(encoding.encode g).length := by
  have h:=size_le_length g; omega

end MixedCode
end PlanarHom.Complexity
