module

public import SymPlGH.Bridge.Map.MapPrimalResidualFrontWord

/-!
# The packet of physical local charge-prefix words

For each physical vertex, one local prefix is retained at each slot
before its final slot. The front rows of distinct vertices are
disjoint, so there are at most as many local prefixes as public darts.
Each prefix word has at most one letter per physical vertex. The whole
packet therefore has quadratic total word length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core.RankedRootedTree
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The physical slots for local prefix variables. The last slot of
each cyclic row is handled by the vertex charge condition. -/
noncomputable def MapTreeCotreeCertificate.primalLocalFrontRow
    (vertex : NumericMapVertex code) : List (Fin code.dartCount) :=
  if vertex = certificate.primal.root then
    certificate.primalRootRow.dropLast
  else (certificate.primalVertexRow vertex).dropLast

/-- The physical vertex and positive prefix count at every local
face-gauge chain site. -/
noncomputable def MapTreeCotreeCertificate.primalLocalPrefixSites :
    List (NumericMapVertex code × ℕ) :=
  (Finset.univ.toList : List (NumericMapVertex code)).flatMap
    fun vertex => List.ofFn
      (fun slot : Fin (certificate.primalLocalFrontRow vertex).length =>
        (vertex, slot.val + 1))

/-- The count of each local prefix site is at least one and at most the length of the local front
    row of its vertex. -/
theorem MapTreeCotreeCertificate.primalLocalPrefixSites_count_bounds
    (site : NumericMapVertex code × ℕ)
    (hsite : site ∈ certificate.primalLocalPrefixSites) :
    1 ≤ site.2 ∧
      site.2 ≤ (certificate.primalLocalFrontRow site.1).length := by
  unfold MapTreeCotreeCertificate.primalLocalPrefixSites at hsite
  obtain ⟨vertex, _, hentry⟩ := List.mem_flatMap.mp hsite
  obtain ⟨slot, hslot⟩ := List.mem_ofFn.mp hentry
  cases hslot
  dsimp only
  constructor <;> omega

end SymPlGH.Bridge
