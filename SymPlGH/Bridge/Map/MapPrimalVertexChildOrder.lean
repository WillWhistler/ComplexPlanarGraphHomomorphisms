module

public import SymPlGH.Bridge.Map.MapPrimalVertexParentLastRow

/-!
# Ordered children in a physical vertex row

Each parent-last row is scanned in rotation order. A selected primal
edge contributes its child vertex; a dual edge contributes no child.
The resulting child list is ordered exactly as the physical slots.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The child of a vertex reached through a dart, if any. -/
noncomputable def MapTreeCotreeCertificate.primalChildAt
    (vertex : NumericMapVertex code)
    (dart : Fin code.dartCount) :
    Option (NumericMapVertex code) :=
  if h : ∃ child,
      child ≠ certificate.primal.root ∧
      certificate.primal.parent child = vertex ∧
      dart = certificate.primalDart child
  then some h.choose else none

/-- The children of a vertex along its row. -/
noncomputable def MapTreeCotreeCertificate.primalChildren
    (vertex : NumericMapVertex code) :
    List (NumericMapVertex code) :=
  (certificate.primalVertexRow vertex).dropLast.filterMap
    (certificate.primalChildAt vertex)

/-- A primal child found at a dart of a vertex is a nonroot vertex whose parent is that vertex, and
    the dart is the child's primal dart. -/
theorem MapTreeCotreeCertificate.primalChildAt_some
    (vertex child : NumericMapVertex code)
    (dart : Fin code.dartCount)
    (hsome : certificate.primalChildAt vertex dart =
      some child) :
    child ≠ certificate.primal.root ∧
      certificate.primal.parent child = vertex ∧
      dart = certificate.primalDart child := by
  unfold MapTreeCotreeCertificate.primalChildAt at hsome
  split at hsome
  · have hchosen := Classical.choose_spec ‹∃ child,
      child ≠ certificate.primal.root ∧
      certificate.primal.parent child = vertex ∧
      dart = certificate.primalDart child›
    have hchild : Classical.choose ‹∃ child,
      child ≠ certificate.primal.root ∧
      certificate.primal.parent child = vertex ∧
      dart = certificate.primalDart child› = child :=
      Option.some.inj hsome
    rw [hchild] at hchosen
    exact hchosen
  · cases hsome

/-- Every primal child has higher rank than its parent. -/
theorem MapTreeCotreeCertificate.primalChildren_higherRank
    (vertex child : NumericMapVertex code)
    (hchild : child ∈ certificate.primalChildren vertex) :
    certificate.primal.rank vertex <
      certificate.primal.rank child := by
  obtain ⟨dart, _, hsome⟩ :=
    List.mem_filterMap.mp hchild
  obtain ⟨hnotRoot, hparent, _⟩ :=
    certificate.primalChildAt_some vertex child dart hsome
  rw [← hparent]
  exact certificate.primal.decrease child hnotRoot

end SymPlGH.Bridge
