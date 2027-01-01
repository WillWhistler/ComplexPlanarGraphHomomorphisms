/-
Adapted from `undec-formal/Undec/Core/Holant/Source/PermutationIndexedContractionProtectedRotation.lean`,
commit `360b06e0919b7e9a910fdee5caebb34b2a02ad22`.
Changes: namespaces `Undec.Core.Holant.Source` to `SymPlGH.Source`; module-system wrappers removed; imports resolved to SymPlGH modules; `letI` replaced by `let` for the bindings of `stage.state.finite` and `stage.state.decEq`.
Use in the proof of record: Lemma 17.26:
contraction of a spanning tree per component and the noncrossing cap order.
-/

module

public import SymPlGH.Source.Permutation.PermutationIndexedContractionTrace
public import SymPlGH.Source.Permutation.PermutationNonloopEdgeSurvivorSuccessor

/-!
# Rotation preserved on a protected original vertex sector

An indexed edge-contraction trace never changes the pointwise rotation
on an original subset closed under the old rotation and disjoint from
every contracted edge end. This keeps actual original dart names,
rather than only rotation classes, through the finite ranked schedule.
-/

@[expose] public section

namespace SymPlGH.Source

open Permutation
open scoped Classical

universe u v w

variable {edge : Type v} {vertex : Type w}
variable [Fintype edge] [DecidableEq edge]
variable {before : FiniteContractionState.{u}}
variable {data : IndexedContractionData before edge vertex}

/-- An untouched original sector is a union of old rotation cycles and
contains no chosen contraction dart. -/
structure IndexedContractionProtectedSector
    (before : FiniteContractionState.{u})
    (data : IndexedContractionData before edge vertex) where
  contains : before.carrier → Prop
  closed : ∀ point, contains point → contains (before.system.left point)
  start_disjoint : ∀ chosen, ¬ contains (data.start chosen)
  finish_disjoint : ∀ chosen, ¬ contains (data.finish chosen)

namespace IndexedContractionPrefix

end IndexedContractionPrefix

end SymPlGH.Source
