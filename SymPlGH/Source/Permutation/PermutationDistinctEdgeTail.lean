/-
Adapted from `undec-formal/Undec/Core/Holant/Source/PermutationDistinctEdgeTail.lean`,
commit `360b06e0919b7e9a910fdee5caebb34b2a02ad22`.
Changes: namespaces `Undec.Core.Holant.Source` to `SymPlGH.Source`; module-system wrappers removed; imports resolved to SymPlGH modules.
Use in the proof of record: Lemma 17.26:
contraction of a spanning tree per component and the noncrossing cap order.
-/

module

public import SymPlGH.Source.Permutation.PermutationNonloopEdgeContractionCycle

/-!
# Surviving signed darts of a finite injective edge family

One non-loop contraction deletes exactly the two signed darts of its
chosen edge. If a displayed edge family has injective signed darts,
every other edge and both of its darts survive with injectivity and
their old pairing unchanged. This is the carrier half of a later
branched-forest contraction trace; rotation classes remain separate.
-/

@[expose] public section

namespace SymPlGH.Source

open Permutation

variable {edge carrier : Type*}

/-- The original signed dart of a displayed edge. -/
def signedEdgeDart
    (start finish : edge → carrier)
    (label : edge × Bool) : carrier :=
  if label.2 then finish label.1 else start label.1

end SymPlGH.Source
