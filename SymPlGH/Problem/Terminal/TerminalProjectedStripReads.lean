module

public import SymPlGH.Problem.Terminal.TerminalProjectedLeafReads
public import SymPlGH.Problem.ArchivedHostStripAddresses

/-!
# Read terminal strip addresses from their original paid tapes

The terminal expansion uses the strips of the resolved host
and of the actual COPY contour printed at each marked leaf.
The computed decoder paths stay in the same strip registry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- All strips of the substituted tree come from an old host
operation or a placed COPY contour. -/
theorem ProjectedHostTree.substituteRoots_stripsBelow (tree : ProjectedHostTree)
    (root : LiveHostProjectorMark → SavedHostTree) (bound : ℕ)
    (host : ∀ i hints, (.inr (.inl (i,hints)) : ProjectedHostToken) ∈ tree.postorder → i < bound)
    (copied : ∀ mark ∈ (projectedHostCornerOccurrences tree).map Prod.fst,
      ArchivedHostLiteralStripsBelow bound ((root mark).postorder.map Sum.inl)) :
    ArchivedHostLiteralStripsBelow bound ((tree.substituteRoots root).postorder.map Sum.inl) := by
  induction tree with
  | leaf f hints =>
    rcases f with _ | (_ | mark)
    · intro i h hit
      cases List.mem_singleton.mp hit
    · intro i h hit
      cases List.mem_singleton.mp hit
    · exact copied mark List.mem_cons_self
  | unary address hints child ih =>
    have prior : ArchivedHostLiteralStripsBelow bound ((ProjectedHostTree.substituteRoots root child).postorder.map
        Sum.inl) :=
      ih (fun i h hit => host i h (List.mem_append_left _ hit)) (fun mark hit => copied mark (by
        simpa only [projectedHostCornerOccurrences,ProjectedHostCornerOccurrence.below,List.map_map,Function.comp_def]
          using hit))
    intro i h hit
    simp only [ProjectedHostTree.substituteRoots, FixedRecordTree.postorder, List.map_append, List.map_cons,
        List.map_nil] at hit
    rcases List.mem_append.mp hit with nested | new
    · exact prior i h nested
    · have same := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (List.mem_singleton.mp new)))
      cases same
      exact host address hints (List.mem_append_right _ (List.mem_singleton_self _))
  | binary tag hints left right ihLeft ihRight =>
    have onLeft : ArchivedHostLiteralStripsBelow bound ((ProjectedHostTree.substituteRoots root left).postorder.map
        Sum.inl) :=
      ihLeft (fun i h hit => host i h (List.mem_append_left _ (List.mem_append_left _ hit)))
        (fun mark hit => copied mark (by
          simp only [projectedHostCornerOccurrences, List.map_append, ProjectedHostCornerOccurrence.below, List.map_map,
              Function.comp_def]
          exact List.mem_append_left _ hit))
    have onRight : ArchivedHostLiteralStripsBelow bound ((ProjectedHostTree.substituteRoots root right).postorder.map
        Sum.inl) :=
      ihRight (fun i h hit => host i h (List.mem_append_left _ (List.mem_append_right _ hit)))
        (fun mark hit => copied mark (by
          simp only [projectedHostCornerOccurrences, List.map_append, ProjectedHostCornerOccurrence.below, List.map_map,
              Function.comp_def]
          exact List.mem_append_right _ hit))
    intro i h hit
    simp only [ProjectedHostTree.substituteRoots, FixedRecordTree.postorder, List.map_append, List.map_cons,
        List.map_nil] at hit
    rcases List.mem_append.mp hit with inside | bad
    · exact (onLeft.append onRight) i h inside
    · cases List.mem_singleton.mp bad

end SymPlGH.Record
