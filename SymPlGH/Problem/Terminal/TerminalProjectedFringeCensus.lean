module

public import SymPlGH.Problem.Projected.ProjectedHostRootSubstitution
public import SymPlGH.Problem.ArchivedHostLeafPaths

/-!
# Count the old decoder names after installing the terminal roots

Each original decoder in the resolved host is kept once at its
old occurrence. The two COPY substitutions add exactly the
decoder names of their own placed roots. Outer strip addresses
change the path readings, while the names remain attached to
their old decoder words.
-/

@[expose] public section

namespace SymPlGH.Record

/-- The original fringes of a projected host tree, in postorder. -/
def ProjectedHostTree.originalFringes (tree : ProjectedHostTree) : List ArchivedHostFringe :=
  tree.postorder.filterMap fun token => match token with
    | .inl (some (.inl fringe),_) => some fringe
    | _ => none

/-- The fringe names after binding the roots come from the old
host and its actual original projected marks. The permutation is
only about the decoder census. The postorder fixes the paid order. -/
theorem ProjectedHostTree.substituteRoots_fringes (tree : ProjectedHostTree)
    (root : LiveHostProjectorMark → SavedHostTree) :
    let read (mark : LiveHostProjectorMark) := (root mark).fringePaths.map Prod.fst
    ((tree.substituteRoots root).fringePaths.map Prod.fst).Perm
      (tree.originalFringes ++ ((projectedHostCornerOccurrences tree).map Prod.fst).flatMap read) := by
  intro read
  induction tree with
  | leaf tag choices =>
    cases tag with
    | none => exact .refl _
    | some label =>
      cases label with
      | inl fringe => exact .refl _
      | inr mark => simpa only [ProjectedHostTree.substituteRoots,ProjectedHostTree.originalFringes,
          FixedRecordTree.postorder,List.filterMap_cons,List.filterMap_nil,projectedHostCornerOccurrences,List.map_cons,
          List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,read] using
          List.Perm.refl ((root mark).fringePaths.map Prod.fst)
  | unary address choices child ih =>
    simpa only [ProjectedHostTree.substituteRoots,SavedHostTree.fringePaths,List.map_map,
      ProjectedHostTree.originalFringes, FixedRecordTree.postorder, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil,
      List.append_nil,projectedHostCornerOccurrences,ProjectedHostCornerOccurrence.below,Function.comp_def] using ih
  | binary tag choices left right ihLeft ihRight =>
    let leftRoots := ((projectedHostCornerOccurrences left).map Prod.fst).flatMap read
    let rightRoots := ((projectedHostCornerOccurrences right).map Prod.fst).flatMap read
    change ((ProjectedHostTree.substituteRoots root left).fringePaths.map Prod.fst).Perm
      (ProjectedHostTree.originalFringes left ++ leftRoots) at ihLeft
    change ((ProjectedHostTree.substituteRoots root right).fringePaths.map Prod.fst).Perm
      (ProjectedHostTree.originalFringes right ++ rightRoots) at ihRight
    simp only [ProjectedHostTree.substituteRoots,SavedHostTree.fringePaths,List.map_append,
      ProjectedHostTree.originalFringes, FixedRecordTree.postorder, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil,
      List.append_nil,projectedHostCornerOccurrences,ProjectedHostCornerOccurrence.below,Function.comp_def,List.map_map,
      List.flatMap_append]
    change List.Perm _ ((ProjectedHostTree.originalFringes left ++ ProjectedHostTree.originalFringes right) ++
        (leftRoots ++ rightRoots))
    refine (ihLeft.append ihRight).trans ?_
    simpa only [List.append_assoc] using
      (((List.perm_append_comm : (leftRoots ++ ProjectedHostTree.originalFringes right).Perm
        (ProjectedHostTree.originalFringes right ++ leftRoots)).append_left
        (ProjectedHostTree.originalFringes left)).append_right rightRoots)

end SymPlGH.Record
