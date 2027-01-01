module

public import SymPlGH.Problem.White.WhiteBigonProjectedInstructions
public import SymPlGH.Problem.Projected.ProjectedHostCornerContext

/-!
# Install original COPY contours at the projected host leaves

Replacing a named projector with its placed root tree keeps every
original strip and sibling. The postorder compiler consumes the
stored root tapes at the matching original labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- Plug a placed COPY contour into each retained original
projector leaf. The literal old host operations are unchanged. -/
def ProjectedHostTree.substituteRoots (root : LiveHostProjectorMark → SavedHostTree) : ProjectedHostTree → SavedHostTree
  | .leaf none choices => .leaf none choices
  | .leaf (some (.inl fringe)) choices => .leaf (some fringe) choices
  | .leaf (some (.inr mark)) _ => root mark
  | .unary address choices child => .unary address choices (substituteRoots root child)
  | .binary tag choices left right => .binary tag choices (substituteRoots root left) (substituteRoots root right)

private def substituteRootToken (root : LiveHostProjectorMark → List ArchivedHostToken) :
    ProjectedHostToken → List ArchivedHostToken
  | .inl (none,choices) => [.inl (none,choices)]
  | .inl (some (.inl fringe),choices) => [.inl (some fringe,choices)]
  | .inl (some (.inr mark),_) => root mark
  | .inr op => [.inr op]

private theorem substituteRootToken_postorder (root : LiveHostProjectorMark → SavedHostTree)
    (tree : ProjectedHostTree) :
    tree.postorder.flatMap (substituteRootToken (fun mark => (root mark).postorder)) =
        (tree.substituteRoots root).postorder := by
  induction tree with
  | leaf tag choices =>
    cases tag with
    | none => rfl
    | some label => cases label <;> simp [substituteRootToken,ProjectedHostTree.substituteRoots,FixedRecordTree.postorder]
  | unary address choices child ih =>
    simp only [FixedRecordTree.postorder,List.flatMap_append,List.flatMap_singleton,substituteRootToken,
      ProjectedHostTree.substituteRoots,ih]
  | binary tag choices left right ihLeft ihRight =>
    simp only [FixedRecordTree.postorder,List.flatMap_append,List.flatMap_singleton,substituteRootToken,
      ProjectedHostTree.substituteRoots,ihLeft,ihRight]

abbrev N_projectedHostRootSubstitution := natBitEncoding
abbrev ProjectedHostRootSubstitution.Mark := liveHostProjectorMarkBits
open ProjectedHostRootSubstitution
abbrev F_projectedHostRootSubstitution := archivedHostFringeBits
abbrev ProjectedHostRootSubstitution.Leaf := projectedHostLeafBits
abbrev ProjectedHostRootSubstitution.Choices := listBitEncoding unitBitEncoding
abbrev ProjectedHostRootSubstitution.OldLeaf := optionBitEncoding F_projectedHostRootSubstitution
abbrev Projector := optionBitEncoding Mark
abbrev ProjectedHostRootSubstitution.Tag := optionBitEncoding Leaf
private abbrev LeafToken := prodBitEncoding Tag Choices
abbrev OldLeafToken := prodBitEncoding OldLeaf Choices
abbrev ProjectedHostRootSubstitution.Op := sumBitEncoding (prodBitEncoding N_projectedHostRootSubstitution Choices) (prodBitEncoding unitBitEncoding Choices)
abbrev InputToken := projectedHostTokenBits
abbrev OutputToken := archivedHostTokenBits
abbrev Input_projectedHostRootSubstitution := listBitEncoding InputToken
abbrev Output_projectedHostRootSubstitution := listBitEncoding OutputToken

def originalProjectorProgram : Program ProjectedHostToken (Option LiveHostProjectorMark) InputToken Projector :=
  let mark := (twoWaySumProgram (constant F_projectedHostRootSubstitution Projector none) (optionSome Mark)).comp
    (optionGetD Leaf (.inl (0,false,0)))
  twoWaySumProgram (mark.comp (projectFirst Tag Choices)) (constant Op Projector none)

def originalFringeTokenProgram : Program ProjectedHostToken ArchivedHostToken InputToken OutputToken :=
  let fringe := (twoWaySumProgram (optionSome F_projectedHostRootSubstitution) (constant Mark OldLeaf none)).comp
    (optionGetD Leaf (.inr (false,0)))
  let leaf := (sumInl OldLeafToken Op).comp ((fringe.comp (projectFirst Tag Choices)).fanout
      (projectSecond Tag Choices))
  twoWaySumProgram leaf (sumInr OldLeafToken Op)

variable {Context : Type} (ctx : BitEncoding Context)
  (root : Program (Context × LiveHostProjectorMark) (List ArchivedHostToken) (prodBitEncoding ctx Mark) Output_projectedHostRootSubstitution)

def substituteRootTokenProgram : Program (Context × ProjectedHostToken) (List ArchivedHostToken)
    (prodBitEncoding ctx InputToken) Output_projectedHostRootSubstitution := by
  let oldContext := projectFirst ctx InputToken
  let token := projectSecond ctx InputToken
  let mark := originalProjectorProgram.comp token
  let present := (optionIsSome Mark).comp mark
  let label := (optionGetD Mark (false,0)).comp mark
  let selected := root.comp (oldContext.fanout label)
  let literal := (singletonFramedList OutputToken).comp (originalFringeTokenProgram.comp token)
  exact (selectByBool Output_projectedHostRootSubstitution).comp (present.fanout (selected.fanout literal))

private theorem substituteRootTokenProgram_run (context : Context) (token : ProjectedHostToken) :
    (substituteRootTokenProgram ctx root).run (context, token) =
        substituteRootToken (fun mark => root.run (context, mark)) token := by
  rcases token with ⟨leaf,choices⟩ | op
  · cases leaf with
    | none => rfl
    | some label => cases label <;> rfl
  · rfl

/-- Expand the chosen roots into the original resolved projected
tape. The old fringes and operation addresses pass through. -/
def projectedHostSubstituteRootsProgram : Program (Context × List ProjectedHostToken) (List ArchivedHostToken)
    (prodBitEncoding ctx Input_projectedHostRootSubstitution) Output_projectedHostRootSubstitution :=
  (flattenFramedList OutputToken).comp (retainedWordRow (substituteRootTokenProgram ctx root))

/-- The costed substitution reads the same placed roots at
their original label occurrences. -/
theorem projectedHostSubstituteRootsProgram_postorder (context : Context) (tree : ProjectedHostTree)
    (placed : LiveHostProjectorMark → SavedHostTree)
    (reads : ∀ mark ∈ (projectedHostCornerOccurrences tree).map Prod.fst,
      root.run (context,mark) = (placed mark).postorder) :
    (projectedHostSubstituteRootsProgram ctx root).run (context, tree.postorder) =
        (tree.substituteRoots placed).postorder := by
  rw [← substituteRootToken_postorder placed tree]
  simp only [projectedHostSubstituteRootsProgram,Program.comp_run,retainedWordRow_run,flattenFramedList_run,
    substituteRootTokenProgram_run,List.flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro token present
  rcases token with ⟨tag,choices⟩ | op
  · rcases tag with _ | (fringe | mark)
    · rfl
    · rfl
    · apply reads
      clear reads
      induction tree with
      | leaf tag localChoices =>
        have same := List.mem_singleton.mp present
        change Sum.inl (some (Sum.inr mark),choices) = Sum.inl (tag,localChoices) at same
        rcases (Prod.mk.inj (Sum.inl.inj same)).1 with rfl
        exact List.mem_cons_self
      | unary address localChoices child ih =>
        change Sum.inl (some (Sum.inr mark), choices) ∈ child.postorder ++
            [.inr (.inl (address, localChoices))] at present
        rcases List.mem_append.mp present with earlier | impossible
        · simpa only [projectedHostCornerOccurrences, List.map_map, Function.comp_def,
            ProjectedHostCornerOccurrence.below] using ih earlier
        · cases List.mem_singleton.mp impossible
      | binary tag localChoices left right ihLeft ihRight =>
        change Sum.inl (some (Sum.inr mark),choices) ∈
          left.postorder ++ right.postorder ++ [.inr (.inr (tag,localChoices))] at present
        rcases List.mem_append.mp present with children | impossible
        · rcases List.mem_append.mp children with before | after
          · simp only [projectedHostCornerOccurrences, List.map_append, List.map_map, Function.comp_def,
              ProjectedHostCornerOccurrence.below]
            exact List.mem_append_left _ (ihLeft before)
          · simp only [projectedHostCornerOccurrences, List.map_append, List.map_map, Function.comp_def,
              ProjectedHostCornerOccurrence.below]
            exact List.mem_append_right _ (ihRight after)
        · cases List.mem_singleton.mp impossible
  · rfl

end SymPlGH.Record
