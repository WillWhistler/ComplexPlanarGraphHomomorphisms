module

public import SymPlGH.Problem.RecursiveHostArchive
public import SymPlGH.Problem.Record.RecordCappedPostorder
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Read the ordered pure leaves and their saved strip addresses

The postorder scan copies a strip address onto each leaf below
it. Product nodes preserve left-to-right order, and every strip
path runs from the original decoder towards the outside cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- A leaf path: a fringe and its strip addresses. -/
abbrev ArchivedHostLeafPath := ArchivedHostFringe × List ℕ

namespace SavedHostTree

/-- The path records literal saved addresses, with no carrier
coordinates or expanded word table in the numerical input. -/
def fringePaths : SavedHostTree → List ArchivedHostLeafPath
  | .leaf leaf _ => leaf.toList.map (fun f => (f,[]))
  | .unary address _ child => (fringePaths child).map (fun p => (p.1,p.2 ++ [address]))
  | .binary _ _ left right => fringePaths left ++ fringePaths right

/-- A real fringe appears at exactly its original product
position. Identity factors require no fringe entry. -/
theorem fringePaths_count (tree : SavedHostTree) : tree.fringePaths.length ≤ tree.nodeCount := by
  induction tree with
  | leaf f hint => cases f <;> simp [fringePaths,FixedRecordTree.nodeCount]
  | unary address hint child ih => simp only [fringePaths,List.length_map,FixedRecordTree.nodeCount]; omega
  | binary tag hint left right before after =>
    simp only [fringePaths,List.length_append,FixedRecordTree.nodeCount]
    omega

/-- Both the decoder and every address on its path occur in
the original framed tree. The path contains at most one strip
for each visited unary node. -/
theorem fringePaths_origin (tree : SavedHostTree) (row : ArchivedHostLeafPath) (listed : row ∈ tree.fringePaths) :
    (∃ hint, Sum.inl (some row.1,hint) ∈ tree.postorder) ∧
    (∀ address ∈ row.2, ∃ hint, Sum.inr (Sum.inl (address,hint)) ∈ tree.postorder) ∧
    row.2.length ≤ tree.nodeCount := by
  induction tree generalizing row with
  | leaf tag hint =>
    cases tag with
    | none => simp [fringePaths] at listed
    | some f =>
      have same : row = (f,[]) := List.mem_singleton.mp listed
      subst row
      simp [FixedRecordTree.postorder,FixedRecordTree.nodeCount]
  | unary address hint child ih =>
    obtain ⟨old,inside,rfl⟩ := List.mem_map.mp listed
    obtain ⟨⟨h,leaf⟩,sources,short⟩ := ih old inside
    refine ⟨⟨h,List.mem_append_left _ leaf⟩,?_,?_⟩
    · intro a seen
      rcases List.mem_append.mp seen with origin | last
      · obtain ⟨prior,here⟩ := sources a origin
        exact ⟨prior,List.mem_append_left _ here⟩
      · have same := List.mem_singleton.mp last
        subst a
        exact ⟨hint,List.mem_append_right _ (List.mem_singleton_self _)⟩
    · simp only [List.length_append,List.length_singleton,FixedRecordTree.nodeCount]
      omega
  | binary tag hint left right prior later =>
    rcases List.mem_append.mp listed with seen | seen
    · obtain ⟨⟨h,leaf⟩,sources,short⟩ := prior row seen
      refine ⟨⟨h,List.mem_append_left _ (List.mem_append_left _ leaf)⟩,?_,?_⟩
      · intro a onPath
        obtain ⟨k,here⟩ := sources a onPath
        exact ⟨k,List.mem_append_left _ (List.mem_append_left _ here)⟩
      · simp only [FixedRecordTree.nodeCount]
        omega
    · obtain ⟨⟨h,leaf⟩,sources,short⟩ := later row seen
      refine ⟨⟨h,List.mem_append_left _ (List.mem_append_right _ leaf)⟩,?_,?_⟩
      · intro a onPath
        obtain ⟨k,here⟩ := sources a onPath
        exact ⟨k,List.mem_append_left _ (List.mem_append_right _ here)⟩
      · simp only [FixedRecordTree.nodeCount]
        omega

end SavedHostTree

abbrev N_archivedHostLeafPaths := natBitEncoding
abbrev U_archivedHostLeafPaths := unitBitEncoding
abbrev ArchivedHostLeafPaths.C := listBitEncoding U_archivedHostLeafPaths
open ArchivedHostLeafPaths
/-- The bit encoding of `ArchivedHostFringe`. -/
abbrev archivedHostFringeBits : BitEncoding ArchivedHostFringe := prodBitEncoding N_archivedHostLeafPaths (prodBitEncoding boolBitEncoding N_archivedHostLeafPaths)
/-- The bit encoding of `ArchivedHostLeafPath`. -/
abbrev archivedHostLeafPathBits : BitEncoding ArchivedHostLeafPath :=
    prodBitEncoding archivedHostFringeBits (listBitEncoding N_archivedHostLeafPaths)
abbrev F_archivedHostLeafPaths := archivedHostFringeBits
abbrev ArchivedHostLeafPaths.Paths := listBitEncoding archivedHostLeafPathBits
abbrev ArchivedHostLeafPaths.Stack := listBitEncoding Paths
abbrev ArchivedHostLeafPaths.Maybe := optionBitEncoding F_archivedHostLeafPaths
abbrev ArchivedHostLeafPaths.LeafPayload := prodBitEncoding Maybe C
abbrev ArchivedHostLeafPaths.UnaryPayload := prodBitEncoding N_archivedHostLeafPaths C
abbrev ArchivedHostLeafPaths.BinaryPayload := prodBitEncoding U_archivedHostLeafPaths C
abbrev ArchivedHostLeafPaths.Token := FixedRecordInstruction Unit (Option ArchivedHostFringe) ℕ Unit
abbrev TokenBits := layeredHostInstructionBits F_archivedHostLeafPaths
abbrev ArchivedHostLeafPaths.Source := listBitEncoding TokenBits
abbrev ArchivedHostLeafPaths.Step := prodBitEncoding Stack TokenBits

private def pathActions : PostorderActions Unit (Option ArchivedHostFringe) ℕ Unit (List ArchivedHostLeafPath) where
  leaf tag _ := tag.toList.map (fun f => (f,[]))
  unary address _ rows := rows.map (fun p => (p.1,p.2 ++ [address]))
  binary _ _ left right := left ++ right

private theorem pathActions_evaluate (tree : SavedHostTree) : pathActions.evaluate tree = tree.fringePaths := by
  induction tree <;> simp_all [PostorderActions.evaluate,pathActions,SavedHostTree.fringePaths]

def leafPathsProgram : Program (Option ArchivedHostFringe) (List ArchivedHostLeafPath) Maybe Paths := by
  let someLeaf := singletonFramedList archivedHostLeafPathBits
  let actual := (optionGetD F_archivedHostLeafPaths (0,false,0)).fanout (constant Maybe (listBitEncoding N_archivedHostLeafPaths) [])
  exact (selectByBool Paths).comp ((optionIsSome F_archivedHostLeafPaths).fanout
    ((someLeaf.comp actual).fanout (constant Maybe Paths [])))

def appendStripProgram : Program (ℕ × ArchivedHostLeafPath) ArchivedHostLeafPath
    (prodBitEncoding N_archivedHostLeafPaths archivedHostLeafPathBits) archivedHostLeafPathBits := by
  let row := projectSecond N_archivedHostLeafPaths archivedHostLeafPathBits
  let f := (projectFirst F_archivedHostLeafPaths (listBitEncoding N_archivedHostLeafPaths)).comp row
  let path := (projectSecond F_archivedHostLeafPaths (listBitEncoding N_archivedHostLeafPaths)).comp row
  let address := (singletonFramedList N_archivedHostLeafPaths).comp (projectFirst N_archivedHostLeafPaths archivedHostLeafPathBits)
  exact f.fanout ((appendFramedList N_archivedHostLeafPaths).comp (path.fanout address))

def ArchivedHostLeafPaths.readLeaf :=
  twoWaySumProgram (projectFirst Maybe C) (constant (sumBitEncoding UnaryPayload BinaryPayload) Maybe none)

def ArchivedHostLeafPaths.readStrip :=
  twoWaySumProgram (constant LeafPayload N_archivedHostLeafPaths 0) (twoWaySumProgram
    (projectFirst N_archivedHostLeafPaths C) (constant BinaryPayload N_archivedHostLeafPaths 0))

def ArchivedHostLeafPaths.isLeaf := twoWaySumProgram (constant LeafPayload boolBitEncoding true)
  (constant (sumBitEncoding UnaryPayload BinaryPayload) boolBitEncoding false)

def ArchivedHostLeafPaths.isStrip := twoWaySumProgram (constant LeafPayload boolBitEncoding false)
  (twoWaySumProgram (constant UnaryPayload boolBitEncoding true) (constant BinaryPayload boolBitEncoding false))

def pathStackStep : Program (List (List ArchivedHostLeafPath) × Token)
    (List (List ArchivedHostLeafPath)) Step Stack := by
  let stack := projectFirst Stack TokenBits
  let token := projectSecond Stack TokenBits
  let child (i : ℕ) := (selectFramedListGetD Paths []).comp ((constant Step N_archivedHostLeafPaths i).fanout stack)
  let leaf := leafPathsProgram.comp (readLeaf.comp token)
  let strip := (retainedWordRow appendStripProgram).comp ((readStrip.comp token).fanout (child 0))
  let product := (appendFramedList archivedHostLeafPathBits).comp ((child 1).fanout (child 0))
  let push (row : Program (List (List ArchivedHostLeafPath) × Token) (List ArchivedHostLeafPath) Step Paths)
      (drop : ℕ) := (consFramedList Paths).comp (row.fanout ((dropPrefixFramedList Paths drop).comp stack))
  let length := (lengthFramedList Paths).comp stack
  let replace (row : Program (List (List ArchivedHostLeafPath) × Token) (List ArchivedHostLeafPath) Step Paths)
      (i : ℕ) := (selectByBool Stack).comp
    ((lessThan.comp ((constant Step N_archivedHostLeafPaths i).fanout length)).fanout ((push row (i+1)).fanout stack))
  let update := (selectByBool Stack).comp ((isStrip.comp token).fanout ((replace strip 0).fanout (replace product 1)))
  exact (selectByBool Stack).comp ((isLeaf.comp token).fanout ((push leaf 0).fanout update))

private theorem pathStackStep_run (stack : List (List ArchivedHostLeafPath)) (token : Token) :
    pathStackStep.run (stack,token) = pathActions.step stack token := by
  rcases token with ⟨tag,hints⟩ | (⟨address,hints⟩ | ⟨tag,hints⟩)
  · cases tag <;> rfl
  · cases stack <;> rfl
  · cases stack with
    | nil => rfl
    | cons head tail => cases tail <;> rfl

private theorem pathActions_size (tree : SavedHostTree) :
    Paths.size (pathActions.evaluate tree) ≤ 24 * (Source.size tree.postorder + 1)^3 := by
  rw [pathActions_evaluate]
  let room := Source.size tree.postorder + 1
  have positive : 1 ≤ room := by omega
  have square : room ≤ room^2 := by nlinarith
  have cube : room^2 ≤ room^3 := by nlinarith
  have sqPositive := positive.trans square
  have count : tree.nodeCount ≤ room := by
    have h := length_le_listBitEncodingSize TokenBits tree.postorder
    rw [FixedRecordTree.postorder_length] at h
    exact h.trans (Nat.le_succ _)
  have rowBound (row : ArchivedHostLeafPath) (listed : row ∈ tree.fringePaths) :
      archivedHostLeafPathBits.size row ≤ 10*room^2 := by
    obtain ⟨⟨leafHint,leaf⟩,sources,pathLength⟩ := tree.fringePaths_origin row listed
    have original := bitEncoding_size_le_listBitEncoding_size_of_mem TokenBits tree.postorder _ leaf
    have nameBits : F_archivedHostLeafPaths.size row.1 ≤ room := by
      have localSize : F_archivedHostLeafPaths.size row.1 ≤ TokenBits.size (.inl (some row.1,leafHint)) := by
        simp only [TokenBits,layeredHostInstructionBits,fixedRecordInstructionBits,sumBitEncoding_size_inl,
          prodBitEncoding_size,optionBitEncoding_size_some]
        omega
      exact localSize.trans (original.trans (Nat.le_succ _))
    have stripBits (address : ℕ) (seen : address ∈ row.2) : N_archivedHostLeafPaths.size address ≤ room := by
      obtain ⟨hint,atNode⟩ := sources address seen
      have paid := bitEncoding_size_le_listBitEncoding_size_of_mem TokenBits tree.postorder _ atNode
      have localSize : N_archivedHostLeafPaths.size address ≤ TokenBits.size (.inr (.inl (address,hint))) := by
        simp only [TokenBits,layeredHostInstructionBits,fixedRecordInstructionBits,sumBitEncoding_size_inr,
          sumBitEncoding_size_inl,prodBitEncoding_size]
        change N_archivedHostLeafPaths.size address ≤ 2*N_archivedHostLeafPaths.size address+1+C.size hint+1+1
        omega
      exact localSize.trans (paid.trans (Nat.le_succ _))
    have allStrips := listBitEncoding_size_le N_archivedHostLeafPaths row.2 room stripBits
    have product := Nat.mul_le_mul (pathLength.trans count) (show room+1 ≤ 2*room by omega)
    have pathBits : (listBitEncoding N_archivedHostLeafPaths).size row.2 ≤ 4*room^2+2 := by
      nlinarith only [allStrips,product]
    change (prodBitEncoding F_archivedHostLeafPaths (listBitEncoding N_archivedHostLeafPaths)).size row ≤ _
    rw [prodBitEncoding_size]
    nlinarith only [nameBits,pathBits,square,sqPositive]
  have allPaths := listBitEncoding_size_le archivedHostLeafPathBits tree.fringePaths (10*room^2) rowBound
  have product := Nat.mul_le_mul (tree.fringePaths_count.trans count)
    (show 10*room^2+1 ≤ 11*room^2 by omega)
  change Paths.size tree.fringePaths ≤ 24 * room^3
  nlinarith only [allPaths,product,cube,sqPositive]

/-- The framed postorder scan emits exactly one row per pure
leaf and keeps each enclosing strip as a word handle. -/
def archivedHostFringePathsProgram : Program (List Token) (List ArchivedHostLeafPath) Source Paths :=
  (selectFramedListGetD Paths []).comp ((constant Source N_archivedHostLeafPaths 0).fanout
    (cappedRecordStackProgram TokenBits Paths pathStackStep (2*(24+2)) (3+1)))

/-- The fringe paths program reads the fringe paths of a saved host tree from its postorder. -/
theorem archivedHostFringePathsProgram_exact (tree : SavedHostTree) :
    archivedHostFringePathsProgram.run tree.postorder = tree.fringePaths := by
  rw [archivedHostFringePathsProgram,Program.comp_run,Program.fanout_run,constant_run,
    cappedRecordStackProgram_run_postorder Paths U_archivedHostLeafPaths Maybe N_archivedHostLeafPaths U_archivedHostLeafPaths pathActions pathStackStep pathStackStep_run tree 24 3
      (fun t _ => pathActions_size t),pathActions_evaluate]
  rfl

end SymPlGH.Record
