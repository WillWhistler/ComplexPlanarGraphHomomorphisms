module

public import SymPlGH.Problem.Live.LiveHostSlotDirectory
public import SymPlGH.Problem.Live.LiveHostReferenceCensus
/-!
# Open one measured host slot of a white-bigon layer

A bound leaf has its original decoder or copy legs. A bound
passage reads its owner and keeps exactly its physical outer
strips, in the order seen from the owner toward the host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Record.SavedHostTree

variable {storage : HostOccurrenceStorage} {root : List DecoratedRootSlot} {slot : SelectedHostSlotRead}

/-- A single measured factor, without the empty factor used in
the postorder for a product of factors. -/
def SavedHostSlotPlacement.openWithOwners (placement : SavedHostSlotPlacement storage root slot)
    (owner : ℕ → SavedHostTree) : SavedHostTree :=
  match placement with
  | .copiedRoot _ _ ports _ _ strips => throughStrips (orderedProduct (ports.map rootLeg)) strips
  | .decoder index value _ strips => throughStrips (.leaf (some (index,value)) []) strips
  | .saved _ binding strips => throughStrips (owner binding.1.1) strips

private theorem physicalStrips_postorder (initial : SavedHostTree) (strips : List ℕ) :
    (throughStrips initial strips).postorder = initial.postorder ++ archivedHostStripTokens strips := by
  induction strips generalizing initial with
  | nil => simp [throughStrips,archivedHostStripTokens]
  | cons address rest before =>
    change (throughStrips (.unary address [] initial) rest).postorder = _
    rw [before]
    simp [FixedRecordTree.postorder,archivedHostStripTokens,List.append_assoc]

private theorem physicalProduct_postorder (trees : List SavedHostTree) :
    (orderedProduct trees).postorder = trees.flatMap FixedRecordTree.postorder ++ archivedHostProductTail trees.length := by
  induction trees with
  | nil => rfl
  | cons tree rest before =>
    change tree.postorder ++ (orderedProduct rest).postorder ++ [.inr (.inr ((),[]))] = _
    rw [before]
    simp [List.flatMap_cons,archivedHostProductTail,List.replicate_succ',List.append_assoc]

private theorem read_literal_instructions (owner : ℕ → List ArchivedHostToken) (tokens : List ArchivedHostToken) :
    (tokens.map Sum.inl).flatMap (readArchivedHostInstruction owner) = tokens := by
  induction tokens with
  | nil => rfl
  | cons token rest before =>
    simp [List.flatMap_cons,readArchivedHostInstruction,before]

/-- Resolving an old measured slot gives its physical rooted
tree, retaining each original outer strip as a separate node. -/
theorem SavedHostSlotPlacement.openWithOwners_postorder
    (placed : SavedHostSlotPlacement storage root slot) (owner : ℕ → SavedHostTree) :
    placed.localInstructions.flatMap (readArchivedHostInstruction (fun i => (owner i).postorder)) =
      (placed.openWithOwners owner).postorder := by
  cases placed with
  | copiedRoot site shore ports names common strips =>
    rw [SavedHostSlotPlacement.localInstructions,read_literal_instructions,SavedHostSlotPlacement.openWithOwners,
      physicalStrips_postorder,physicalProduct_postorder]
    simp only [List.flatMap_map,List.length_map]
    congr 2
    apply congrArg List.flatten
    apply List.map_congr_left
    intro port _
    simp [rootLeg,physicalStrips_postorder,FixedRecordTree.postorder]
  | decoder index value read strips =>
    rw [SavedHostSlotPlacement.localInstructions,read_literal_instructions,SavedHostSlotPlacement.openWithOwners,
      physicalStrips_postorder,FixedRecordTree.postorder,List.singleton_append]
  | saved index binding strips =>
    rw [SavedHostSlotPlacement.localInstructions,SavedHostSlotPlacement.openWithOwners,physicalStrips_postorder]
    simp only [List.flatMap_cons,readArchivedHostInstruction,read_literal_instructions]

end SymPlGH.Record
