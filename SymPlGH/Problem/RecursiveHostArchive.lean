module

public import SymPlGH.Problem.HostArchivePredecessors
public import SymPlGH.Problem.ArchivedHostProduct
public import SymPlGH.Problem.LayeredHostWordProgram

/-!
# Follow the literal ports of a saved host product

The live placement names its strips and the COPY ports of a removed
root. A forwarded C slot supplies the earlier owner and old input
from the recorded directory. Its product is opened at that owner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.BoundHostSlot

/-- A saved host tree: a layered host product over archived fringes. -/
abbrev SavedHostTree := LayeredHostProduct ArchivedHostFringe
/-- A token of an archived host tape, a record instruction. -/
abbrev ArchivedHostToken := FixedRecordInstruction Unit (Option ArchivedHostFringe) ℕ Unit
/-- A local instruction of an archived host: a token or a port number. -/
abbrev ArchivedHostLocalInstruction := ArchivedHostToken ⊕ ℕ

/-- The unary instructions on an ordered list of original strips. -/
def archivedHostStripTokens (strips : List ℕ) : List ArchivedHostToken :=
  strips.map (fun address => .inr (.inl (address,[])))

/-- The empty factor and the product instructions of a right-associated row. -/
def archivedHostProductTail (length : ℕ) : List ArchivedHostToken :=
  .inl (none,[]) :: List.replicate length (.inr (.inr ((),[])))

/-- A literal instruction prints itself, while a saved reference
reads the earlier owner's exact instruction tape. -/
def readArchivedHostInstruction (read : ℕ → List ArchivedHostToken) :
    ArchivedHostLocalInstruction → List ArchivedHostToken
  | .inl instruction => [instruction]
  | .inr owner => read owner

/-- A literal root fringe with the words on that physical leg,
in order from the decoder out toward the root. -/
structure SavedRootCopyPort (storage : HostOccurrenceStorage) where
  fringe : ArchivedHostFringe
  strips : List ℕ
  read : storage.1.read fringe.1 = some fringe.2

/-- The different live slots require different geometry.
The removed root reads its own COPY ports in order. A saved C
slot has only the strips between its earlier owner and this cut. -/
inductive SavedHostSlotPlacement (storage : HostOccurrenceStorage) (root : List DecoratedRootSlot) :
    SelectedHostSlotRead → Type where
  | copiedRoot (site : CheckerboardSocketPair) (shore : Bool)
      (ports : List (SavedRootCopyPort storage))
      (labels : ports.map (fun p => p.fringe.1) =
        (((degreeTwoPhysicalVisitsProgram physicalRootPortBits).run (root, (false, site.1))).filter Prod.fst).map
            Prod.snd)
      (common : ∀ port ∈ ports, port.fringe.2.1 = shore)
      (strips : List ℕ) : SavedHostSlotPlacement storage root (corner site,none)
  | decoder (id : ℕ) (value : Bool × ℕ)
      (read : storage.1.read id = some value) (strips : List ℕ) :
      SavedHostSlotPlacement storage root (fringe id,some (.inl value))
  | saved (id : ℕ) (binding : HostPassageBinding) (strips : List ℕ) :
      SavedHostSlotPlacement storage root (passage id,some (.inr binding))

/-- Charge only the nodes which the slot itself writes. A saved
child pays for its own subtree at its earlier owner. -/
def SavedHostSlotPlacement.localNodes {storage : HostOccurrenceStorage} {root : List DecoratedRootSlot}
    {slot : SelectedHostSlotRead} (placement : SavedHostSlotPlacement storage root slot) : ℕ :=
  match placement with
  | .copiedRoot _ _ ports _ _ strips => 1 + (ports.map (fun p => p.strips.length+2)).sum + strips.length
  | .decoder _ _ _ strips => 1 + strips.length
  | .saved _ _ strips => strips.length

/-- The physical slot's local tape keeps a whole saved child
as one archive reference in its original position. -/
def SavedHostSlotPlacement.localInstructions {storage : HostOccurrenceStorage} {root : List DecoratedRootSlot}
    {slot : SelectedHostSlotRead} (placement : SavedHostSlotPlacement storage root slot) :
    List ArchivedHostLocalInstruction :=
  match placement with
  | .copiedRoot _ _ ports _ _ strips =>
    ((ports.flatMap (fun p => .inl (some p.fringe,[]) :: archivedHostStripTokens p.strips)) ++
      archivedHostProductTail ports.length ++ archivedHostStripTokens strips).map Sum.inl
  | .decoder id value _ strips =>
    (.inl (some (id,value),[]) :: archivedHostStripTokens strips).map Sum.inl
  | .saved _ binding strips =>
    .inr binding.1.1 :: (archivedHostStripTokens strips).map Sum.inl

/-- A finite archived placement, at the selected original
owner and physical slot. -/
def SavedHostSlotPlacements (storage : HostOccurrenceStorage) (archive : SelectedHostArchive) : Type :=
  ∀ (i word : ℕ) (recipe : SelectedHostRecipe), archive[i]? = some (word,recipe) →
    ∀ slot ∈ recipe.2, SavedHostSlotPlacement storage recipe.1 slot

namespace SavedHostTree

/-- Multiply the displayed factors in order. -/
def orderedProduct (trees : List SavedHostTree) : SavedHostTree :=
  trees.foldr (.binary () []) (.leaf none [])

/-- Fold the named strips outward from the subtree they enclose. -/
def throughStrips (tree : SavedHostTree) (strips : List ℕ) : SavedHostTree :=
  strips.foldl (fun inner address => .unary address [] inner) tree

/-- A root leg has the original pure decoder, followed by its
own placed strips on that same leg. -/
def rootLeg {storage : HostOccurrenceStorage} (port : SavedRootCopyPort storage) : SavedHostTree :=
  throughStrips (.leaf (some port.fringe) []) port.strips

/-- Serialize the original selected slot order before reading
any child. The product constructors appear in their postorder. -/
def localOwnerInstructions {storage : HostOccurrenceStorage} {archive : SelectedHostArchive}
    (placed : SavedHostSlotPlacements storage archive)
    (i word : ℕ) (recipe : SelectedHostRecipe) (found : archive[i]? = some (word,recipe)) :
    List ArchivedHostLocalInstruction :=
  (recipe.2.attach.flatMap (fun p => (placed i word recipe found p.val p.property).localInstructions)) ++
    (archivedHostProductTail recipe.2.length).map Sum.inl

end SavedHostTree

end SymPlGH.Record
