module

public import SymPlGH.Problem.White.WhiteBigonSelectedNativeCaps
public import SymPlGH.Problem.White.WhiteBigonNumberedRimBanks
public import SymPlGH.Problem.White.WhiteBigonSharedRegionTrace
public import SymPlGH.Problem.Numbered.NumberedComponentBlockSchedule

/-!
# Read the charged map assembled on a common original rim

Every active component retains its own numbered cap history,
including closed components. The two occupied bank words use
the split of the same measured original slot row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeOccupiedCut
open SymPlGH.PhysicalPassage CategoryTheory MonoidalCategory ExactPairing Set
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn BodyContour
open scoped Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {words : WordDag ℕ n} {letters : ℕ → NativeFringeEntry.PortRow R}

variable (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
  (incoming outgoing : NativeArchivedHostStrip words letters sources one)

local notation "C" => NativeOccupiedCut.Category R embed
local notation "In" => chartOf (OrderedWord.marks (NativeArchivedHostStrip.orderedBankWord incoming)) (NativeMarkedSourcePacket.cut (NativeArchivedHostStrip.orderedBankPacket incoming))
local notation "Out" => chartOf (OrderedWord.marks (NativeArchivedHostStrip.orderedBankWord outgoing)) (NativeMarkedSourcePacket.cut (NativeArchivedHostStrip.orderedBankPacket outgoing))
local notation "Host" => checkerboardHosts L Q
local notation "First" => bankPassages L Q (OrderedWord.marks (NativeArchivedHostStrip.orderedBankWord incoming)) (NativeArchivedHostStrip.orderedBankPacket incoming)
local notation "Last" => bankPassages L Q (OrderedWord.marks (NativeArchivedHostStrip.orderedBankWord outgoing)) (NativeArchivedHostStrip.orderedBankPacket outgoing)

variable {Vertex Edge : Type} {G : MultiGraph Vertex Edge} {D : PlaneDrawing G} {H : Plane ≃ₜ Plane}
  [Finite Vertex] [Finite Edge] [DecidableEq Edge] [DecidableEq (D.SweptCutPort H)]
  [DecidableEq (D.SweptRegionLabel H)]
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk H)}
  {row : D.SweptWindowRimRow H} {rim : D.SweptSharedComponentRim H clear row}

local notation "Lead" => PlaneDrawing.SweptCutPort D H
local notation "Port" => Dart (Edge × Bool) ⊕ Lead
local notation "component" => D.sweptCutComponent H
local notation "active" => D.sweptActiveComponents H

/-- A placed cap read retains the measured component insertions
and genuine current pairing on the two original numbered banks. -/
structure SelectedWhiteBigonNativeRim (banks : rim.NumberedBanks) where
  kind : Dart (Edge × Bool) → C
  passes : ∀ d, Passages Host (kind d)
  pairings : ∀ e : Edge × Bool, ∀ side : Bool, ExactPairing (kind (e,!side)) (kind (e,side))
  edits : List BodyEdit
  schedule : NumberedComponentBlockSchedule component rim.word edits
  edgeNumber : Edge × Bool ↪ ℕ
  portNumber : Port ↪ ℕ
  pieces : ∀ j ∈ active, Nonempty
    (SweptRimNumberedState (host := Host) (pass := passes) rim pairings edgeNumber portNumber j)
  inputPair : ExactPairing (In).1 (tensorWord (fun p : Lead => kind p.val) banks.incomingDual)
  inputNatural : letI := inputPair
    Natural (pair (wordPassages (fun p : Lead => kind p.val) (fun p : Lead => passes p.val) banks.incomingDual)
      First) (unit Host) (ε_ (In).1 (tensorWord (fun p : Lead => kind p.val) banks.incomingDual))
  rebracket : tensorWord (fun p : Lead => kind p.val) banks.outgoing ≅ (Out).1
  rightNatural : Natural (wordPassages (fun p : Lead => kind p.val) (fun p : Lead => passes p.val) banks.outgoing)
    Last rebracket.hom

variable {banks : rim.NumberedBanks} (geometry : SelectedWhiteBigonNativeRim L Q incoming outgoing banks)

local notation "kindOnRim" => fun p : Lead => SelectedWhiteBigonNativeRim.kind geometry (Subtype.val p)
local notation "passOnRim" => fun p : Lead => SelectedWhiteBigonNativeRim.passes geometry (Subtype.val p)
local notation "closed" => closedComponentLabels component (SweptSharedComponentRim.word rim) active

local notation
    "Piece" => fun j => SweptRimNumberedState (host := Host) (pass := SelectedWhiteBigonNativeRim.passes geometry)
  rim (SelectedWhiteBigonNativeRim.pairings geometry) (SelectedWhiteBigonNativeRim.edgeNumber geometry)
  (SelectedWhiteBigonNativeRim.portNumber geometry) j

/-- Read the old matrix on the actual two banks, retaining a
placement property for every original numbered component. -/
def SelectedWhiteBigonNativeRim.ReadsWith (placed : ∀ j, Piece j → Prop)
    (old : Matrix outgoing.Carrier incoming.Carrier ℂ) : Prop :=
  letI := geometry.inputPair
  ∃ (state : ∀ j, 𝟙_ C ⟶ tensorWord kindOnRim (componentWord component rim.word j))
    (inserted : 𝟙_ C ⟶ tensorWord kindOnRim rim.word),
    let total := scalarWord (componentScalar kindOnRim component rim.word state) closed ≫ inserted
    let openMap : (In).1 ⟶ tensorWord kindOnRim banks.outgoing := openClearedRim kindOnRim banks.sides total
    (∀ j ∈ active, ∃ piece : SweptRimNumberedState (host := Host) (pass := geometry.passes)
      rim geometry.pairings geometry.edgeNumber geometry.portNumber j, state j = piece.rimState ∧ placed j piece) ∧
    ComponentInsertion kindOnRim component rim.word state rim.word geometry.edits.length inserted ∧
    writeBodyRosterSequence (rim.word.map (fun p => geometry.portNumber (.inr p)),geometry.edits) = [] ∧
    (closed).length + geometry.edits.length = (active).card ∧
    old = (In).2.read (Out).2 (openMap ≫ geometry.rebracket.hom)

/-- The old matrix is the assembled cap with every original
component used once and the cut on the actual two bank words. -/
def SelectedWhiteBigonNativeRim.Reads (old : Matrix outgoing.Carrier incoming.Carrier ℂ) : Prop :=
  SelectedWhiteBigonNativeRim.ReadsWith L Q incoming outgoing geometry (fun _ _ => True) old

set_option maxRecDepth 2400 in
/-- Open the complete qualified old component family at the
genuine pairing. Both naturality squares use this same map. -/
theorem SelectedWhiteBigonNativeRim.exists_read_withComponents (placed : ∀ j, Piece j → Prop)
    (given : ∀ j ∈ active, ∃ piece : Piece j, placed j piece) :
    ∃ old : Matrix outgoing.Carrier incoming.Carrier ℂ,
      let Id := (1 : Matrix I I ℂ)
      SelectedWhiteBigonNativeRim.ReadsWith L Q incoming outgoing geometry placed old ∧
      outgoing.packet.left.operator * (Id ⊗ₖ old) = (old ⊗ₖ Id) * incoming.packet.left.operator ∧
      outgoing.packet.right.operator * (Id ⊗ₖ old) = (old ⊗ₖ Id) * incoming.packet.right.operator := by
  classical
  let _ := geometry.inputPair
  obtain ⟨state,inserted,pieces,assembly,count,natural⟩ := rim.exists_assembledNumberedStates_of_schedule_with
    geometry.pairings geometry.schedule.restore geometry.edgeNumber geometry.portNumber placed given
  let total := scalarWord (componentScalar kindOnRim component rim.word state) closed ≫ inserted
  let f : (In).1 ⟶ tensorWord kindOnRim banks.outgoing := openClearedRim kindOnRim banks.sides total
  have squares := natural_comp (openClearedRim_natural kindOnRim passOnRim First banks.sides total natural
    geometry.inputNatural) geometry.rightNatural
  let old := (In).2.read (Out).2 (f ≫ geometry.rebracket.hom)
  obtain ⟨left,right⟩ := forward_bank_equations L Q incoming.orderedBankWord.marks outgoing.orderedBankWord.marks
    incoming.orderedBankPacket outgoing.orderedBankPacket (f ≫ geometry.rebracket.hom) squares
  have inRead := incoming.orderedBankWord.packet_reads incoming.packet L Q
  have outRead := outgoing.orderedBankWord.packet_reads outgoing.packet L Q
  change incoming.orderedBankPacket.left.operator = _ ∧ incoming.orderedBankPacket.right.operator = _ ∧ _ at inRead
  change outgoing.orderedBankPacket.left.operator = _ ∧ outgoing.orderedBankPacket.right.operator = _ ∧ _ at outRead
  refine ⟨old, ⟨state, inserted, pieces, assembly, geometry.schedule.clears (fun p => geometry.portNumber (.inr p)),
      count, rfl⟩, ?_, ?_⟩
  · change outgoing.orderedBankPacket.left.operator * ((1 : Matrix I I ℂ) ⊗ₖ old) =
      (old ⊗ₖ (1 : Matrix I I ℂ)) * incoming.orderedBankPacket.left.operator at left
    rwa [inRead.1,outRead.1] at left
  · change outgoing.orderedBankPacket.right.operator * ((1 : Matrix I I ℂ) ⊗ₖ old) =
      (old ⊗ₖ (1 : Matrix I I ℂ)) * incoming.orderedBankPacket.right.operator at right
    rwa [inRead.2.1,outRead.2.1] at right

set_option maxRecDepth 2400 in
/-- Open the full measured old map at its genuine charge
pairing and read both squares on the same original packets. -/
theorem SelectedWhiteBigonNativeRim.exists_read :
    ∃ old : Matrix outgoing.Carrier incoming.Carrier ℂ,
      let Id := (1 : Matrix I I ℂ)
      SelectedWhiteBigonNativeRim.Reads L Q incoming outgoing geometry old ∧
      outgoing.packet.left.operator * (Id ⊗ₖ old) = (old ⊗ₖ Id) * incoming.packet.left.operator ∧
      outgoing.packet.right.operator * (Id ⊗ₖ old) = (old ⊗ₖ Id) * incoming.packet.right.operator := by
  refine SelectedWhiteBigonNativeRim.exists_read_withComponents L Q incoming outgoing geometry (fun _ _ => True) ?_
  intro j live
  obtain ⟨piece⟩ := geometry.pieces j live
  exact ⟨piece,trivial⟩

end SymPlGH.Record
