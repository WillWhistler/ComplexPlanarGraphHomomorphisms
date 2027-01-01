module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroRimRows
public import SymPlGH.Problem.Folded.FoldedRegionComponentRoots
public import SymPlGH.Problem.Numbered.NumberedRimSiteAddresses
public import SymPlGH.Bridge.Numeric.NumericMapRimAttachmentSides
public import SymPlGH.Complexity.Structured.BooleanNumericRows

/-!
# Read the selected rim in the original body numbering

The body keeps each live owner in the entering coefficient index.
Auxiliary sites follow in the order of the issued subdivision cups.
The ambient map retains the added rim arcs for the side search.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_checkerboardMacroRegionRim := natBitEncoding
abbrev B_checkerboardMacroRegionRim := boolBitEncoding
abbrev CheckerboardMacroRegionRim.Names := listBitEncoding N_checkerboardMacroRegionRim
open CheckerboardMacroRegionRim
abbrev Flags_checkerboardMacroRegionRim := listBitEncoding B_checkerboardMacroRegionRim
abbrev CheckerboardMacroRegionRim.Key := optionBitEncoding N_checkerboardMacroRegionRim
abbrev CheckerboardMacroRegionRim.Keys := listBitEncoding Key
abbrev CheckerboardMacroRegionRim.Placement := checkerboardMacroPlacementBits

/-- Resolve the original owner prefix against the role-backed macro
site names, before appending the cut and midpoint sites. -/
def checkerboardMacroBodySiteNamesProgram :
    Program (CheckerboardMacroPlacement × (List ℕ × List ℕ)) (List ℕ)
      (prodBitEncoding Placement (prodBitEncoding Names Names)) Names := by
  let old := projectFirst Placement (prodBitEncoding Names Names)
  let data := projectSecond Placement (prodBitEncoding Names Names)
  let owner := (projectFirst Names Names).comp data
  let auxiliary := (projectSecond Names Names).comp data
  let keys := checkerboardMacroRimOwnerKeysProgram.comp old
  let resolve := (firstIndexFramedList Key).comp
    (((optionSome N_checkerboardMacroRegionRim).comp (projectSecond Keys N_checkerboardMacroRegionRim)).fanout (projectFirst Keys N_checkerboardMacroRegionRim))
  let originalSites := (retainedWordRow resolve).comp (keys.fanout owner)
  exact (appendFramedList N_checkerboardMacroRegionRim).comp (originalSites.fanout auxiliary)

abbrev EndSites := prodBitEncoding N_checkerboardMacroRegionRim N_checkerboardMacroRegionRim
abbrev NamedEdge := prodBitEncoding N_checkerboardMacroRegionRim EndSites
abbrev DenseEdge := prodBitEncoding N_checkerboardMacroRegionRim NamedEdge
abbrev NamedEdges := listBitEncoding NamedEdge
abbrev DenseEdges := listBitEncoding DenseEdge
abbrev Cut_checkerboardMacroRegionRim := prodBitEncoding Placement Flags_checkerboardMacroRegionRim

def keepMacroBodyEdgeProgram :
    Program (List Bool × (ℕ × (ℕ × (ℕ × ℕ)))) (Option (ℕ × (ℕ × (ℕ × ℕ))))
      (prodBitEncoding Flags_checkerboardMacroRegionRim DenseEdge) (optionBitEncoding DenseEdge) := by
  let input := prodBitEncoding Flags_checkerboardMacroRegionRim DenseEdge
  let out := optionBitEncoding DenseEdge
  let rim := projectFirst Flags_checkerboardMacroRegionRim DenseEdge
  let row := projectSecond Flags_checkerboardMacroRegionRim DenseEdge
  let i := (projectFirst N_checkerboardMacroRegionRim NamedEdge).comp row
  let first := add.comp (i.fanout i)
  let mate := successor.comp first
  let bit := selectFramedListGetD B_checkerboardMacroRegionRim false
  let rimEdge := orBoolProgram.comp ((bit.comp (first.fanout rim)).fanout (bit.comp (mate.fanout rim)))
  exact (selectByBool out).comp (rimEdge.fanout
    ((constant input out none).fanout ((optionSome DenseEdge).comp row)))

/-- Keep the old edge rows in ambient order, omitting only the added
rim arcs. Each surviving row retains its dense position and stable ID. -/
def checkerboardMacroBodyEdgesProgram :
    Program (CheckerboardMacroPlacement × List Bool) (List (ℕ × (ℕ × (ℕ × ℕ)))) Cut_checkerboardMacroRegionRim DenseEdges := by
  let rows := (projectSecond numericCheckerboardMapBits NamedEdges).comp
    (checkerboardMacroRimRowsProgram.comp (projectFirst Placement Flags_checkerboardMacroRegionRim))
  let candidates := (indexedRetainedWordRow keepMacroBodyEdgeProgram).comp
    ((projectSecond Placement Flags_checkerboardMacroRegionRim).fanout rows)
  exact (compactOptionFramedList DenseEdge (0,0,0,0)).comp candidates

def ambientFlagsOfBodyEdge :
    Program (ℕ × (ℕ × (ℕ × ℕ))) (List ℕ) DenseEdge Names := by
  let i := projectFirst N_checkerboardMacroRegionRim NamedEdge
  let first := add.comp (i.fanout i)
  exact listFixedPrograms DenseEdge N_checkerboardMacroRegionRim [successor.comp first,first]

/-- Index ambient flags by the graft compiler's named directed ports.
The original forward flag has odd body rank in each retained edge. -/
def checkerboardMacroBodyDartsProgram :
    Program (List (ℕ × (ℕ × (ℕ × ℕ)))) (List ℕ) DenseEdges Names :=
  (flattenFramedList N_checkerboardMacroRegionRim).comp (mapFramedList ambientFlagsOfBodyEdge)

/-- The selected augmented rim supplies the auxiliary cup sites and
boundary sites, its dense rim-dart mask and face-side seeds, and the
isolated interior sites and ordered original interior-to-rim flags. -/
abbrev CheckerboardMacroRimSelection :=
  (List ℕ × List ℕ) × ((List Bool × List (ℕ × Bool)) × (List ℕ × List ℕ))

abbrev Seeds_checkerboardMacroRegionRim := listBitEncoding (prodBitEncoding N_checkerboardMacroRegionRim B_checkerboardMacroRegionRim)
abbrev Sites_checkerboardMacroRegionRim := prodBitEncoding Names Names
abbrev Rim_checkerboardMacroRegionRim := prodBitEncoding Flags_checkerboardMacroRegionRim Seeds_checkerboardMacroRegionRim

/-- The bit encoding of `CheckerboardMacroRimSelection`. -/
abbrev checkerboardMacroRimSelectionBits : BitEncoding CheckerboardMacroRimSelection :=
  prodBitEncoding Sites_checkerboardMacroRegionRim (prodBitEncoding Rim_checkerboardMacroRegionRim Sites_checkerboardMacroRegionRim)

abbrev CheckerboardMacroRegionRim.Selection := checkerboardMacroRimSelectionBits
abbrev CheckerboardMacroRegionRim.Entered := prodBitEncoding Placement Names
/-- The bit encoding of `(CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection`, as
    pairs of `Entered` and `Selection`. -/
abbrev checkerboardMacroRimRequestBits : BitEncoding ((CheckerboardMacroPlacement × List ℕ) ×
    CheckerboardMacroRimSelection) :=
  prodBitEncoding Entered Selection

abbrev Request_checkerboardMacroRegionRim := checkerboardMacroRimRequestBits
private abbrev Ends := listBitEncoding EndSites
abbrev CheckerboardMacroRegionRim.Source := PlanarHom.Complexity.BitEncoding.nat
abbrev CheckerboardMacroRegionRim.SourcePair := Source.prod Source
abbrev Tails_checkerboardMacroRegionRim := SourcePair.list.toFinEncoding

def reindexMacroSites : Program (List ℕ × List ℕ) (List ℕ)
    (prodBitEncoding Names Names) Names :=
  retainedWordRow ((firstIndexFramedList N_checkerboardMacroRegionRim).comp (swapProduct Names N_checkerboardMacroRegionRim))

def reindexMacroEdge : Program (List ℕ × (ℕ × ℕ)) (ℕ × ℕ) (prodBitEncoding Names EndSites) EndSites := by
  let names := projectFirst Names EndSites
  let both := projectSecond Names EndSites
  let first := (projectFirst N_checkerboardMacroRegionRim N_checkerboardMacroRegionRim).comp both
  let second := (projectSecond N_checkerboardMacroRegionRim N_checkerboardMacroRegionRim).comp both
  exact ((firstIndexFramedList N_checkerboardMacroRegionRim).comp (first.fanout names)).fanout
    ((firstIndexFramedList N_checkerboardMacroRegionRim).comp (second.fanout names))

def macroAmbientTailsProgram : Program (List (ℕ × (ℕ × ℕ))) (List ℕ) NamedEdges Names :=
  (flattenFramedList N_checkerboardMacroRegionRim).comp
    (mapFramedList (listFixedPrograms EndSites N_checkerboardMacroRegionRim [projectFirst N_checkerboardMacroRegionRim N_checkerboardMacroRegionRim, projectSecond N_checkerboardMacroRegionRim N_checkerboardMacroRegionRim] |>.comp
        (projectSecond N_checkerboardMacroRegionRim EndSites)))

def macroAmbientTailSitesProgram : Program (List ℕ × List (ℕ × (ℕ × ℕ))) (List ℕ)
    (prodBitEncoding Names NamedEdges) Names :=
  reindexMacroSites.comp ((projectFirst Names NamedEdges).fanout
    (macroAmbientTailsProgram.comp (projectSecond Names NamedEdges)))

def selectorNames :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection) (List ℕ) Request_checkerboardMacroRegionRim Names :=
  let entered := projectFirst Entered Selection
  let aux := (projectFirst Names Names).comp ((projectFirst Sites_checkerboardMacroRegionRim (prodBitEncoding Rim_checkerboardMacroRegionRim Sites_checkerboardMacroRegionRim)).comp
    (projectSecond Entered Selection))
  checkerboardMacroBodySiteNamesProgram.comp (((projectFirst Placement Names).comp entered).fanout
    (((projectSecond Placement Names).comp entered).fanout aux))

def selectorMask :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection) (List Bool) Request_checkerboardMacroRegionRim Flags_checkerboardMacroRegionRim :=
  (projectFirst Flags_checkerboardMacroRegionRim Seeds_checkerboardMacroRegionRim).comp ((projectFirst Rim_checkerboardMacroRegionRim Sites_checkerboardMacroRegionRim).comp
    ((projectSecond Sites_checkerboardMacroRegionRim (prodBitEncoding Rim_checkerboardMacroRegionRim Sites_checkerboardMacroRegionRim)).comp (projectSecond Entered Selection)))

def selectorPlacement :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection) CheckerboardMacroPlacement
      Request_checkerboardMacroRegionRim Placement :=
  (projectFirst Placement Names).comp (projectFirst Entered Selection)

def selectorEdges :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection)
      (List (ℕ × (ℕ × (ℕ × ℕ)))) Request_checkerboardMacroRegionRim DenseEdges :=
  checkerboardMacroBodyEdgesProgram.comp (selectorPlacement.fanout selectorMask)

def selectorTails :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection) (List ℕ) Request_checkerboardMacroRegionRim Names :=
  let ambient := (projectSecond numericCheckerboardMapBits NamedEdges).comp
    (checkerboardMacroRimRowsProgram.comp selectorPlacement)
  macroAmbientTailSitesProgram.comp (selectorNames.fanout ambient)

/-- Form the rim-site input from the emitted ambient rotation,
mate and endpoint rows, keeping only old edges for the body. -/
def checkerboardMacroRimBodyInputProgram :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection)
      RimBodyInput Request_checkerboardMacroRegionRim rimBodyInputEncoding := by
  let selection := projectSecond Entered Selection
  let bounds := (projectFirst Sites_checkerboardMacroRegionRim (prodBitEncoding Rim_checkerboardMacroRegionRim Sites_checkerboardMacroRegionRim)).comp selection
  let topology := (projectSecond Sites_checkerboardMacroRegionRim (prodBitEncoding Rim_checkerboardMacroRegionRim Sites_checkerboardMacroRegionRim)).comp selection
  let seeds := (projectFirst Rim_checkerboardMacroRegionRim Sites_checkerboardMacroRegionRim).comp topology
  let ambientMap := (projectFirst numericCheckerboardMapBits NamedEdges).comp
    (checkerboardMacroRimRowsProgram.comp selectorPlacement)
  let faceMap := (ambientMap.fanout selectorMask).fanout ((projectSecond Flags_checkerboardMacroRegionRim Seeds_checkerboardMacroRegionRim).comp seeds)
  let boundary := reindexMacroSites.comp (selectorNames.fanout ((projectSecond Names Names).comp bounds))
  let isolated := reindexMacroSites.comp
    (selectorNames.fanout ((projectFirst Names Names).comp ((projectSecond Rim_checkerboardMacroRegionRim Sites_checkerboardMacroRegionRim).comp topology)))
  let count := (framedListLengthUnary N_checkerboardMacroRegionRim).comp selectorNames
  let siteRows := boundary.fanout (selectorTails.fanout isolated)
  let addresses := numberedRimSiteAddressesProgram.comp (count.fanout siteRows)
  let endpoints := (mapFramedList ((projectSecond N_checkerboardMacroRegionRim EndSites).comp (projectSecond N_checkerboardMacroRegionRim NamedEdge))).comp selectorEdges
  let body := (retainedWordRow reindexMacroEdge).comp (selectorNames.fanout endpoints)
  exact faceMap.fanout (addresses.fanout body)

def macroRimAnchorProgram :
    Program ((List ℕ × List ℕ) × ℕ) (ℕ × ℕ) (prodBitEncoding Sites_checkerboardMacroRegionRim N_checkerboardMacroRegionRim) SourcePair.toFinEncoding := by
  let data := projectFirst Sites_checkerboardMacroRegionRim N_checkerboardMacroRegionRim
  let i := projectSecond Sites_checkerboardMacroRegionRim N_checkerboardMacroRegionRim
  let ports := (projectFirst Names Names).comp data
  let tails := (projectSecond Names Names).comp data
  let body := (firstIndexFramedList N_checkerboardMacroRegionRim).comp (i.fanout ports)
  let tail := (selectFramedListGetD N_checkerboardMacroRegionRim 0).comp (i.fanout tails)
  let bodyFP := PlanarHom.Complexity.FP.ofLocalProgram body
  let tailFP := PlanarHom.Complexity.FP.ofLocalProgram tail
  exact (bodyFP.pair tailFP).toLocalProgram SourcePair.toFinEncoding (fun _ => rfl)

/-- The oriented contact order is unchanged. Each dense ambient flag
is replaced by its body port and retains the original interior tail. -/
def checkerboardMacroRimAnchorsProgram :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection)
      (List (ℕ × ℕ)) Request_checkerboardMacroRegionRim Tails_checkerboardMacroRegionRim := by
  let selection := projectSecond Entered Selection
  let rest := (projectSecond Sites_checkerboardMacroRegionRim (prodBitEncoding Rim_checkerboardMacroRegionRim Sites_checkerboardMacroRegionRim)).comp selection
  let contacts := (projectSecond Names Names).comp ((projectSecond Rim_checkerboardMacroRegionRim Sites_checkerboardMacroRegionRim).comp rest)
  let ports := checkerboardMacroBodyDartsProgram.comp selectorEdges
  let rows := (retainedWordRow macroRimAnchorProgram).comp ((ports.fanout selectorTails).fanout contacts)
  exact (PlanarHom.SourceListRecode.program SourcePair).comp rows

abbrev AmbientEnd := prodBitEncoding N_checkerboardMacroRegionRim B_checkerboardMacroRegionRim
abbrev FaceName := optionBitEncoding (sumBitEncoding N_checkerboardMacroRegionRim AmbientEnd)
abbrev CheckerboardMacroRegionRim.Attachment := prodBitEncoding N_checkerboardMacroRegionRim N_checkerboardMacroRegionRim
abbrev Attachments := listBitEncoding Attachment
abbrev CheckerboardMacroRegionRim.Anchor := checkerboardMacroAnchorBits
abbrev AnchorRows := listBitEncoding Anchor
abbrev CheckerboardMacroRegionRim.AttachmentContext := prodBitEncoding Names Names

def macroAttachmentEndProgram : Program CheckerboardMacroAmbientFace (Option (ℕ × Bool))
    FaceName (optionBitEncoding AmbientEnd) :=
  let name := optionGetD (sumBitEncoding N_checkerboardMacroRegionRim AmbientEnd) (.inl 0)
  (twoWaySumProgram (constant N_checkerboardMacroRegionRim (optionBitEncoding AmbientEnd) none) (optionSome AmbientEnd)).comp name

def macroAttachmentLinkProgram : Program ((List ℕ × List ℕ) × CheckerboardMacroAnchor)
    (Option (ℕ × ℕ)) (prodBitEncoding AttachmentContext Anchor) (optionBitEncoding Attachment) := by
  let input := prodBitEncoding AttachmentContext Anchor
  let context := projectFirst AttachmentContext Anchor
  let row := projectSecond AttachmentContext Anchor
  let sites := (projectFirst Names Names).comp context
  let arcs := (projectSecond Names Names).comp context
  let site := (projectFirst N_checkerboardMacroRegionRim (prodBitEncoding FaceName N_checkerboardMacroRegionRim)).comp row
  let name := (projectFirst FaceName N_checkerboardMacroRegionRim).comp ((projectSecond N_checkerboardMacroRegionRim (prodBitEncoding FaceName N_checkerboardMacroRegionRim)).comp row)
  let possible := macroAttachmentEndProgram.comp name
  let address := (optionGetD AmbientEnd (0,false)).comp possible
  let parent := (projectFirst N_checkerboardMacroRegionRim B_checkerboardMacroRegionRim).comp address
  let first := (firstIndexFramedList N_checkerboardMacroRegionRim).comp (site.fanout sites)
  let rank := (firstIndexFramedList N_checkerboardMacroRegionRim).comp (parent.fanout arcs)
  let endBit := boolToNatProgram.comp ((projectSecond N_checkerboardMacroRegionRim B_checkerboardMacroRegionRim).comp address)
  let second := add.comp ((add.comp (rank.fanout rank)).fanout endBit)
  let hasSource := lessThan.comp (first.fanout ((lengthFramedList N_checkerboardMacroRegionRim).comp sites))
  let hasParent := lessThan.comp (rank.fanout ((lengthFramedList N_checkerboardMacroRegionRim).comp arcs))
  let present := andBoolProgram.comp
    (((optionIsSome AmbientEnd).comp possible).fanout (andBoolProgram.comp (hasSource.fanout hasParent)))
  exact (selectByBool (optionBitEncoding Attachment)).comp
    (present.fanout (((optionSome Attachment).comp (first.fanout second)).fanout
      (constant input (optionBitEncoding Attachment) none)))

/-- Read each recorded attachment at a live named macro dart.
An isolated component uses the separately measured site bit. -/
def checkerboardMacroRimAttachmentLinksProgram :
    Program CheckerboardMacroPlacement (List (ℕ × ℕ)) Placement Attachments := by
  let layout := Program.identity Placement
  let ambient := (projectSecond numericCheckerboardMapBits NamedEdges).comp (checkerboardMacroRimRowsProgram.comp
      layout)
  let sites := macroAmbientTailsProgram.comp ambient
  let arcs := (mapFramedList (projectFirst N_checkerboardMacroRegionRim EndSites)).comp ambient
  let rows := (projectSecond (listBitEncoding (optionBitEncoding checkerboardMacroArcBits)) AnchorRows).comp
    (projectSecond (listBitEncoding (optionBitEncoding checkerboardMacroSiteBits))
      (prodBitEncoding (listBitEncoding (optionBitEncoding checkerboardMacroArcBits)) AnchorRows))
  exact (compactOptionFramedList Attachment (0,0)).comp
    ((retainedWordRow macroAttachmentLinkProgram).comp ((sites.fanout arcs).fanout rows))

abbrev BodyRefs := prodBitEncoding
  (listBitEncoding (prodBitEncoding B_checkerboardMacroRegionRim (prodBitEncoding N_checkerboardMacroRegionRim B_checkerboardMacroRegionRim))) (listBitEncoding EndSites)
abbrev RimInput := prodBitEncoding
  (prodBitEncoding numericCheckerboardMapBits Flags_checkerboardMacroRegionRim) Seeds_checkerboardMacroRegionRim

/-- Feed the same dart-side column to both the site census and the
incidence writer. Detached components use their measured attachments. -/
def checkerboardMacroBodySiteSidesProgram :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection) (List Bool)
      Request_checkerboardMacroRegionRim Flags_checkerboardMacroRegionRim := by
  let data := checkerboardMacroRimBodyInputProgram
  let map := (projectFirst RimInput BodyRefs).comp data
  let links := checkerboardMacroRimAttachmentLinksProgram.comp selectorPlacement
  let darts := numericRimSidesWithAttachmentsProgram.comp (map.fanout links)
  let sites := (projectFirst (listBitEncoding (prodBitEncoding B_checkerboardMacroRegionRim (prodBitEncoding N_checkerboardMacroRegionRim B_checkerboardMacroRegionRim)))
    (listBitEncoding EndSites)).comp ((projectSecond RimInput BodyRefs).comp data)
  exact rimSitesFromDartBitsProgram.comp (darts.fanout sites)

/-- Compute the region compiler's complete finite incidence, site
marks and based inward contact row on the selected macro map. -/
def checkerboardMacroFoldedRegionRimRowsProgram :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection)
      FoldedRegionRimRows Request_checkerboardMacroRegionRim foldedRegionRimRowsBits := by
  let ends := (projectSecond (listBitEncoding (prodBitEncoding B_checkerboardMacroRegionRim (prodBitEncoding N_checkerboardMacroRegionRim B_checkerboardMacroRegionRim)))
    (listBitEncoding EndSites)).comp ((projectSecond RimInput BodyRefs).comp checkerboardMacroRimBodyInputProgram)
  let rest := prodBitEncoding (listBitEncoding EndSites) Tails_checkerboardMacroRegionRim
  let sides := projectFirst Flags_checkerboardMacroRegionRim rest
  let marks := (projectFirst (listBitEncoding EndSites) Tails_checkerboardMacroRegionRim).comp (projectSecond Flags_checkerboardMacroRegionRim rest)
  let incidence := markedBodyIncidenceFromSiteBitsProgram.comp (sides.fanout marks)
  let contacts := (projectSecond (listBitEncoding EndSites) Tails_checkerboardMacroRegionRim).comp (projectSecond Flags_checkerboardMacroRegionRim rest)
  exact (incidence.fanout (sides.fanout contacts)).comp
    (checkerboardMacroBodySiteSidesProgram.fanout (ends.fanout checkerboardMacroRimAnchorsProgram))

abbrev Port_checkerboardMacroRegionRim := checkerboardMacroPortBits
abbrev CheckerboardMacroRegionRim.Socket := checkerboardMacroSocketBits
abbrev CheckerboardMacroRegionRim.Sockets := listBitEncoding Socket
abbrev CheckerboardMacroRegionRim.Arc := checkerboardMacroArcBits
abbrev MacroSites := listBitEncoding (optionBitEncoding checkerboardMacroSiteBits)
abbrev CheckerboardMacroRegionRim.Rotations := Source.list.list.toFinEncoding

def macroArcSockets : Program (ℕ × CheckerboardMacroArc) (List CheckerboardMacroSocket)
    (prodBitEncoding N_checkerboardMacroRegionRim Arc) Sockets :=
  let ends := (projectFirst (prodBitEncoding Socket Socket) checkerboardMacroOperandBits).comp (projectSecond N_checkerboardMacroRegionRim Arc)
  (listFixedPrograms (prodBitEncoding Socket Socket) Socket
      [projectFirst Socket Socket, projectSecond Socket Socket]).comp ends

def bodyDartSockets :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection)
      (List CheckerboardMacroSocket) Request_checkerboardMacroRegionRim Sockets := by
  let arcs := checkerboardMacroLiveArcsProgram.comp selectorPlacement
  let ambient := (flattenFramedList Socket).comp ((mapFramedList macroArcSockets).comp arcs)
  let picked := checkerboardMacroBodyDartsProgram.comp selectorEdges
  let read := (selectFramedListGetD Socket (0,.inl 0)).comp (swapProduct Sockets N_checkerboardMacroRegionRim)
  exact (retainedWordRow read).comp (ambient.fanout picked)

def macroBodyRotationPort :
    Program ((List CheckerboardMacroSocket × ℕ) × CheckerboardMacroPort) (Option ℕ)
      (prodBitEncoding (prodBitEncoding Sockets N_checkerboardMacroRegionRim) Port_checkerboardMacroRegionRim) Key := by
  let data := prodBitEncoding Sockets N_checkerboardMacroRegionRim
  let before := projectFirst data Port_checkerboardMacroRegionRim
  let sockets := (projectFirst Sockets N_checkerboardMacroRegionRim).comp before
  let socket := ((projectSecond Sockets N_checkerboardMacroRegionRim).comp before).fanout (projectSecond data Port_checkerboardMacroRegionRim)
  let name := (firstIndexFramedList Socket).comp (socket.fanout sockets)
  let fits := lessThan.comp (name.fanout ((lengthFramedList Socket).comp sockets))
  exact (selectByBool Key).comp (fits.fanout
    (((optionSome N_checkerboardMacroRegionRim).comp name).fanout (constant (prodBitEncoding data Port_checkerboardMacroRegionRim) Key none)))

abbrev RotationContext := prodBitEncoding MacroSites Sockets
abbrev LocalRotation := Source.list.toFinEncoding

def macroBodyRotation :
    Program ((List (Option CheckerboardMacroSite) × List CheckerboardMacroSocket) × ℕ) (List ℕ)
      (prodBitEncoding RotationContext N_checkerboardMacroRegionRim) LocalRotation := by
  let context := projectFirst RotationContext N_checkerboardMacroRegionRim
  let sites := (projectFirst MacroSites Sockets).comp context
  let sockets := (projectSecond MacroSites Sockets).comp context
  let index := projectSecond RotationContext N_checkerboardMacroRegionRim
  let read := (selectFramedListGetD (optionBitEncoding checkerboardMacroSiteBits) none).comp (index.fanout sites)
  let data := optionBitEncoding checkerboardMacroSiteRoleBits
  let ports := (projectSecond data (listBitEncoding Port_checkerboardMacroRegionRim)).comp
    ((optionGetD checkerboardMacroSiteBits (none,[])).comp read)
  let values := (retainedWordRow macroBodyRotationPort).comp ((sockets.fanout index).fanout ports)
  exact (PlanarHom.SourceListRecode.program Source).comp ((compactOptionFramedList N_checkerboardMacroRegionRim 0).comp values)

/-- Read the original body rotation at every site from the stored
macro socket order, omitting only rim sockets. -/
def checkerboardMacroBodyRotationsProgram :
    Program ((CheckerboardMacroPlacement × List ℕ) × CheckerboardMacroRimSelection)
      (List (List ℕ)) Request_checkerboardMacroRegionRim Rotations := by
  let sites := (projectFirst MacroSites
    (prodBitEncoding (listBitEncoding (optionBitEncoding Arc)) (listBitEncoding checkerboardMacroAnchorBits))).comp
        selectorPlacement
  let rows := (retainedWordRow macroBodyRotation).comp ((sites.fanout bodyDartSockets).fanout selectorNames)
  exact (PlanarHom.SourceListRecode.program Source.list).comp rows

end SymPlGH.Record
