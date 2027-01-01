module

public import SymPlGH.Problem.Degree.DegreeTwoDecoderStripLayout
public import SymPlGH.Problem.Live.LiveHostLayoutFit
public import SymPlGH.Problem.PhysicalCopiedRootLayout
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Read live corner layouts after a root contour changes

The new COPY layout reads the current based root, its updated
decoder strips and the outer strips on the original corner. Saved
passage layouts and retired corner entries keep their old reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_liveCornerLayoutRefresh := natBitEncoding
abbrev B_liveCornerLayoutRefresh := boolBitEncoding
abbrev Socket_liveCornerLayoutRefresh := checkerboardSocketPairBits
abbrev LiveCornerLayoutRefresh.Slot := boundHostSlotBits
open LiveCornerLayoutRefresh
abbrev LiveCornerLayoutRefresh.Word := boundHostWordBits
abbrev LiveCornerLayoutRefresh.Layout := archivedHostLocalSlotBits
abbrev LiveCornerLayoutRefresh.Layouts := liveHostSlotDirectoryBits
private abbrev Root := listBitEncoding physicalRootPortBits
abbrev LiveCornerLayoutRefresh.Roots := rootRosterBits
abbrev LiveCornerLayoutRefresh.Bindings := rootFringeDirectoryBits
abbrev LiveCornerLayoutRefresh.Paths := decoderStripPathsBits
abbrev LiveCornerLayoutRefresh.Corners := prodBitEncoding Paths Paths
abbrev LiveCornerLayoutRefresh.Sites := prodBitEncoding Roots Bindings

/-- The input of the live corner layout reader. -/
abbrev LiveCornerLayoutInput := (RootRoster × RootFringeDirectory) × (DecoderStripPaths × DecoderStripPaths)
/-- The bit encoding of `LiveCornerLayoutInput`, as pairs of `Sites` and `Corners`. -/
abbrev liveCornerLayoutInputBits : BitEncoding LiveCornerLayoutInput := prodBitEncoding Sites Corners
abbrev Context_liveCornerLayoutRefresh := liveCornerLayoutInputBits

/-- The program reading the live corner layout at a socket pair. -/
def liveCornerLayoutAtProgram :
    Program (LiveCornerLayoutInput × CheckerboardSocketPair) ArchivedHostLocalSlot (prodBitEncoding Context_liveCornerLayoutRefresh Socket_liveCornerLayoutRefresh) Layout := by
  let x := projectFirst Context_liveCornerLayoutRefresh Socket_liveCornerLayoutRefresh
  let site := projectSecond Context_liveCornerLayoutRefresh Socket_liveCornerLayoutRefresh
  let loc := (projectFirst N_liveCornerLayoutRefresh (prodBitEncoding physicalRootPortBits physicalRootPortBits)).comp site
  let sites := (projectFirst Sites Corners).comp x
  let paths := (projectSecond Sites Corners).comp x
  let original := (projectFirst Roots Bindings).comp sites
  let binders := (projectSecond Roots Bindings).comp sites
  let stems := (projectFirst Paths Paths).comp paths
  let corners := (projectSecond Paths Paths).comp paths
  let anchor := (constant (prodBitEncoding Context_liveCornerLayoutRefresh Socket_liveCornerLayoutRefresh) B_liveCornerLayoutRefresh false).fanout loc
  let readRoot := (rootWordContainingPortProgram physicalRootPortBits).comp (anchor.fanout original)
  let outer := (firstValueForKey N_liveCornerLayoutRefresh (listBitEncoding N_liveCornerLayoutRefresh) []).comp (loc.fanout corners)
  exact copiedRootLayoutProgram.comp ((binders.fanout stems).fanout ((readRoot.fanout site).fanout outer))

abbrev LiveCornerLayoutRefresh.Sweep := prodBitEncoding Context_liveCornerLayoutRefresh (prodBitEncoding Word Layouts)
abbrev LiveCornerLayoutRefresh.Mark := optionBitEncoding Socket_liveCornerLayoutRefresh

def cornerSlotProgram : Program BoundHostSlot (Option CheckerboardSocketPair) Slot Mark :=
  twoWaySumProgram (optionSome Socket_liveCornerLayoutRefresh) (constant (sumBitEncoding N_liveCornerLayoutRefresh N_liveCornerLayoutRefresh) Mark none)

def readRefreshedLayout : Program
    ((LiveCornerLayoutInput × (List BoundHostSlot × LiveHostSlotDirectory)) × BoundHostSlot)
    ArchivedHostLocalSlot (prodBitEncoding Sweep Slot) Layout := by
  let data := projectFirst Sweep Slot
  let slot := projectSecond Sweep Slot
  let route := (projectFirst Context_liveCornerLayoutRefresh (prodBitEncoding Word Layouts)).comp data
  let tables := (projectSecond Context_liveCornerLayoutRefresh (prodBitEncoding Word Layouts)).comp data
  let live := (projectFirst Word Layouts).comp tables
  let old := (projectSecond Word Layouts).comp tables
  let picked := cornerSlotProgram.comp slot
  let address := (optionGetD Socket_liveCornerLayoutRefresh (0,(false,0),(false,0))).comp picked
  let selected := andBoolProgram.comp (((optionIsSome Socket_liveCornerLayoutRefresh).comp picked).fanout
    ((rootWordHasPortProgram Slot).comp (slot.fanout live)))
  let next := liveCornerLayoutAtProgram.comp (route.fanout address)
  let keep := liveHostSlotCodeProgram.comp (old.fanout slot)
  exact (selectByBool Layout).comp (selected.fanout (next.fanout keep))

/-- The polynomial-time program sending `(input,live,prior)` to `(prior.1,prior.1.map
    (refreshedLayout input live prior))`. -/
def liveCornerLayoutRefreshProgram :
    Program (LiveCornerLayoutInput × (List BoundHostSlot × LiveHostSlotDirectory))
      LiveHostSlotDirectory Sweep Layouts := by
  let old := (projectSecond Word Layouts).comp (projectSecond Context_liveCornerLayoutRefresh (prodBitEncoding Word Layouts))
  let keys := (projectFirst Word (listBitEncoding Layout)).comp old
  let reprint := (retainedWordRow readRefreshedLayout).comp ((Program.identity Sweep).fanout keys)
  exact keys.fanout reprint

end SymPlGH.Record
