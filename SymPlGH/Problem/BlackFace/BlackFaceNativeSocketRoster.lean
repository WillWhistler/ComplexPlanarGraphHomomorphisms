module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketNumbering
public import SymPlGH.Problem.BlackFace.BlackFaceSiteScaleRows

/-!
# The shared native socket roster from the public marked source

All declared sites retain their original rows and complete mark
words. The signed coupons follow their compact edge ranks. The
selected and other face rows retain their ordered old dart visits.
Each record carries the native shared addresses on those sockets.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Complexity.Structured

abbrev N_blackFaceNativeSocketRoster := natBitEncoding
abbrev Row_blackFaceNativeSocketRoster := listBitEncoding N_blackFaceNativeSocketRoster
abbrev Rows_blackFaceNativeSocketRoster := listBitEncoding Row_blackFaceNativeSocketRoster
abbrev BlackFaceNativeSocketRoster.Addresses := listBitEncoding checkerboardSocketAddressBits
open BlackFaceNativeSocketRoster
abbrev FlagSocket := prodBitEncoding exteriorSiteFlagBits Addresses
abbrev SiteControl := checkerboardSiteControlBits
abbrev ControlRows := listBitEncoding SiteControl
abbrev PairRow := listBitEncoding checkerboardSocketPairBits
abbrev BlackFaceNativeSocketRoster.Contours := prodBitEncoding Row_blackFaceNativeSocketRoster Rows_blackFaceNativeSocketRoster
abbrev BlackFaceNativeSocketRoster.Ordinary := SymPlGH.GHStatement.publicInputBits.toFinEncoding

/-- Original site flags with their native socket addresses,
together with the complete word of marks at that site. -/
abbrev CheckerboardSiteSocketControl :=
  List (ExteriorSiteFlag × List CheckerboardSocketAddress) × List ℕ

/-- The bit encoding of `CheckerboardSiteSocketControl`. -/
abbrev checkerboardSiteSocketControlBits : BitEncoding CheckerboardSiteSocketControl :=
  prodBitEncoding (listBitEncoding FlagSocket) Row_blackFaceNativeSocketRoster

abbrev SiteSocketRows := listBitEncoding checkerboardSiteSocketControlBits

/-- Left and right site rows, signed edge rows, then the selected
and unopened face rows. Face pairs are in logical input order. -/
abbrev CheckerboardNativeSocketRoster :=
  (List CheckerboardSiteSocketControl × List CheckerboardSiteSocketControl) ×
    (List CheckerboardSocketPair × (List CheckerboardSocketPair × List (List CheckerboardSocketPair)))

/-- The bit encoding of `CheckerboardNativeSocketRoster`. -/
abbrev checkerboardNativeSocketRosterBits : BitEncoding CheckerboardNativeSocketRoster :=
  prodBitEncoding (prodBitEncoding SiteSocketRows SiteSocketRows)
    (prodBitEncoding PairRow (prodBitEncoding PairRow (listBitEncoding PairRow)))

/-- The socket control of a site. -/
def checkerboardSiteSocketControl (negative : List ℕ) (site : CheckerboardSiteControl) : CheckerboardSiteSocketControl :=
  (site.1.map (fun flag => (flag,checkerboardSiteFlagSockets negative flag)),site.2)

def siteSocketControlProgram : Program (List ℕ × CheckerboardSiteControl) CheckerboardSiteSocketControl
    (prodBitEncoding Row_blackFaceNativeSocketRoster SiteControl) checkerboardSiteSocketControlBits :=
  let site := projectSecond Row_blackFaceNativeSocketRoster SiteControl
  let negative := projectFirst Row_blackFaceNativeSocketRoster SiteControl
  let tagged := (projectSecond Row_blackFaceNativeSocketRoster exteriorSiteFlagBits).fanout checkerboardSiteFlagSocketsProgram
  let flags := (projectFirst checkerboardSiteRowBits Row_blackFaceNativeSocketRoster).comp site
  let marks := (projectSecond checkerboardSiteRowBits Row_blackFaceNativeSocketRoster).comp site
  ((retainedWordRow tagged).comp (negative.fanout flags)).fanout marks

private theorem siteSocketControlProgram_run (negative : List ℕ) (site : CheckerboardSiteControl) :
    siteSocketControlProgram.run (negative,site) = checkerboardSiteSocketControl negative site := by
  simp only [siteSocketControlProgram,checkerboardSiteSocketControl,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,retainedWordRow_run,checkerboardSiteFlagSocketsProgram_run]

def siteSocketControlsProgram : Program (List ℕ × (List CheckerboardSiteControl × List CheckerboardSiteControl))
    (List CheckerboardSiteSocketControl × List CheckerboardSiteSocketControl)
    (prodBitEncoding Row_blackFaceNativeSocketRoster (prodBitEncoding ControlRows ControlRows)) (prodBitEncoding SiteSocketRows SiteSocketRows) :=
  let negative := projectFirst Row_blackFaceNativeSocketRoster (prodBitEncoding ControlRows ControlRows)
  let sites := projectSecond Row_blackFaceNativeSocketRoster (prodBitEncoding ControlRows ControlRows)
  let controls := retainedWordRow siteSocketControlProgram
  (controls.comp (negative.fanout ((projectFirst ControlRows ControlRows).comp sites))).fanout
    (controls.comp (negative.fanout ((projectSecond ControlRows ControlRows).comp sites)))

private theorem siteSocketControlsProgram_run
    (negative : List ℕ) (sites : List CheckerboardSiteControl × List CheckerboardSiteControl) :
    siteSocketControlsProgram.run (negative,sites) =
      (sites.1.map (checkerboardSiteSocketControl negative),sites.2.map (checkerboardSiteSocketControl negative)) := by
  simp only [siteSocketControlsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    retainedWordRow_run,siteSocketControlProgram_run]

def faceSocketPairsProgram : Program (ℕ × (List ℕ × List (List ℕ)))
    (List CheckerboardSocketPair × List (List CheckerboardSocketPair))
    (prodBitEncoding N_blackFaceNativeSocketRoster Contours) (prodBitEncoding PairRow (listBitEncoding PairRow)) :=
  let count := projectFirst N_blackFaceNativeSocketRoster Contours
  let contours := projectSecond N_blackFaceNativeSocketRoster Contours
  let oneFace := retainedWordRow checkerboardBlackSocketPairProgram
  (oneFace.comp (count.fanout ((projectFirst Row_blackFaceNativeSocketRoster Rows_blackFaceNativeSocketRoster).comp contours))).fanout
    ((retainedWordRow oneFace).comp (count.fanout ((projectSecond Row_blackFaceNativeSocketRoster Rows_blackFaceNativeSocketRoster).comp contours)))

private theorem faceSocketPairsProgram_run (count : ℕ) (contours : List ℕ × List (List ℕ)) :
    faceSocketPairsProgram.run (count,contours) =
      (contours.1.map (checkerboardBlackSocketPair count),contours.2.map (List.map (checkerboardBlackSocketPair count))) := by
  simp only [faceSocketPairsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    retainedWordRow_run,checkerboardBlackSocketPairProgram_run]

variable {l r : ℕ} (P : Presentation l r)

/-- A standard bit program reads the shared socket addresses using
only the seeded public encoding and the original mark rows. -/
def seededCheckerboardSocketRosterProgram :
    Program (SeededCheckerboardInput P) CheckerboardNativeSocketRoster
      (seededCheckerboardInputBits P) checkerboardNativeSocketRosterBits :=
  let source := projectFirst (fieldedInputBits P) N_blackFaceNativeSocketRoster
  let ordinary := Program.ofPolytime publicInputBits Ordinary PlaneInput.toOrdinaryInput
    PlaneInput.toOrdinaryBitized_polytime
  let graph := (ordinary.comp (fieldedGraphProgram P)).comp source
  let seed := projectSecond (fieldedInputBits P) N_blackFaceNativeSocketRoster
  let negative := numberedCheckerboardNegativeRosterProgram.comp (publicExteriorMapTablesProgram.comp graph)
  let contours := publicExteriorContoursProgram.comp (graph.fanout seed)
  let sites := siteSocketControlsProgram.comp (negative.fanout ((fieldedCheckerboardSiteControls P).comp source))
  let signed := checkerboardSignedSocketRowsProgram.comp negative
  let faces := faceSocketPairsProgram.comp (((lengthFramedList N_blackFaceNativeSocketRoster).comp negative).fanout contours)
  (sites.fanout (signed.fanout faces)).restrictInput

abbrev BlackFaceNativeSocketRoster.graph (input : SeededCheckerboardInput P) := input.source.graph
abbrev BlackFaceNativeSocketRoster.negative (input : SeededCheckerboardInput P) := publicNegativeRoster (graph P input)

/-- Each emitted row is the corresponding original row with its
socket addresses attached. List indexing and mapping preserve
multiplicities in the original words and order of all visits. -/
theorem seededCheckerboardSocketRosterProgram_exact (input : SeededCheckerboardInput P)
    (well : (publicBlockFaceMap (graph P input)).WellFormed) :
    let map := publicBlockFaceMap (graph P input)
    let selected := MapCode.orbitPortList (map.facePermutation well) input.seed.val
    let unopened := otherBlackFaceRoots map well input.seed.val
    let address (dart : Fin map.dartCount) := checkerboardBlackSocketPair (negative P input).length dart.val
    (seededCheckerboardSocketRosterProgram P).run input =
      ((List.ofFn (fun v => checkerboardSiteSocketControl (negative P input)
          (checkerboardPrintedSiteRow (graph P input) (.inl v),(input.source.leftMarks v).map Fin.val)),
        List.ofFn (fun v => checkerboardSiteSocketControl (negative P input)
          (checkerboardPrintedSiteRow (graph P input) (.inr v),(input.source.rightMarks v).map Fin.val))),
        ((negative P input).mapIdx (fun i e => (e,((true,i),(false,i)))),
          (selected.map address,
            unopened.map (fun root => (MapCode.orbitPortList (map.facePermutation well) root).map address)))) := by
  intro map selected unopened address
  simp only [seededCheckerboardSocketRosterProgram,Program.restrictInput_run,Program.fanout_run,Program.comp_run,
    projectFirst_run,projectSecond_run]
  rw [publicExteriorMapTablesProgram_exact]
  change (siteSocketControlsProgram.run
      (negative P input,(fieldedCheckerboardSiteControls P).run input.source),
    (checkerboardSignedSocketRowsProgram.run (negative P input),
      faceSocketPairsProgram.run ((lengthFramedList N_blackFaceNativeSocketRoster).run (negative P input),
        publicExteriorContoursProgram.run ((graph P input).toOrdinaryInput,input.val.2)))) = _
  rw [siteSocketControlsProgram_run,fieldedCheckerboardSiteControls_exact,checkerboardSignedSocketRowsProgram_run,
    lengthFramedList_run,← input.seed_address,publicExteriorContoursProgram_exact (graph P input).toOrdinaryInput well input.seed.val,
    faceSocketPairsProgram_run]
  simp only [List.map_ofFn,List.map_map,Function.comp_def]
  rfl

end SymPlGH.Record
