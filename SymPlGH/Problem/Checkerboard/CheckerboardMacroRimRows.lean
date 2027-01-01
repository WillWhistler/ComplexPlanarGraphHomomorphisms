module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroPlacement
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.SumTwoWay
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveTables

/-!
# Dense rim incidence reads from stable macro addresses

Each occupied macro arc gives two consecutive directed flags. The
output retains the stable edge address and both physical site names
at each dense edge position. A measured rim can use this crosswalk
to supply the oriented rim flags and the ordered contact list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_checkerboardMacroRimRows := natBitEncoding
abbrev B_checkerboardMacroRimRows := boolBitEncoding
abbrev CheckerboardMacroRimRows.P := checkerboardMacroPortBits
open CheckerboardMacroRimRows
abbrev CheckerboardMacroRimRows.Socket := checkerboardMacroSocketBits
abbrev CheckerboardMacroRimRows.Sockets := listBitEncoding Socket
abbrev CheckerboardMacroRimRows.Site := checkerboardMacroSiteBits
abbrev CheckerboardMacroRimRows.Sites := listBitEncoding (optionBitEncoding Site)
abbrev CheckerboardMacroRimRows.Arc := checkerboardMacroArcBits
abbrev CheckerboardMacroRimRows.Arcs := listBitEncoding (optionBitEncoding Arc)
abbrev CheckerboardMacroRimRows.Anchors := listBitEncoding checkerboardMacroAnchorBits
abbrev CheckerboardMacroRimRows.Placement := checkerboardMacroPlacementBits
abbrev CheckerboardMacroRimRows.Named := prodBitEncoding N_checkerboardMacroRimRows Arc
abbrev CheckerboardMacroRimRows.Live := listBitEncoding Named
abbrev CheckerboardMacroRimRows.Ends := prodBitEncoding Socket Socket
abbrev CheckerboardMacroRimRows.Ref := checkerboardMacroOperandBits
abbrev CheckerboardMacroRimRows.Naturals := listBitEncoding N_checkerboardMacroRimRows
abbrev EndNames := prodBitEncoding N_checkerboardMacroRimRows N_checkerboardMacroRimRows

def vacantArc : CheckerboardMacroArc := (((0,.inl 0),(0,.inl 0)),.inl (0,false))

def namedMacroArcProgram :
    Program (Unit × (ℕ × Option CheckerboardMacroArc)) (Option (ℕ × CheckerboardMacroArc))
      (prodBitEncoding unitBitEncoding (prodBitEncoding N_checkerboardMacroRimRows (optionBitEncoding Arc))) (optionBitEncoding Named) := by
  let indexed := prodBitEncoding N_checkerboardMacroRimRows (optionBitEncoding Arc)
  let input := prodBitEncoding unitBitEncoding indexed
  let row := projectSecond unitBitEncoding indexed
  let number := (projectFirst N_checkerboardMacroRimRows (optionBitEncoding Arc)).comp row
  let optional := (projectSecond N_checkerboardMacroRimRows (optionBitEncoding Arc)).comp row
  let arc := (optionGetD Arc vacantArc).comp optional
  exact (selectByBool (optionBitEncoding Named)).comp (((optionIsSome Arc).comp optional).fanout
    (((optionSome Named).comp (number.fanout arc)).fanout (constant input (optionBitEncoding Named) none)))

/-- Compact only the live arc rows, keeping each original stable
address beside its endpoints and whole-word reference. -/
def checkerboardMacroLiveArcsProgram :
    Program CheckerboardMacroPlacement (List (ℕ × CheckerboardMacroArc)) Placement Live := by
  let arcs := (projectFirst Arcs Anchors).comp (projectSecond Sites (prodBitEncoding Arcs Anchors))
  let indexed := (indexedRetainedWordRow namedMacroArcProgram).comp
    ((constant Placement unitBitEncoding ()).fanout arcs)
  exact (compactOptionFramedList Named (0,vacantArc)).comp indexed

def macroDartSocketsProgram : Program (ℕ × CheckerboardMacroArc) (List CheckerboardMacroSocket)
    Named Sockets := by
  let ends := (projectFirst Ends Ref).comp (projectSecond N_checkerboardMacroRimRows Arc)
  exact listFixedPrograms Named Socket [(projectFirst Socket Socket).comp ends,(projectSecond Socket Socket).comp ends]

def macroNextSocketProgram :
    Program (List (Option CheckerboardMacroSite) × CheckerboardMacroSocket) CheckerboardMacroSocket
      (prodBitEncoding Sites Socket) Socket := by
  let old := projectFirst Sites Socket
  let socket := projectSecond Sites Socket
  let site := (projectFirst N_checkerboardMacroRimRows P).comp socket
  let port := (projectSecond N_checkerboardMacroRimRows P).comp socket
  let row := (selectFramedListGetD (optionBitEncoding Site) none).comp (site.fanout old)
  let ports := (projectSecond (optionBitEncoding checkerboardMacroSiteRoleBits) (listBitEncoding P)).comp
    ((optionGetD Site (none,[])).comp row)
  let index := successor.comp ((firstIndexFramedList P).comp (port.fanout ports))
  let width := (lengthFramedList P).comp ports
  let slot := (projectSecond N_checkerboardMacroRimRows N_checkerboardMacroRimRows).comp (naturalDivMod.comp (index.fanout width))
  let next := (selectOptionalFramedList P).comp (slot.fanout ports)
  let data := prodBitEncoding Sites Socket
  let result := (selectByBool P).comp (((optionIsSome P).comp next).fanout
    (((optionGetD P (.inl 0)).comp next).fanout port))
  exact site.fanout result

def macroDartRotationProgram :
    Program ((List (Option CheckerboardMacroSite) × List CheckerboardMacroSocket) × CheckerboardMacroSocket) ℕ
      (prodBitEncoding (prodBitEncoding Sites Sockets) Socket) N_checkerboardMacroRimRows := by
  let row := projectFirst (prodBitEncoding Sites Sockets) Socket
  let sites := (projectFirst Sites Sockets).comp row
  let sockets := (projectSecond Sites Sockets).comp row
  let next := macroNextSocketProgram.comp (sites.fanout (projectSecond (prodBitEncoding Sites Sockets) Socket))
  exact (firstIndexFramedList Socket).comp (next.fanout sockets)

def macroDartMatesProgram : Program (Unit × (ℕ × (ℕ × CheckerboardMacroArc))) (List ℕ)
    (prodBitEncoding unitBitEncoding (prodBitEncoding N_checkerboardMacroRimRows Named)) Naturals := by
  let row := projectSecond unitBitEncoding (prodBitEncoding N_checkerboardMacroRimRows Named)
  let arc := (projectFirst N_checkerboardMacroRimRows Named).comp row
  let twice := add.comp (arc.fanout arc)
  exact listFixedPrograms (prodBitEncoding unitBitEncoding (prodBitEncoding N_checkerboardMacroRimRows Named)) N_checkerboardMacroRimRows [successor.comp twice,twice]

def macroEdgeSitesProgram : Program (ℕ × CheckerboardMacroArc) (ℕ × (ℕ × ℕ)) Named
    (prodBitEncoding N_checkerboardMacroRimRows EndNames) := by
  let ends := (projectFirst Ends Ref).comp (projectSecond N_checkerboardMacroRimRows Arc)
  let src := (projectFirst N_checkerboardMacroRimRows P).comp ((projectFirst Socket Socket).comp ends)
  let dst := (projectFirst N_checkerboardMacroRimRows P).comp ((projectSecond Socket Socket).comp ends)
  exact (projectFirst N_checkerboardMacroRimRows Arc).fanout (src.fanout dst)

abbrev EdgeSites := listBitEncoding (prodBitEncoding N_checkerboardMacroRimRows EndNames)

/-- Read the dense mate/rotation table that a finite rim program
uses, alongside the original arc name and both physical site names. -/
def checkerboardMacroRimRowsProgram :
    Program CheckerboardMacroPlacement (NumericCheckerboardMap × List (ℕ × (ℕ × ℕ)))
      Placement (prodBitEncoding numericCheckerboardMapBits EdgeSites) := by
  let live := checkerboardMacroLiveArcsProgram
  let sites := projectFirst Sites (prodBitEncoding Arcs Anchors)
  let sockets := (flattenFramedList Socket).comp ((mapFramedList macroDartSocketsProgram).comp live)
  let rotation := (retainedWordRow macroDartRotationProgram).comp ((sites.fanout sockets).fanout sockets)
  let mates := (flattenFramedList N_checkerboardMacroRimRows).comp ((indexedRetainedWordRow macroDartMatesProgram).comp
    ((constant Placement unitBitEncoding ()).fanout live))
  exact (rotation.fanout mates).fanout ((mapFramedList macroEdgeSitesProgram).comp live)

def macroOwnerKeyProgram : Program (Option CheckerboardMacroSite) (Option ℕ)
    (optionBitEncoding Site) (optionBitEncoding N_checkerboardMacroRimRows) := by
  let role := checkerboardMacroSiteRoleBits
  let optionRole := optionBitEncoding role
  let rest := sumBitEncoding (prodBitEncoding N_checkerboardMacroRimRows B_checkerboardMacroRimRows) checkerboardMacroTrackSlotBits
  let tag := (projectFirst optionRole (listBitEncoding P)).comp (optionGetD Site (none,[]))
  let read := twoWaySumProgram (optionSome N_checkerboardMacroRimRows) (constant rest (optionBitEncoding N_checkerboardMacroRimRows) none)
  exact (optionGetD (optionBitEncoding N_checkerboardMacroRimRows) none).comp
    ((mapOptionProgram read (.inl 0)).comp tag)

private theorem macroOwnerKeyProgram_run (site : Option CheckerboardMacroSite) :
    macroOwnerKeyProgram.run site = (site.bind Prod.fst).bind (fun role => role.elim some (fun _ => none)) := by
  rcases site with _ | ⟨role,ports⟩
  · rfl
  · rcases role with _ | (_ | _) <;> rfl

/-- Project the dense macro site numbering to the live owner
keys used for coefficient and occupied-source lookups. -/
def checkerboardMacroRimOwnerKeysProgram : Program CheckerboardMacroPlacement (List (Option ℕ))
    Placement (listBitEncoding (optionBitEncoding N_checkerboardMacroRimRows)) :=
  (mapFramedList macroOwnerKeyProgram).comp (projectFirst Sites (prodBitEncoding Arcs Anchors))

/-- For each site `i` of the layout, the rim owner keys program returns the owner key of `i` at
    position `i`. -/
theorem checkerboardMacroRimOwnerKeysProgram_atSite (layout : CheckerboardMacroPlacement) (i : ℕ)
    (valid : i < layout.1.length) :
    (checkerboardMacroRimOwnerKeysProgram.run layout)[i]? = some (layout.ownerKeyAt i) := by
  simp only [checkerboardMacroRimOwnerKeysProgram,Program.comp_run,projectFirst_run,mapFramedList_run,
    List.getElem?_map,List.getElem?_eq_getElem valid,Option.map_some,macroOwnerKeyProgram_run,
    CheckerboardMacroPlacement.ownerKeyAt,Option.join_some]

end SymPlGH.Record
