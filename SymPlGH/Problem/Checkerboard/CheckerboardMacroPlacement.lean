module

public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Encoding.ListSizeMonotone
public import Mathlib.Data.List.Perm.Basic

/-!
# Stable incidence of the placed checkerboard macro graph

A site stores the cyclic row of its named sockets. Each directed arc
has two socket names and an existing whole-word or current reference.
List positions are stable addresses. An erased site or arc leaves an
empty slot, and a replacement appends its new rows.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The local name of a word socket or an occupied current socket. -/
abbrev CheckerboardMacroPort := ℕ ⊕ Bool

/-- The physical site and its local socket name. -/
abbrev CheckerboardMacroSocket := ℕ × CheckerboardMacroPort

/-- A directed whole-word address and its turn bit, or a physical
source reference and its shore. The coefficients are read elsewhere. -/
abbrev CheckerboardMacroOperand := (ℕ × Bool) ⊕ (ℕ × Bool)

/-- The existing live owner address, the issued vacuum source and
shore, or an original primal/host track and its contact slot. -/
abbrev CheckerboardMacroSiteRole := ℕ ⊕ ((ℕ × Bool) ⊕ ((ℕ ⊕ ℕ) × ℕ))

/-- A bare junction has no owner or source key. Other sites use an
existing reference at their own stable position in the macro graph. -/
abbrev CheckerboardMacroSite := Option CheckerboardMacroSiteRole × List CheckerboardMacroPort
/-- An arc of the macro: a pair of sockets. -/
abbrev CheckerboardMacroArc := (CheckerboardMacroSocket × CheckerboardMacroSocket) × CheckerboardMacroOperand

/-- An ambient face named by an original directed core flag or by
a directed macro arc. `none` names the unbounded face. -/
abbrev CheckerboardMacroAmbientFace := Option (ℕ ⊕ (ℕ × Bool))

/-- The representative site of a detached component, its ambient
face, and its ordered slot in that face. -/
abbrev CheckerboardMacroAnchor := ℕ × (CheckerboardMacroAmbientFace × ℕ)

/-- A placement of the macro: optional sites and arcs. -/
abbrev CheckerboardMacroPlacement :=
  List (Option CheckerboardMacroSite) × (List (Option CheckerboardMacroArc) × List CheckerboardMacroAnchor)

/-- Retire old site and arc addresses, append new cyclic site rows
and arcs, and replace the listed detached-component anchor rows.
The new sockets and anchors use absolute addresses. -/
abbrev CheckerboardMacroRegionEdit :=
  ((List ℕ × List ℕ) × (List CheckerboardMacroSite × List CheckerboardMacroArc)) ×
    (List ℕ × List CheckerboardMacroAnchor)

abbrev CheckerboardCheckerboardMacroPlacement.N := natBitEncoding
open CheckerboardCheckerboardMacroPlacement
abbrev B_checkerboardMacroPlacement := boolBitEncoding
abbrev CheckerboardCheckerboardMacroPlacement.Names := listBitEncoding N
abbrev CheckerboardCheckerboardMacroPlacement.Ref := prodBitEncoding N B_checkerboardMacroPlacement
/-- The bit encoding of `CheckerboardMacroPort`, as the sum of `N` and `B`. -/
abbrev checkerboardMacroPortBits : BitEncoding CheckerboardMacroPort := sumBitEncoding N B_checkerboardMacroPlacement
/-- The bit encoding of `(ℕ ⊕ ℕ) × ℕ`. -/
abbrev checkerboardMacroTrackSlotBits : BitEncoding ((ℕ ⊕ ℕ) × ℕ) := prodBitEncoding (sumBitEncoding N N) N
/-- The bit encoding of `CheckerboardMacroSiteRole`. -/
abbrev checkerboardMacroSiteRoleBits : BitEncoding CheckerboardMacroSiteRole :=
  sumBitEncoding N (sumBitEncoding Ref checkerboardMacroTrackSlotBits)
/-- The bit encoding of `CheckerboardMacroSite`. -/
abbrev checkerboardMacroSiteBits : BitEncoding CheckerboardMacroSite :=
  prodBitEncoding (optionBitEncoding checkerboardMacroSiteRoleBits) (listBitEncoding checkerboardMacroPortBits)
/-- The bit encoding of `CheckerboardMacroSocket`, as pairs of `N` and `checkerboardMacroPortBits`. -/
abbrev checkerboardMacroSocketBits : BitEncoding CheckerboardMacroSocket := prodBitEncoding N checkerboardMacroPortBits
/-- The bit encoding of `CheckerboardMacroOperand`, as the sum of `Ref` and `Ref`. -/
abbrev checkerboardMacroOperandBits : BitEncoding CheckerboardMacroOperand := sumBitEncoding Ref Ref
/-- The bit encoding of `CheckerboardMacroArc`. -/
abbrev checkerboardMacroArcBits : BitEncoding CheckerboardMacroArc :=
  prodBitEncoding (prodBitEncoding checkerboardMacroSocketBits checkerboardMacroSocketBits) checkerboardMacroOperandBits

/-- The bit encoding of `CheckerboardMacroAnchor`. -/
abbrev checkerboardMacroAnchorBits : BitEncoding CheckerboardMacroAnchor :=
  prodBitEncoding N (prodBitEncoding (optionBitEncoding (sumBitEncoding N Ref)) N)

abbrev CheckerboardCheckerboardMacroPlacement.Anchors := listBitEncoding checkerboardMacroAnchorBits
abbrev AnchorChanges := prodBitEncoding Names Anchors

/-- The bit encoding of `CheckerboardMacroPlacement`. -/
abbrev checkerboardMacroPlacementBits : BitEncoding CheckerboardMacroPlacement :=
  prodBitEncoding (listBitEncoding (optionBitEncoding checkerboardMacroSiteBits))
    (prodBitEncoding (listBitEncoding (optionBitEncoding checkerboardMacroArcBits)) Anchors)

/-- The bit encoding of `CheckerboardMacroRegionEdit`. -/
abbrev checkerboardMacroRegionEditBits : BitEncoding CheckerboardMacroRegionEdit :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding Names Names)
    (prodBitEncoding (listBitEncoding checkerboardMacroSiteBits) (listBitEncoding checkerboardMacroArcBits))) AnchorChanges

def retiredNameProgram : Program (ℕ × List ℕ) Bool (prodBitEncoding N Names) B_checkerboardMacroPlacement :=
  anyBoolFramedListProgram.comp (retainedWordRow equal)

/-- The owner key names the existing live owner directory and
coefficient index. The table stores no body or coefficient data. -/
def CheckerboardMacroPlacement.ownerKeyAt (layout : CheckerboardMacroPlacement) (site : ℕ) : Option ℕ :=
  (layout.1[site]?.join.bind Prod.fst).bind (fun role => role.elim some (fun _ => none))

def replaceMacroRowsProgram {A : Type} (bits : BitEncoding A) :
    Program ((List ℕ × List (Option A)) × List A) (List (Option A))
      (prodBitEncoding (prodBitEncoding Names (listBitEncoding (optionBitEncoding bits))) (listBitEncoding bits))
      (listBitEncoding (optionBitEncoding bits)) := by
  let Opt := optionBitEncoding bits
  let Rows := listBitEncoding Opt
  let Current := prodBitEncoding Names Rows
  let Indexed := prodBitEncoding N Opt
  let key := (projectFirst N Opt).comp (projectSecond Names Indexed)
  let retired := projectFirst Names Indexed
  let row := (projectSecond N Opt).comp (projectSecond Names Indexed)
  let erase := (selectByBool Opt).comp
    ((retiredNameProgram.comp (key.fanout retired)).fanout
      ((constant (prodBitEncoding Names Indexed) Opt none).fanout row))
  let keep := (indexedRetainedWordRow erase).comp (projectFirst Current (listBitEncoding bits))
  let fresh := (mapFramedList (optionSome bits)).comp (projectSecond Current (listBitEncoding bits))
  exact (appendFramedList Opt).comp (keep.fanout fresh)

abbrev CheckerboardCheckerboardMacroPlacement.S := checkerboardMacroSiteBits
abbrev CheckerboardCheckerboardMacroPlacement.A := checkerboardMacroArcBits
abbrev CheckerboardCheckerboardMacroPlacement.Sites := listBitEncoding (optionBitEncoding S)
abbrev CheckerboardCheckerboardMacroPlacement.Arcs := listBitEncoding (optionBitEncoding A)
abbrev CheckerboardCheckerboardMacroPlacement.Placement := checkerboardMacroPlacementBits
abbrev CheckerboardCheckerboardMacroPlacement.Retired := prodBitEncoding Names Names
abbrev New := prodBitEncoding (listBitEncoding S) (listBitEncoding A)
abbrev CheckerboardCheckerboardMacroPlacement.Local := prodBitEncoding Retired New
abbrev CheckerboardCheckerboardMacroPlacement.Edit := checkerboardMacroRegionEditBits
abbrev CheckerboardCheckerboardMacroPlacement.Anchor := checkerboardMacroAnchorBits

def replaceMacroAnchorsProgram :
    Program (List CheckerboardMacroAnchor × (List ℕ × List CheckerboardMacroAnchor)) (List CheckerboardMacroAnchor)
      (prodBitEncoding Anchors AnchorChanges) Anchors := by
  let input := prodBitEncoding Anchors AnchorChanges
  let changes := projectSecond Anchors AnchorChanges
  let retired := (projectFirst Names Anchors).comp changes
  let key := (projectFirst N (prodBitEncoding (optionBitEncoding (sumBitEncoding N Ref)) N)).comp
    (projectSecond input Anchor)
  let remove := retiredNameProgram.comp (key.fanout (retired.comp (projectFirst input Anchor)))
  let survivor := retainedFramedFilter input Anchor (projectFirst Anchors AnchorChanges)
    ((ofFiniteDomain B_checkerboardMacroPlacement B_checkerboardMacroPlacement Bool.not).comp remove)
  exact (appendFramedList Anchor).comp (survivor.fanout ((projectSecond Names Anchors).comp changes))

/-- Commit a region replacement while retaining every stable name
outside the selected site and arc lists. -/
def checkerboardMacroPlacementReplaceProgram :
    Program (CheckerboardMacroPlacement × CheckerboardMacroRegionEdit) CheckerboardMacroPlacement
      (prodBitEncoding Placement Edit) Placement := by
  let old := projectFirst Placement Edit
  let edit := projectSecond Placement Edit
  let localEdit := (projectFirst Local AnchorChanges).comp edit
  let retire := (projectFirst Retired New).comp localEdit
  let new := (projectSecond Retired New).comp localEdit
  let arcAnchors := (projectSecond Sites (prodBitEncoding Arcs Anchors)).comp old
  let site := (replaceMacroRowsProgram S).comp
    ((((projectFirst Names Names).comp retire).fanout ((projectFirst Sites (prodBitEncoding Arcs Anchors)).comp old)).fanout
      ((projectFirst (listBitEncoding S) (listBitEncoding A)).comp new))
  let arc := (replaceMacroRowsProgram A).comp
    ((((projectSecond Names Names).comp retire).fanout ((projectFirst Arcs Anchors).comp arcAnchors)).fanout
      ((projectSecond (listBitEncoding S) (listBitEncoding A)).comp new))
  let anchors := replaceMacroAnchorsProgram.comp
    (((projectSecond Arcs Anchors).comp arcAnchors).fanout ((projectSecond Local AnchorChanges).comp edit))
  exact site.fanout (arc.fanout anchors)

/-- The additional encoded payload of the emitted site, arc and
anchor lists. Each list shares its closing frame with the old table. -/
def CheckerboardMacroRegionEdit.charge (edit : CheckerboardMacroRegionEdit) : ℕ :=
  2*(Sites.size (edit.1.2.1.map some) - 2) + 2*(Arcs.size (edit.1.2.2.map some) - 2) +
    (Anchors.size edit.2.2 - 2)

/-- For a directed macro arc, `false` is the start and `true` the
finish. Keeping this bit prevents exchanging the two old ends. -/
def CheckerboardMacroArc.sockets (row : Option CheckerboardMacroArc) :
    List (CheckerboardMacroSocket × Bool) :=
  row.elim [] (fun arc => [(arc.1.1,false),(arc.1.2,true)])

end SymPlGH.Record
