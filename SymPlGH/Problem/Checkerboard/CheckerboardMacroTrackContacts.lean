module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroRimRows
public import SymPlGH.Problem.Live.LivePrintedGateTracks
public import SymPlGH.Source.Checkerboard.CheckerboardTrackRotation
public import PlanarHom.ContextNatSortMachines
public import PlanarHom.PlanarityLRPrimitiveMachines
public import PlanarHom.SourceListRecode
public import PlanarHom.LocalListRecode

/-!
# Read the old ribbon contacts of a directed original track interval
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_checkerboardMacroTrackContacts := natBitEncoding
abbrev B_checkerboardMacroTrackContacts := boolBitEncoding
private abbrev Names := listBitEncoding N_checkerboardMacroTrackContacts
abbrev CheckerboardMacroTrackContacts.Track := sumBitEncoding N_checkerboardMacroTrackContacts N_checkerboardMacroTrackContacts
open CheckerboardMacroTrackContacts
private abbrev Slot := checkerboardMacroTrackSlotBits
private abbrev Role := checkerboardMacroSiteRoleBits
private abbrev Site := checkerboardMacroSiteBits
private abbrev Sites := listBitEncoding (optionBitEncoding Site)
private abbrev Placement := checkerboardMacroPlacementBits

/-- The original track, direction and half-open bounds in that track's
forward slot order. The bounds can be used in either direction. -/
abbrev CheckerboardMacroTrackInterval := ((ℕ ⊕ ℕ) × Bool) × (ℕ × ℕ)

/-- The bit encoding of `CheckerboardMacroTrackInterval`. -/
abbrev checkerboardMacroTrackIntervalBits : BitEncoding CheckerboardMacroTrackInterval :=
  prodBitEncoding (prodBitEncoding Track B_checkerboardMacroTrackContacts) (prodBitEncoding N_checkerboardMacroTrackContacts N_checkerboardMacroTrackContacts)

/-- Only the existing crossing role belongs to a physical track. -/
def checkerboardMacroTrackSlot (site : Option CheckerboardMacroSite) : Option ((ℕ ⊕ ℕ) × ℕ) :=
  (site.bind Prod.fst).bind (fun role => role.elim (fun _ => none) (fun other => other.elim (fun _ => none) some))

private abbrev Interval := checkerboardMacroTrackIntervalBits
private abbrev Item := prodBitEncoding N_checkerboardMacroTrackContacts (optionBitEncoding Site)

private abbrev Src := PlanarHom.Complexity.BitEncoding.nat

end SymPlGH.Record
