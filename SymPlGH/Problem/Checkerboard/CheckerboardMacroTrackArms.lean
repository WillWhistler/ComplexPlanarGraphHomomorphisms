module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroTrackContacts

/-!
# Exact old arms at the measured track contacts

The site's two old sockets are based at the forward track germ.
Reading the opposite direction reverses the contact row and exchanges
its left and right old arms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev CheckerboardMacroTrackArms.N := natBitEncoding
open CheckerboardMacroTrackArms
abbrev B_checkerboardMacroTrackArms := boolBitEncoding
private abbrev Socket := checkerboardMacroSocketBits
private abbrev Sockets := listBitEncoding Socket
private abbrev Port := checkerboardMacroPortBits
private abbrev Ports := listBitEncoding Port
private abbrev Site := checkerboardMacroSiteBits
private abbrev Sites := listBitEncoding (optionBitEncoding Site)
private abbrev Arc := checkerboardMacroArcBits
private abbrev Placement := checkerboardMacroPlacementBits
private abbrev Interval := checkerboardMacroTrackIntervalBits

/-- The stable old arc name and its original directed endpoint.
The Boolean is false at a source and true at a target. -/
abbrev CheckerboardMacroArcEnd := ℕ × Bool

/-- The bit encoding of `CheckerboardMacroArcEnd`, as pairs of `N` and `B`. -/
abbrev checkerboardMacroArcEndBits : BitEncoding CheckerboardMacroArcEnd := prodBitEncoding N B_checkerboardMacroTrackArms

abbrev CheckerboardMacroTrackArms.End := checkerboardMacroArcEndBits
private abbrev Ends := listBitEncoding End
private abbrev Binding := prodBitEncoding Socket End
private abbrev Bindings := listBitEncoding Binding
private abbrev Named := prodBitEncoding N Arc
private abbrev Context := prodBitEncoding Sockets Ends

/-- Read the exact occupied socket on a stable named arc. -/
def checkerboardMacroSocketAtEnd (layout : CheckerboardMacroPlacement)
    (flag : CheckerboardMacroArcEnd) : Option CheckerboardMacroSocket :=
  (layout.2.1[flag.1]?.join).map (fun arc => if flag.2 then arc.1.2 else arc.1.1)

private abbrev Request := prodBitEncoding (prodBitEncoding Sites Context) (prodBitEncoding B_checkerboardMacroTrackArms N)
abbrev CheckerboardMacroTrackArms.NamedRow := prodBitEncoding N (prodBitEncoding (optionBitEncoding End) (optionBitEncoding End))

/-- Stable site name, then its ordered left and right old arms. -/
abbrev CheckerboardMacroTrackArmRow := ℕ × (Option CheckerboardMacroArcEnd × Option CheckerboardMacroArcEnd)

/-- The bit encoding of `CheckerboardMacroTrackArmRow`. -/
abbrev checkerboardMacroTrackArmRowBits : BitEncoding CheckerboardMacroTrackArmRow := NamedRow

private abbrev Rows := listBitEncoding checkerboardMacroTrackArmRowBits

end SymPlGH.Record
