module

public import SymPlGH.Source.Fixed.FixedPairingCurveClosedBoundarySide
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import SymPlGH.Source.Fixed.FixedPairingCurveAlternatingCorrection
public import SymPlGH.Source.TwoMatchingFixedPointParity

/-!
# Normalize an actual alternating correction at two arc ends

On the selected complete curve component, physical edges form a free
pairing and local mates pair all internal flags. When exactly two
boundary flags lie on the component, those are the only fixed points
of the local mate involution. The finite two-matching parity theorem
therefore forces the correction bits at those ends to be opposite.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open scoped Classical

variable {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)
    (start : Fin code.flag_count)

/-- Fixed flags of the total local-mate involution are precisely
actual boundary flags. -/
theorem FixedPortPairing.mateFlag_fixed_iff_boundary
    (flag : Fin code.flag_count) :
    pairing.mateFlag hwell flag = flag ↔
      ∃ boundary : Fin code.boundaryCount,
        flag = code.boundaryFlag boundary := by
  constructor
  · intro hfixed
    cases hattach : code.attach flag with
    | inl vertex =>
        let port := code.portOfFlag hwell vertex flag hattach
        have hflag : code.portFlag vertex port = flag :=
          code.portFlag_portOfFlag hwell vertex flag hattach
        have hne := pairing.mateFlag_portFlag_ne hwell vertex port
        rw [hflag] at hne
        exact False.elim (hne hfixed)
    | inr boundary =>
        exact ⟨boundary, hwell.boundaryFlag_complete boundary flag hattach⟩
  · rintro ⟨boundary, rfl⟩
    exact pairing.mateFlag_boundaryFlag hwell boundary

/-- The total local mate map preserves every actual complete curve
component. -/
theorem FixedPortPairing.mateFlag_preserves_component
    (flag : Fin code.flag_count)
    (hselected : CurveConnected pairing start flag) :
    CurveConnected pairing start (pairing.mateFlag hwell flag) := by
  cases hattach : code.attach flag with
  | inl vertex =>
      let port := code.portOfFlag hwell vertex flag hattach
      have hflag : code.portFlag vertex port = flag :=
        code.portFlag_portOfFlag hwell vertex flag hattach
      rw [← hflag] at hselected ⊢
      simpa only [pairing.mateFlag_portFlag hwell] using
        (curveConnected_mate_iff pairing start vertex port).2 hselected
  | inr boundary =>
      have hfixed : pairing.mateFlag hwell flag = flag :=
        (pairing.mateFlag_fixed_iff_boundary hwell flag).2
          ⟨boundary, hwell.boundaryFlag_complete boundary flag hattach⟩
      rw [hfixed]
      exact hselected

noncomputable def selectedEdge :
    CurveComponentFlags pairing start →
      CurveComponentFlags pairing start :=
  fun flag =>
    ⟨code.pairing flag.val,
      (curveConnected_edge_iff hwell pairing start flag.val).2
        flag.property⟩

end SymPlGH.Source
