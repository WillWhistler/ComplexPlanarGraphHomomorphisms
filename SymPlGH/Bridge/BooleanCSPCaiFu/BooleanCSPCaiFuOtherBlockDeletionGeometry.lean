module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBadBlockPairSupportExtraction

/-!
# An unaffected common block under port deletion

If the deleted physical port lies outside a selected common block,
the block's whole or discrete primitive geometry survives unchanged.
This is the geometric half of Cai–Fu Theorem 3.5's third-port
deletion case when the bad block contains only the two witness ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- An anchor of a coarse block different from the deleted port's
coarse block is itself a surviving physical port. -/
theorem caiFuOtherCoarseBlock_anchor_ne_removed
    {Port : Type} (coarse : Setoid Port)
    (removed anchor : Port)
    (hother : Quotient.mk coarse anchor ≠
      Quotient.mk coarse removed) :
    anchor ≠ removed := by
  intro h
  exact hother (by rw [h])

/-- Ports in a whole coarse block lie in the same fine class, even
when the chosen anchor is not the block's original witness. -/
theorem caiFuWholeFineBlock_related_of_sameBlock
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (anchor port : Port)
    (hwhole : CaiFuWholeFineBlock fine coarse hcontains
      (Quotient.mk coarse anchor))
    (hblock : Quotient.mk coarse port =
      Quotient.mk coarse anchor) :
    fine.r port anchor := by
  have hselected := caiFuWholeFineBlock_selected_unique
    fine coarse hcontains anchor hwhole
    (Quotient.mk fine port) hblock
  exact Quotient.exact hselected

end SymPlGH.Bridge
