module

public import SymPlGH.Bridge.Palette.PaletteAdjacentContextOpeningFirst

/-!
# Physical context opening across the cyclic boundary cut

Closing the final and initial ports leaves the middle ports in their
canonical order. The physical opener places one equality strand after
the output context, then rotates the external cut once: its two ends
become the first and final closing ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval

variable {F : Type} [Field F] {d : ℕ}

/-- The last position `n + 1`. -/
def wrapPairFirst (n : ℕ) : Fin (n + 2) :=
  lastPairSecond n

/-- The first position `0`. -/
def wrapPairSecond (n : ℕ) : Fin (n + 2) :=
  firstPairFirst n

/-- The final and initial ports of the cyclic pair are distinct. -/
theorem wrapPair_distinct (n : ℕ) :
    wrapPairFirst n ≠ wrapPairSecond n := by
  intro h
  have hv := congrArg Fin.val h
  simp [wrapPairFirst, wrapPairSecond,
    lastPairSecond, firstPairFirst] at hv

private theorem wrapPair_afterRemovingFirst (n : ℕ) :
    afterRemovingFirst (wrapPairFirst n) (wrapPairSecond n)
      (wrapPair_distinct n) = 0 := by
  apply (finSuccAboveEquiv (wrapPairFirst n)).injective
  simp only [afterRemovingFirst, Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [finSuccAboveEquiv_apply]
  apply Fin.ext
  change (wrapPairSecond n).val =
    ((wrapPairFirst n).succAbove (0 : Fin (n + 1))).val
  change (firstPairFirst n).val =
    ((Fin.last (n + 1)).succAbove (0 : Fin (n + 1))).val
  rw [Fin.succAbove_last]
  rfl

/-- Canonical deletion of the last and first positions retains the
middle ports at their old indices shifted by one. -/
theorem wrapPair_survivor_val (n : ℕ) (i : Fin n) :
    ((removeTwoEquivOfDistinct
      (wrapPairFirst n) (wrapPairSecond n)
      (wrapPair_distinct n)).symm i).val.val = i.val + 1 := by
  rw [removeTwoEquivOfDistinct_symm_val,
    removeTwoEquiv_symm_val]
  change ((wrapPairFirst n).succAbove
    ((afterRemovingFirst (wrapPairFirst n) (wrapPairSecond n)
      (wrapPair_distinct n)).succAbove i)).val = _
  rw [wrapPair_afterRemovingFirst]
  rw [Fin.zero_succAbove]
  change ((Fin.last (n + 1)).succAbove i.succ).val = _
  rw [Fin.succAbove_last]
  rfl

end SymPlGH.Bridge
