module

public import SymPlGH.Bridge.Palette.PaletteRectangularTensorEquiv
/-!
# Ordinary rectangular trace as a reversed boundary contraction

The cyclic boundary order of an `a → b` gadget is `a` input ports,
then `b` output ports in reversed matrix order. Reversing the whole
boundary of an opposite `b → a` tensor gives exactly the ordinary
matrix-trace pairing. The identity applies to all ambient tensors,
including empty domains and zero widths.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
variable {F : Type} [Field F] {d : ℕ}

/-- The reversed opposite of a standard `a → b` colour word is the
standard `b → a` word after the harmless addition-commutativity cast. -/
theorem oppositeReversedWord_standard (a b : ℕ) :
    oppositeReversedWord (PaletteFlagGadget.standardColour a b) =
      PaletteFlagGadget.standardColour b a ∘
        Fin.cast (Nat.add_comm a b) := by
  funext port
  change (!PaletteFlagGadget.standardColour a b (Fin.rev port)) =
    PaletteFlagGadget.standardColour b a
      (Fin.cast (Nat.add_comm a b) port)
  simp only [PaletteFlagGadget.standardColour_apply,
    Fin.val_cast, Fin.val_rev]
  have hrev : a + b - (port.val + 1) =
      a + b - 1 - port.val := by omega
  simp only [hrev]
  by_cases h : a ≤ a + b - 1 - port.val
  · have hnot : ¬ b ≤ port.val := by
      have hp := port.isLt
      omega
    simp [h, hnot]
  · have hyes : b ≤ port.val := by
      have hp := port.isLt
      omega
    simp [h, hyes]

/-- Transport the opposite context span to the standard `b → a`
rectangular span by the port-count cast. -/
def oppositeContextSpanEquiv (palette : Palette F d) (a b : ℕ) :
    paletteBoundarySpan palette
        (oppositeReversedWord
          (PaletteFlagGadget.standardColour a b)) ≃ₗ[F]
      paletteBoundarySpan palette
        (PaletteFlagGadget.standardColour b a) := by
  let h : a+b=b+a := Nat.add_comm a b
  let e := castBoundaryTensor (F := F) (d := d) h
  let src := Submodule.span F (actualBoundaryValues palette (a+b)
    (oppositeReversedWord (PaletteFlagGadget.standardColour a b)))
  have hword :
      (oppositeReversedWord (PaletteFlagGadget.standardColour a b)) ∘
        Fin.cast h.symm = PaletteFlagGadget.standardColour b a := by
    rw [oppositeReversedWord_standard]
    funext i
    simp [Function.comp_def]
  have hmap : Submodule.map e.toLinearMap src =
      Submodule.span F (actualBoundaryValues palette (b+a)
        (PaletteFlagGadget.standardColour b a)) := by
    rw [Submodule.map_span]
    change Submodule.span F
      (e '' actualBoundaryValues palette (a+b)
        (oppositeReversedWord
          (PaletteFlagGadget.standardColour a b))) = _
    rw [actualBoundaryValues_cast, hword]
  exact (e.submoduleMap src).trans (LinearEquiv.ofEq _ _ hmap)

/-- The opposite context span equivalence casts the boundary tensor. -/
@[simp] theorem oppositeContextSpanEquiv_apply_val
    (palette : Palette F d) (a b : ℕ)
    (context : paletteBoundarySpan palette
      (oppositeReversedWord
        (PaletteFlagGadget.standardColour a b))) :
    ((oppositeContextSpanEquiv palette a b) context).val =
      castBoundaryTensor (F := F) (d := d)
        (Nat.add_comm a b) context.val := rfl


end SymPlGH.Bridge
