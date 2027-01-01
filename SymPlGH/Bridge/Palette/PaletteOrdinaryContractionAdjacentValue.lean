module

public import SymPlGH.Bridge.Palette.PaletteOrdinaryContractionCapValue

/-!
# Adjacent cap with the original surviving order

Rotate the chosen adjacent pair to the initial positions, cap it,
then restore the original order of the surviving ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open scoped BigOperators

variable {F : Type} [Field F] {d a c : ℕ} {palette : Palette F d}

namespace PaletteFormalBoundary

private theorem append_comp_finAddFlip
    {A : Type} {m n : ℕ} (first : Fin m → A) (last : Fin n → A) :
    Fin.append first last ∘ finAddFlip = Fin.append last first := by
  funext index
  refine Fin.addCases (fun i => ?_) (fun j => ?_) index
  · rw [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
  · rw [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

end PaletteFormalBoundary

end SymPlGH.Bridge
