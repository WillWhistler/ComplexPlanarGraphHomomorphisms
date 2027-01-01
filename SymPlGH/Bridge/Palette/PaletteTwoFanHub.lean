module

public import SymPlGH.Bridge.Palette.PaletteHubFanAttachValue
public import SymPlGH.Bridge.Palette.PaletteFourFanHub
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
/-!
# Two ordered fans around a copy hub

The first and second negative fans consume consecutive positive hub
bundles. A residual positive hub block remains on the outer boundary.
Each bundle uses the certified adjacent planar closure.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The hub before any fan is attached. -/
def twoFanHubStart (palette : Palette F d)
    (l h₁ h₂ : ℕ)
    (hub : PaletteFormalBoundary palette
      (fun _ : Fin (((0+l)+h₂)+h₁) => true)) :
    PaletteFormalBoundary palette
      (oppositeParallelWord 0 (((0+l)+h₂)+h₁)) :=
  (hub.castPortCount
    (Nat.zero_add (((0+l)+h₂)+h₁)).symm).relabelColour
      (hub_as_initial_word (((0+l)+h₂)+h₁))

/-- The hub with the first fan attached. -/
def twoFanHubFirst
    (palette : Palette F d)
    (l n₁ h₁ h₂ : ℕ) (hn₁ : 0 < n₁)
    (hub : PaletteFormalBoundary palette
      (fun _ : Fin (((0+l)+h₂)+h₁) => true))
    (fan₁ : PaletteFormalBoundary palette
      (fun _ : Fin (n₁+h₁) => false)) :
    PaletteFormalBoundary palette
      (oppositeParallelWord (0+n₁) ((0+l)+h₂)) :=
  attachNegativeFanToHub palette 0 n₁ ((0+l)+h₂) h₁
    hn₁ (twoFanHubStart palette l h₁ h₂ hub) fan₁

/-- The hub with both ordered fans attached. -/
def twoFanHub
    (palette : Palette F d)
    (l n₁ n₂ h₁ h₂ : ℕ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hub : PaletteFormalBoundary palette
      (fun _ : Fin (((0+l)+h₂)+h₁) => true))
    (fan₁ : PaletteFormalBoundary palette
      (fun _ : Fin (n₁+h₁) => false))
    (fan₂ : PaletteFormalBoundary palette
      (fun _ : Fin (n₂+h₂) => false)) :
    PaletteFormalBoundary palette
      (oppositeParallelWord ((0+n₁)+n₂) (0+l)) :=
  attachNegativeFanToHub palette (0+n₁) n₂ (0+l) h₂
    hn₂ (twoFanHubFirst palette l n₁ h₁ h₂ hn₁ hub fan₁)
      fan₂

end SymPlGH.Bridge
