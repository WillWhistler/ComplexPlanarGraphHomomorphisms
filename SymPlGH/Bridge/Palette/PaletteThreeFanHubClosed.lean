module

public import SymPlGH.Bridge.Palette.PaletteTwoFanHub

/-!
# Three fans exhausting a positive hub

The first fan may serve as a negative input cap. The second and third
fans then consume the remaining hub legs. The resulting exterior has
only negative ports, so its boundary cut can be rotated before bending.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The opposite parallel word with no opposite ports is all `false`. -/
theorem oppositeParallelWord_zero (n : ℕ) :
    oppositeParallelWord n 0 = (fun _ : Fin (n+0) => false) := by
  funext i
  simp [oppositeParallelWord]

/-- A positive hub closed by three fans. -/
def threeFanHubClosed
    (palette : Palette F d)
    (n₁ n₂ n₃ h₁ h₂ h₃ : ℕ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (hub : PaletteFormalBoundary palette
      (fun _ : Fin (((0+h₃)+h₂)+h₁) => true))
    (fan₁ : PaletteFormalBoundary palette
      (fun _ : Fin (n₁+h₁) => false))
    (fan₂ : PaletteFormalBoundary palette
      (fun _ : Fin (n₂+h₂) => false))
    (fan₃ : PaletteFormalBoundary palette
      (fun _ : Fin (n₃+h₃) => false)) :
    PaletteFormalBoundary palette
      (oppositeParallelWord (((0+n₁)+n₂)+n₃) 0) :=
  attachNegativeFanToHub palette ((0+n₁)+n₂) n₃ 0 h₃ hn₃
    (twoFanHub palette h₃ n₁ n₂ h₁ h₂ hn₁ hn₂
      hub fan₁ fan₂) fan₃

/-- The three-fan closure of a hub, as a negative boundary. -/
def threeFanHubClosedNegative
    (palette : Palette F d)
    (n₁ n₂ n₃ h₁ h₂ h₃ : ℕ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (hub : PaletteFormalBoundary palette
      (fun _ : Fin (((0+h₃)+h₂)+h₁) => true))
    (fan₁ : PaletteFormalBoundary palette
      (fun _ : Fin (n₁+h₁) => false))
    (fan₂ : PaletteFormalBoundary palette
      (fun _ : Fin (n₂+h₂) => false))
    (fan₃ : PaletteFormalBoundary palette
      (fun _ : Fin (n₃+h₃) => false)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (((0+n₁)+n₂)+n₃) => false) :=
  ((threeFanHubClosed palette n₁ n₂ n₃ h₁ h₂ h₃
    hn₁ hn₂ hn₃ hub fan₁ fan₂ fan₃).relabelColour
      (oppositeParallelWord_zero (((0+n₁)+n₂)+n₃))).castPortCount
        (Nat.add_zero (((0+n₁)+n₂)+n₃))

end SymPlGH.Bridge
