module

public import SymPlGH.Problem.NativeSeam.NativeSeamPlacement
public import SymPlGH.Problem.Checkerboard.CheckerboardMacroTrackArms
public import SymPlGH.Problem.MacroMeasuredOwnerCensus
public import SymPlGH.Problem.Checkerboard.CheckerboardMacroTrackOrders
public import SymPlGH.Problem.NativeSeam.NativeSeamMacroSockets
/-!
# The named macro sockets of the placed old owners
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.Record

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire)

/-- Read the original physical ports of the selected old owners in the
printed macro graph. The native host factors outside these owners can
have a finer site decomposition than the macro graph. -/
structure OldOwnerMacroSockets (layout : CheckerboardMacroPlacement)
    (owners : Set C) (represented : Set Wire) where
  site : owners ↪ ℕ
  key : owners → ℕ
  ownerAt : ∀ c, layout.ownerKeyAt (site c) = some (key c)
  lane : represented ↪ ℕ × ℕ
  usesLane : ∀ (c : owners) (p : Port c.val), A.seam c.val p ∈ represented
  port : ∀ (c : owners), Port c.val → CheckerboardMacroPort
  portAt : ∀ (c : owners) (p : Port c.val),
    checkerboardMacroSocketAtEnd layout ((lane ⟨A.seam c.val p,usesLane c p⟩).1,(A.ends ⟨c.val,p⟩).2) =
      some (site c,port c p)

namespace OldOwnerMacroSockets

variable {A} {layout : CheckerboardMacroPlacement} {owners : Set C} {represented : Set Wire}
  (read : A.OldOwnerMacroSockets layout owners represented)

end OldOwnerMacroSockets
end SymPlGH.TwoSorted.NativeSeamPlacement
