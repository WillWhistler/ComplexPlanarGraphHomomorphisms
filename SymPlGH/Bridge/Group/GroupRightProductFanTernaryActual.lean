module

public import SymPlGH.Bridge.Group.GroupRightProductFanIdentityPinLast

/-!
# Ternary group product fan from the named higher-arity core

Repeatedly cap the last port of the named right-shore product fan by
the named left-shore identity pin. Every intermediate diagram is an
actual planar palette boundary, and every table remains the unit-weight
clockwise group-product condition. The recursion performs one physical
pin closure for each excess port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G : Type} [Group G]
variable {F : Type} [Field F] {d : ℕ}

/-- A physical right-shore fan with the exact ordered group-product
table at a specified arity. -/
structure ActualRightGroupProductFan
    (palette : Palette F d) (basis : G ≃ Domain d)
    (arity : ℕ) where
  boundary : PaletteFormalBoundary palette
    (fun _ : Fin arity => false)
  table : ∀ assignment,
    boundary.sourceValue assignment =
      groupRightProductFanTable basis arity assignment

namespace ActualRightGroupProductFan

/-- One identity pin reduces the physical fan arity by one. -/
def capLast
    (palette : Palette F d) (basis : G ≃ Domain d)
    (k : ℕ)
    (fan : ActualRightGroupProductFan palette basis (k + 2))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (hpin : ∀ assignment : Fin 1 → Domain d,
      pin.sourceValue assignment =
        if assignment = (fun _ => basis 1) then 1 else 0) :
    ActualRightGroupProductFan palette basis (k + 1) where
  boundary := rightFanPinLast palette k fan.boundary pin
  table := by
    intro assignment
    exact rightFanPinLast_groupProductTable palette basis k
      fan.boundary pin fan.table hpin assignment

end ActualRightGroupProductFan

end SymPlGH.Bridge
