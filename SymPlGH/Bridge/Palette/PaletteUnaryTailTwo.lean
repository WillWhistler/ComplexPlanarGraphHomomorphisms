module

public import SymPlGH.Bridge.Palette.PaletteUnaryTail

/-!
# Repeated planar unary collars retaining two ports

Closing a suffix of unary ports leaves the first two ordered boundary
ports. The certificate is an actual outer-plane palette gadget at
every step, and every unary probe must be a genuine opposite-colour
palette resource.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The first two ports of a boundary with `n` further ports. -/
def twoPortPrefix (n : ℕ) (j : Fin 2) : Fin (n + 2) :=
  ⟨j.val, by omega⟩

/-- The physical position of the `j`th port in the suffix after the
first two boundary ports. -/
def twoPortSuffix (n : ℕ) (j : Fin n) : Fin (n + 2) :=
  ⟨j.val + 2, by omega⟩

/-- Assemble two retained colours and the colours on all suffix
ports in their physical order. -/
def twoPortFill (n : ℕ)
    (boundary : Fin 2 → Domain d)
    (internal : Fin n → Domain d) :
    Fin (n + 2) → Domain d := fun port =>
  if h : port.val < 2 then boundary ⟨port.val, h⟩
  else internal ⟨port.val - 2, by omega⟩

/-- The fill takes the boundary values on the prefix ports. -/
@[simp] theorem twoPortFill_prefix (n : ℕ)
    (boundary : Fin 2 → Domain d)
    (internal : Fin n → Domain d)
    (j : Fin 2) :
    twoPortFill n boundary internal (twoPortPrefix n j) =
      boundary j := by
  simp [twoPortFill, twoPortPrefix, j.isLt]

/-- The fill takes the internal values on the suffix ports. -/
@[simp] theorem twoPortFill_suffix (n : ℕ)
    (boundary : Fin 2 → Domain d)
    (internal : Fin n → Domain d)
    (j : Fin n) :
    twoPortFill n boundary internal (twoPortSuffix n j) =
      internal j := by
  have hnot : ¬ j.val + 2 < 2 := by omega
  simp [twoPortFill, twoPortSuffix, hnot]

end SymPlGH.Bridge
