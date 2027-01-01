module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPoweredWeightedCopyWire
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerFixedCopies
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeFixedCopyMenu

/-!
# Fixed-copy source for the powered weighted wire

The literal bounded-copy palette has the equality corolla of degree
`2 + k` required by the two-retained-port weighted-wire theorem for
every cube-menu power `k < 3`. The copy table and port order are
checked directly against the palette label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {F : Type} [Field F]

/-- The copy row of degree `2 + power` is one of the five literal
bounded-copy rows. -/
def caiFuPoweredWireCopyIndex (power : Fin 3) : Fin 5 :=
  ⟨power.val + 1, by have := power.isLt; omega⟩

/-- The powered wire copy label carries the corresponding copy signature. -/
theorem caiFuPoweredWireCopyLabel_get
    (right : List (Statement.Signature F 2))
    (power : Fin 3) :
    (caiFuBoundedCopyPalette right 4).left.get
        (caiFuFivePowerCopyLabel right
          (caiFuPoweredWireCopyIndex power)) =
      caiFuCopySignature (F := F) (2 + power.val) := by
  rw [caiFuFivePowerCopyLabel_get]
  congr 1
  simp [caiFuPoweredWireCopyIndex]
  omega

/-- Literal one-vertex left equality corolla with two retained
ports and `power` cap ports. -/
def caiFuPoweredWireCopyBoundary
    (right : List (Statement.Signature F 2))
    (power : Fin 3) :
    PaletteFormalBoundary
      (caiFuBoundedCopyPalette right 4)
      (fun _ : Fin (2 + power.val) => true) := by
  let label := caiFuFivePowerCopyLabel right
    (caiFuPoweredWireCopyIndex power)
  have harity :
      ((caiFuBoundedCopyPalette right 4).left.get label).arity =
        2 + power.val := by
    rw [caiFuPoweredWireCopyLabel_get]
    rfl
  exact PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    (caiFuBoundedCopyPalette right 4)
    false label (2 + power.val) harity

/-- The fixed corolla supplies precisely the two-retained-port
copy law, including the zero-cap case. -/
theorem caiFuPoweredWireCopyBoundary_table
    (right : List (Statement.Signature F 2))
    (power : Fin 3)
    (boundary : Fin 2 → Fin 2)
    (internal : Fin power.val → Fin 2) :
    (caiFuPoweredWireCopyBoundary right power).sourceValue
        (Fin.append boundary internal) =
      if boundary 0 = boundary 1 ∧
        internal = (fun _ => boundary 0) then 1 else 0 := by
  let label := caiFuFivePowerCopyLabel right
    (caiFuPoweredWireCopyIndex power)
  have hget := caiFuPoweredWireCopyLabel_get
    (F := F) right power
  have h := caiFuCorollaPoint_of_get
    (caiFuBoundedCopyPalette right 4) label
    (caiFuCopySignature (F := F) (2 + power.val))
    hget (2 + power.val) rfl
    (Fin.append boundary internal)
    (if boundary 0 = boundary 1 ∧
      internal = (fun _ => boundary 0) then 1 else 0)
    (caiFuCopySignature_append_two_table
      (F := F) power.val boundary internal)
  simpa only [caiFuPoweredWireCopyBoundary] using h

end SymPlGH.Bridge
