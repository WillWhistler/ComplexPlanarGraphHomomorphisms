module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityMaskTransfer
public import SymPlGH.Bridge.Palette.PaletteAdjacentContextOpeningFirst
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformEQcRawSource

/-!
# Ordered raw incidence insertion of one right unary pin

The selected left `EQᶜ` row gains one fresh final port. Its old
ports remain in their order, as do all right rows. A new singleton
right row carries the pin. This file fixes edge IDs and the exact
assignment equivalence before the numerical and planar proofs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The appended physical edge has the unique final identifier. -/
def caiFuSinglePinFreshEdge (base : RawCode) :
    Fin (base.edgeCount + 1) := Fin.last base.edgeCount

/-- An old row with its original ordered ports. The selected left
row appends the fresh pin edge at its final corner. -/
def caiFuSinglePinLeftRow
    (base : RawCode) (selected row : Fin base.left.length) :
    Row (base.edgeCount + 1) :=
  let old := base.left.get row
  { label := old.label
    ports := old.ports.map (Fin.castAdd 1) ++
      if row = selected then [caiFuSinglePinFreshEdge base] else [] }

/-- Add one right unary pin at a chosen nonempty left row. The
incidence edge `base.edgeCount` is fresh. Planarity is established
separately by pendant-edge surgery at the selected row's last dart. -/
def caiFuSinglePinRawCode
    (base : RawCode) (selected : Fin base.left.length)
    (pinLabel : ℕ) : RawCode where
  edgeCount := base.edgeCount + 1
  left := List.ofFn (caiFuSinglePinLeftRow base selected)
  right := base.right.map (Row.mapEdges (Fin.castAdd 1)) ++
    [{ label := pinLabel,
       ports := [caiFuSinglePinFreshEdge base] }]

/-- The single pin code adds one edge. -/
@[simp] theorem caiFuSinglePinRawCode_edgeCount
    (base : RawCode) (selected : Fin base.left.length)
    (pinLabel : ℕ) :
    (caiFuSinglePinRawCode base selected pinLabel).edgeCount =
      base.edgeCount + 1 := rfl

/-- Inserting a single right unary pin keeps the number of left rows. -/
@[simp] theorem caiFuSinglePinRawCode_left_length
    (base : RawCode) (selected : Fin base.left.length)
    (pinLabel : ℕ) :
    (caiFuSinglePinRawCode base selected pinLabel).left.length =
      base.left.length := by
  simp [caiFuSinglePinRawCode]

/-- The single pin code adds one right row. -/
@[simp] theorem caiFuSinglePinRawCode_right_length
    (base : RawCode) (selected : Fin base.left.length)
    (pinLabel : ℕ) :
    (caiFuSinglePinRawCode base selected pinLabel).right.length =
      base.right.length + 1 := by
  simp [caiFuSinglePinRawCode]

/-- Full assignments split bijectively into old edge labels and the
one new pin label, including the zero-edge source case. -/
def caiFuSinglePinAssignmentEquiv (base : RawCode) :
    ((Fin base.edgeCount → Fin 2) × (Fin 1 → Fin 2)) ≃
      (Fin (base.edgeCount + 1) → Fin 2) :=
  Fin.appendEquiv base.edgeCount 1

/-- The single pin assignment equivalence appends the pin value to the old assignment. -/
@[simp] theorem caiFuSinglePinAssignmentEquiv_apply
    (base : RawCode) (old : Fin base.edgeCount → Fin 2)
    (pin : Fin 1 → Fin 2) :
    caiFuSinglePinAssignmentEquiv base (old, pin) =
      Fin.append old pin := rfl

/-- The single-pin assignment equivalence keeps the old edges. -/
@[simp] theorem caiFuSinglePinAssignmentEquiv_old
    (base : RawCode) (old : Fin base.edgeCount → Fin 2)
    (pin : Fin 1 → Fin 2) (edge : Fin base.edgeCount) :
    caiFuSinglePinAssignmentEquiv base (old, pin)
      (Fin.castAdd 1 edge) = old edge := by
  simp [caiFuSinglePinAssignmentEquiv]

/-- The single-pin assignment takes the pin value at the fresh edge. -/
@[simp] theorem caiFuSinglePinAssignmentEquiv_fresh
    (base : RawCode) (old : Fin base.edgeCount → Fin 2)
    (pin : Fin 1 → Fin 2) :
    caiFuSinglePinAssignmentEquiv base (old, pin)
      (caiFuSinglePinFreshEdge base) = pin 0 := by
  change Fin.append old pin (Fin.last base.edgeCount) = pin 0
  have hlast : (Fin.last base.edgeCount : Fin (base.edgeCount + 1)) =
      Fin.natAdd base.edgeCount (0 : Fin 1) := Fin.ext rfl
  rw [hlast, Fin.append_right]

end SymPlGH.Bridge
