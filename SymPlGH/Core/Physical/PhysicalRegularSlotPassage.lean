module

public import SymPlGH.Core.Physical.PhysicalCableCopyOrderedPassage

/-!
# Unit and slot naturality in the regular opening

Products of the COPY units stay natural under the ordered cable
passage. Inserting them in every unselected slot, moving the
selected slot to its place and projecting gives a natural map
to the regular summand.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical

variable {C : Type*}

/-- Insert one unit in every port of a cable. -/
def cableUnitMatrix (n : ℕ) : Matrix (Fin n → C) (Fin 0 → C) ℂ :=
  Matrix.of (fun _ _ => 1)

/-- Juxtaposing two cable unit matrices gives the cable unit matrix of the total width. -/
theorem cableUnitMatrix_horizontal (a b : ℕ) :
    horizontalCableMatrix (cableUnitMatrix (C := C) a) (cableUnitMatrix b) = cableUnitMatrix (a + b) := by
  ext x y
  obtain ⟨⟨x₀, x₁⟩, rfl⟩ := (Fin.appendEquiv a b).surjective x
  obtain ⟨⟨y₀, y₁⟩, rfl⟩ := (Fin.appendEquiv 0 0).surjective y
  change horizontalCableMatrix (cableUnitMatrix a) (cableUnitMatrix b)
      (Fin.append x₀ x₁) (Fin.append y₀ y₁) = _
  rw [horizontalCableMatrix_append_apply]
  change (1 : ℂ) * 1 = 1
  exact one_mul _

variable {Y : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]

/-- The one-wire unit law extends to the product of COPY units. -/
theorem cableUnitMatrix_orderedPassNatural
    (pass : Matrix (Y × C) (C × Y) ℂ)
    (unit : MatrixPassNatural (orderedCablePassage pass 0) (orderedCablePassage pass 1)
      (cableUnitMatrix (C := C) 1)) (n : ℕ) :
    MatrixPassNatural (orderedCablePassage pass 0) (orderedCablePassage pass n)
      (cableUnitMatrix (C := C) n) := by
  induction n with
  | zero =>
    have zero : cableUnitMatrix (C := C) 0 = 1 := by
      ext x y
      have h : x = y := funext fun i => Fin.elim0 i
      rw [Matrix.one_apply, ite_eq_left h]
      rfl
    rw [zero]
    exact MatrixPassNatural.one _
  | succ n ih =>
    have step := MatrixPassNatural.horizontalCableMatrix pass ih unit
    rwa [cableUnitMatrix_horizontal] at step

variable {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "H₁" => (Fin 1 → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "ρ" => physicalExchangeRepresentation (n := n + 1) R square braid

/-- The slot map inserts the code wire into the chosen position
and units at the other positions, then applies the regular
projection. -/
def physicalRegularSlotMap (i : Fin q) : Matrix H H₁ ℂ :=
  P * (ρ (swap (Fin.last (n + 1)) i) * horizontalCableMatrix (cableUnitMatrix (n + 1)) (1 : Matrix H₁ H₁ ℂ))

/-- The regular unit is natural as a map from the empty cable. -/
theorem physicalRegularProductUnit_orderedPassNatural
    (pass : Matrix (Y × C) (C × Y) ℂ)
    (unit : MatrixPassNatural (orderedCablePassage pass 0) (orderedCablePassage pass 1)
      (cableUnitMatrix (C := C) 1))
    (support : MatrixPassNatural (orderedCablePassage pass q) (orderedCablePassage pass q) P) :
    MatrixPassNatural (orderedCablePassage pass 0) (orderedCablePassage pass q)
      ((physicalRegularProductUnit (n := n) R square braid self fix natural).submatrix id fun (_ : Fin 0 → C) => ()) := by
  have read : (physicalRegularProductUnit (n := n) R square braid self fix natural).submatrix id
      (fun (_ : Fin 0 → C) => ()) = P * cableUnitMatrix q := by
    ext i j
    rfl
  rw [read]
  exact MatrixPassNatural.mul support (cableUnitMatrix_orderedPassNatural pass unit q)

/-- Naturality of the placed exchanges and the one-wire unit
gives naturality of the physical regular slot map. -/
theorem physicalRegularSlotMap_orderedPassNatural
    (pass : Matrix (Y × C) (C × Y) ℂ)
    (unit : MatrixPassNatural (orderedCablePassage pass 0) (orderedCablePassage pass 1)
      (cableUnitMatrix (C := C) 1))
    (exchange : ∀ i : Fin (n + 1),
      MatrixPassNatural (orderedCablePassage pass q) (orderedCablePassage pass q) (placedExchange R i))
    (support : MatrixPassNatural (orderedCablePassage pass q) (orderedCablePassage pass q) P) (i : Fin q) :
    MatrixPassNatural (orderedCablePassage pass 1) (orderedCablePassage pass q)
      (physicalRegularSlotMap R square braid self fix natural i) := by
  have prefixNatural := cableUnitMatrix_orderedPassNatural pass unit (n + 1)
  have lastNatural := MatrixPassNatural.one (U := H₁) (orderedCablePassage pass 1)
  have move := physicalExchangeRepresentation_passNatural R square braid
    (orderedCablePassage pass q) exchange (swap (Fin.last (n + 1)) i)
  exact support.mul (move.mul (MatrixPassNatural.horizontalCableMatrix pass prefixNatural lastNatural))

/-- The regular slot map lands in the regular support. -/
theorem physicalRegularSlotMap_supported (i : Fin q) :
    P * physicalRegularSlotMap R square braid self fix natural i =
      physicalRegularSlotMap R square braid self fix natural i := by
  have squareP : P * P = P := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  unfold physicalRegularSlotMap
  rw [← Matrix.mul_assoc P P, squareP]

end SymPlGH.CopyPartition
