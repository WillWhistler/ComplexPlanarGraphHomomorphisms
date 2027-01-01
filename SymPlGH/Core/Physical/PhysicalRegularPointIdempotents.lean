module

public import SymPlGH.Core.Physical.PhysicalRegularSlotCopyProduct

/-!
# Regular slot idempotents from a code point

COPY and deletion of a normalized point transfer through the
physical slot maps. Its images multiply to zero at different
slots and sum to the supported regular unit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

local notation "H₁" => (Fin 1 → C)

/-- A normalized point of the one-wire COPY algebra. -/
structure OneWireCopyPoint (p : Matrix H₁ Unit ℂ) : Prop where
  copied : (oneWireCoproduct : Matrix (H₁ × H₁) H₁ ℂ) * p = (p ⊗ₖ p).submatrix id (fun _ => ((), ()))
  normalized : (physicalCableUnit (C := C) 1)ᴴ * p = 1

variable {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural

/-- Put the point at the chosen slot of the regular support. -/
def physicalRegularSlotPoint (p : Matrix H₁ Unit ℂ) (i : Fin q) : Matrix H Unit ℂ :=
  γ i * p

local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural

/-- The slot idempotent of a code point is supported by `P`. -/
theorem physicalRegularSlotPoint_supported (p : Matrix H₁ Unit ℂ) (i : Fin q) : P * z p i = z p i := by
  unfold physicalRegularSlotPoint
  rw [← Matrix.mul_assoc, physicalRegularSlotMap_supported]

include flip in
/-- The images of a normalized point resolve the regular unit. -/
theorem physicalRegularSlotPoint_sum (full : Fintype.card C = q)
    (p : Matrix H₁ Unit ℂ) (point : OneWireCopyPoint p) :
    (∑ i : Fin q, z p i) = η := by
  unfold physicalRegularSlotPoint
  rw [← Matrix.sum_mul, physicalRegularSlotMap_sum R square braid self fix natural flip full,
    Matrix.mul_assoc, point.normalized, Matrix.mul_one]

include flip in
/-- The point images are idempotent at equal slots and have
zero product at different slots. -/
theorem physicalRegularSlotPoint_product (full : Fintype.card C = q)
    (p : Matrix H₁ Unit ℂ) (point : OneWireCopyPoint p) (i j : Fin q) :
    m * (z p i ⊗ₖ z p j).submatrix id (fun _ => ((), ())) =
      if i = j then z p i else 0 := by
  unfold physicalRegularSlotPoint
  have together : (γ i * p) ⊗ₖ (γ j * p) = (γ i ⊗ₖ γ j) * (p ⊗ₖ p) :=
    Matrix.mul_kronecker_mul _ _ _ _
  have split := Matrix.submatrix_mul_equiv (γ i ⊗ₖ γ j) (p ⊗ₖ p)
    id (Equiv.refl (H₁ × H₁)) (fun (_ : Unit) => ((), ()))
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at split
  let D : Matrix (H₁ × H₁) H₁ ℂ := oneWireCoproduct
  let G : Matrix (H × H) (H₁ × H₁) ℂ := γ i ⊗ₖ γ j
  have copy : D * p = (p ⊗ₖ p).submatrix id (fun _ => ((), ())) := point.copied
  change (γ i * p) ⊗ₖ (γ j * p) = G * (p ⊗ₖ p) at together
  change G * (p ⊗ₖ p).submatrix id (fun _ => ((), ())) =
    (G * (p ⊗ₖ p)).submatrix id (fun _ => ((), ())) at split
  rw [together, ← split, ← copy, ← Matrix.mul_assoc G, ← Matrix.mul_assoc m]
  have diagonal : (m * G) * D = if i = j then γ i else 0 :=
    physicalRegularSlotMap_copyProduct R square braid self fix natural flip full i j
  rw [← Matrix.mul_assoc m G D, diagonal]
  by_cases eq : i = j <;> simp [eq]

end SymPlGH.CopyPartition
