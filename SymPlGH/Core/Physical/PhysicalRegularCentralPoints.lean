module

public import SymPlGH.Core.Physical.PhysicalRegularPointIdempotents
public import SymPlGH.Core.RegularProductBraidedCommutativity

/-!
# Centrality from point passage

Inserting a slot point on either side of the regular product
gives the same operator. This uses naturality of the slot map,
transparency of the code point, and absorption of the physical
block exchange by multiplication.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {H : Type*} [Fintype H] [DecidableEq H]

local notation "I" => (1 : Matrix H H ℂ)

/-- The passage across the empty cable, with scalar legs retained
as factors of the indexing sets. -/
def unitCarrierPassage : Matrix (H × Unit) (Unit × H) ℂ :=
  Matrix.submatrix I Prod.fst Prod.snd

private theorem point_passage_insert
    (T : Matrix (H × H) (H × H) ℂ) (p : Matrix H Unit ℂ)
    (passes : MatrixPassNatural unitCarrierPassage T p) :
    T * insertLeftUnit p = insertRightUnit p := by
  let l : H ≃ Unit × H := (Equiv.uniqueProd H Unit).symm
  let r : H ≃ H × Unit := (Equiv.prodUnique H Unit).symm
  let Z := p ⊗ₖ I
  let Z' := I ⊗ₖ p
  let V : Matrix (H × Unit) (Unit × H) ℂ := unitCarrierPassage
  change T * Z = Z' * V at passes
  have source := Matrix.submatrix_mul_equiv T Z id (Equiv.refl (H × H)) l
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at source
  have target := Matrix.submatrix_mul_equiv Z' V id r l
  have unit : V.submatrix r l = I := rfl
  rw [unit, Matrix.mul_one] at target
  have read := congrArg (fun A : Matrix (H × H) (Unit × H) ℂ => A.submatrix id l) passes
  rw [← source, ← target] at read
  exact read

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "H₁" => (Fin 1 → C)
local notation "T" => physicalCableBlockExchange (n := n) R square braid
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural

/-- A transparent code point gives a central regular slot point
when the slot map intertwines the supplied code passage with
the physical exchange of the full cables. -/
theorem physicalRegularSlotPoint_central
    (codePassage : Matrix (H × H₁) (H₁ × H) ℂ)
    (p : Matrix H₁ Unit ℂ) (transparent : MatrixPassNatural unitCarrierPassage codePassage p)
    (i : Fin q) (slotNatural : MatrixPassNatural codePassage T (γ i)) :
    m * insertLeftUnit (z p i) = m * insertRightUnit (z p i) := by
  have through : MatrixPassNatural unitCarrierPassage T (z p i) := slotNatural.mul transparent
  have insert := point_passage_insert T (z p i) through
  let D := physicalCableCopy (n := n) R square braid
  let P : Matrix H H ℂ := Subtype.val (physicalDistinctTupleProjection R square braid self fix natural)
  have fixed : Dᴴ * T = Dᴴ := by
    simpa only [Matrix.conjTranspose_mul, physicalCableBlockExchange_adjoint R square braid self]
      using congrArg Matrix.conjTranspose (physicalCableBlockExchange_copy (n := n) R square braid fix)
  have absorb : m * T = m := by
    change (P * Dᴴ) * T = P * Dᴴ
    rw [Matrix.mul_assoc, fixed]
  rw [← insert, ← Matrix.mul_assoc m, absorb]

end SymPlGH.CopyPartition
