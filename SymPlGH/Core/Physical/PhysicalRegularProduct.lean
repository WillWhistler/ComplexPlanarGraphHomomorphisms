module

public import SymPlGH.Core.Finite.FiniteCopyCablePermutation
public import SymPlGH.Core.Physical.PhysicalDistinctTupleTrace

/-!
# The product of a physical regular summand

Copy every wire of a cable and group the two copies with coherent
exchange. The adjoint multiplies the two cable blocks. Projecting
this product to the distinct-tuple summand gives the regular product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
private theorem interleavedCableCopyRow_injective (q : ℕ) :
    Function.Injective (Core.interleavedCableCopyRow (D := C) q) := by
  intro x y copies
  have read := congrArg (fun z => z ∘ Core.cableCopyOutputShuffle q) copies
  rw [Core.interleavedCableCopyRow_comp_shuffle, Core.interleavedCableCopyRow_comp_shuffle] at read
  funext i
  simpa only [Fin.append_left] using congrFun read (i.castAdd q)

/-- Independent COPY on each wire with adjacent outputs for each copy. -/
def interleavedCableCopy (q : ℕ) :
    Matrix (Fin (q + q) → C) (Fin q → C) ℂ :=
  (1 : Matrix (Fin (q + q) → C) (Fin (q + q) → C) ℂ).submatrix id
    (Core.interleavedCableCopyRow q)

omit [Fintype C] in
/-- The interleaved cable copy has entry one at the copied row of `x` and zero elsewhere. -/
theorem interleavedCableCopy_apply (q : ℕ) (y : Fin (q + q) → C) (x : Fin q → C) :
    interleavedCableCopy q y x = if y = Core.interleavedCableCopyRow q x then 1 else 0 := by
  rw [interleavedCableCopy, Matrix.submatrix_apply, id_eq, Matrix.one_apply]

/-- Independent COPY is isometric before grouping its output. -/
theorem interleavedCableCopy_adjoint_mul (q : ℕ) :
    (interleavedCableCopy (C := C) q)ᴴ * interleavedCableCopy (C := C) q = 1 := by
  unfold interleavedCableCopy
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  let e := Core.interleavedCableCopyRow (D := C) q
  let B := (1 : Matrix (Fin (q + q) → C) (Fin (q + q) → C) ℂ)
  have compose := Matrix.submatrix_mul_equiv B B e (Equiv.refl (Fin (q + q) → C)) e
  simp only [Equiv.coe_refl, B, Matrix.one_mul] at compose
  rw [compose]
  ext x y
  have injective : Function.Injective e := interleavedCableCopyRow_injective q
  simp only [Matrix.submatrix_apply, Matrix.one_apply, injective.eq_iff]

variable {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R)

local notation "q" => n + 2
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "ρ" => physicalExchangeRepresentation (n := (n + 2) + (n + 1)) R square braid
local notation "σ" => Equiv.symm (Core.cableCopyOutputShuffle (n + 2))

/-- The cable coproduct on consecutively numbered ports, with the
two copies grouped by coherent exchange. -/
def groupedPhysicalCableCopy : Matrix W H ℂ :=
  (ρ σ) * interleavedCableCopy q

/-- The cable coproduct in two-block coordinates. -/
def physicalCableCopy : Matrix (H × H) H ℂ :=
  (groupedPhysicalCableCopy R square braid).submatrix (Fin.appendEquiv q q) id

variable (self : Rᴴ = R)

include self in
/-- Grouping the output of COPY by a unitary exchange preserves
its isometry identity. -/
theorem physicalCableCopy_adjoint_mul :
    (physicalCableCopy (n := n) R square braid)ᴴ * physicalCableCopy (n := n) R square braid = (1 : Matrix H H ℂ) := by
  let A : Matrix W W ℂ := ρ σ
  have adj : Aᴴ = ρ σ⁻¹ := physicalExchangeRepresentation_conjTranspose R square braid self σ
  have unitary : Aᴴ * A = 1 := by rw [adj, ← map_mul, inv_mul_cancel, map_one]
  let D : Matrix W H ℂ := interleavedCableCopy q
  let F : Matrix W H ℂ := A * D
  let e : H × H ≃ W := Fin.appendEquiv q q
  change (F.submatrix e id)ᴴ * (F.submatrix e id) = 1
  rw [Matrix.conjTranspose_submatrix F e id, Matrix.submatrix_mul_equiv Fᴴ F id e id,
    Matrix.submatrix_id_id]
  calc
    _ = Dᴴ * ((Aᴴ * A) * D) := by
      simp only [F, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [unitary, Matrix.one_mul]; exact interleavedCableCopy_adjoint_mul q

variable (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

/-- The regular product in the ambient matrix coordinates. Its
value is supported on the distinct-tuple projection. -/
def physicalRegularProduct : Matrix H (H × H) ℂ :=
  O * (physicalCableCopy R square braid)ᴴ

/-- The regular unit in the ambient coordinates is the product
of the one-wire units projected to the distinct-tuple summand. -/
def physicalRegularProductUnit : Matrix H Unit ℂ := O * Matrix.of (fun (_ : H) (_ : Unit) => (1 : ℂ))

local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural

end SymPlGH.CopyPartition
