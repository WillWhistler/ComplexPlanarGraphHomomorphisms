module

public import SymPlGH.Core.Physical.PhysicalCableUnitUngrouping
public import SymPlGH.Core.InterleavedCopyLocality
public import SymPlGH.Core.SupportedFrobeniusProduct

/-!
# Unit equations of coherent cable multiplication

On inputs padded by units, ungrouping leaves just the selected
live coordinates. Interleaved merge then reads these coordinates
from the copied word. This proves both unit equations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The entry at `(x, j)` of the adjoint of the interleaved cable copy times `M` is the entry of
    `M` at the interleaved copy row of `x` and column `j`. -/
theorem interleavedCableCopy_adjoint_mul_apply {q : ℕ} {U : Type*}
    (M : Matrix (Fin (q + q) → C) U ℂ) (x : Fin q → C) (j : U) :
    ((interleavedCableCopy (C := C) q)ᴴ * M) x j = M (Core.interleavedCableCopyRow q x) j := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, interleavedCableCopy_apply, apply_ite, ite_mul]

omit [Fintype C] [DecidableEq C] in
private theorem copiedRow_comp_groupedBlock (q : ℕ) (x : Fin q → C) (right : Bool) :
    Core.interleavedCableCopyRow q x ∘
      ((groupedCableBlockEmbedding q right).trans (Core.cableCopyOutputShuffle q).toEmbedding) = x := by
  change (Core.interleavedCableCopyRow q x ∘ Core.cableCopyOutputShuffle q) ∘ groupedCableBlockEmbedding q right = x
  rw [Core.interleavedCableCopyRow_comp_shuffle]
  funext i
  cases right
  · exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ _

/-- Unit of a cable, in numbered coordinates. -/
def physicalCableUnit (q : ℕ) : Matrix (Fin q → C) Unit ℂ :=
  Matrix.of (fun _ _ => 1)

omit [Fintype C] in
private theorem copyUnitPad_groupedBlock {q : ℕ} (right : Bool) :
    (copyUnitPad (C := C) (groupedCableBlockEmbedding q right)).submatrix (Fin.appendEquiv q q) id =
      if right then insertLeftUnit (physicalCableUnit (C := C) q)
      else insertRightUnit (physicalCableUnit (C := C) q) := by
  ext y x
  rcases y with ⟨a, b⟩
  cases right
  · change copyUnitPad (groupedCableBlockEmbedding q false) (Fin.append a b) x =
      insertRightUnit (physicalCableUnit (C := C) q) (a, b) x
    have selected : Fin.append a b ∘ groupedCableBlockEmbedding q false = a := by
      funext j
      exact Fin.append_left a b j
    rw [copyUnitPad_apply, selected]
    simp [insertRightUnit, physicalCableUnit, Matrix.one_apply]
  · change copyUnitPad (groupedCableBlockEmbedding q true) (Fin.append a b) x =
      insertLeftUnit (physicalCableUnit (C := C) q) (a, b) x
    have selected : Fin.append a b ∘ groupedCableBlockEmbedding q true = b := by
      funext j
      exact Fin.append_right a b j
    rw [copyUnitPad_apply, selected]
    simp [insertLeftUnit, physicalCableUnit, Matrix.one_apply]

variable {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (flip : SatisfiesCopyUnitFlip R)

local notation "q" => n + 2
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "ρ" => physicalExchangeRepresentation R square braid
local notation "σ" => Core.cableCopyOutputShuffle (n + 2)
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "η" => physicalCableUnit (C := C) (n + 2)

include self in
/-- The adjoint of the grouped physical cable copy is the adjoint of the interleaved cable copy
    times `ρ σ`. -/
theorem groupedPhysicalCableCopy_adjoint :
    (groupedPhysicalCableCopy (n := n) R square braid)ᴴ =
      (interleavedCableCopy q)ᴴ * ρ σ := by
  let A : Matrix W W ℂ := ρ (Equiv.symm σ)
  let B : Matrix W H ℂ := interleavedCableCopy q
  have adj : Aᴴ = (show Matrix W W ℂ from ρ σ) :=
    physicalExchangeRepresentation_conjTranspose R square braid self (Equiv.symm σ)
  change (A * B)ᴴ = Bᴴ * (show Matrix W W ℂ from ρ σ)
  rw [Matrix.conjTranspose_mul A B, adj]

include flip self in
private theorem physicalCableCopy_adjoint_unit (right : Bool) :
    Dᴴ * (if right then insertLeftUnit η else insertRightUnit η) = (1 : Matrix H H ℂ) := by
  let e : H × H ≃ W := Fin.appendEquiv q q
  let f := groupedCableBlockEmbedding q right
  rw [← copyUnitPad_groupedBlock right]
  change ((groupedPhysicalCableCopy R square braid).submatrix e id)ᴴ *
    (copyUnitPad f).submatrix e id = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  let L : Matrix H W ℂ := (interleavedCableCopy q)ᴴ
  let A : Matrix W W ℂ := ρ σ
  let B : Matrix W H ℂ := copyUnitPad f
  let P : Matrix W H ℂ := copyUnitPad (f.trans (Equiv.toEmbedding σ))
  have slide : A * B = P :=
    physicalCableUngrouping_singleBlockPad R square braid flip (n + 1) right
  calc
    _ = (L * A) * B := congrArg (fun M : Matrix H W ℂ => M * B)
      (groupedPhysicalCableCopy_adjoint R square braid self)
    _ = L * (A * B) := Matrix.mul_assoc L A B
    _ = L * P := congrArg (fun M : Matrix W H ℂ => L * M) slide
    _ = _ := by
      ext x y
      dsimp only [L, P]
      rw [interleavedCableCopy_adjoint_mul_apply, copyUnitPad_apply,
        copiedRow_comp_groupedBlock, Matrix.one_apply]
      by_cases equal : x = y <;> simp [equal]

include flip self in
/-- Merge returns a live block when the first block supplies the unit. -/
theorem physicalCableCopy_left_unit :
    Dᴴ * insertLeftUnit η = (1 : Matrix H H ℂ) :=
  physicalCableCopy_adjoint_unit R square braid self flip true

include flip self in
/-- Merge returns a live block when the second block supplies the unit. -/
theorem physicalCableCopy_right_unit :
    Dᴴ * insertRightUnit η = (1 : Matrix H H ℂ) :=
  physicalCableCopy_adjoint_unit R square braid self flip false

end SymPlGH.CopyPartition
