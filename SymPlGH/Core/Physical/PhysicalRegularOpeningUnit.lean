module

public import SymPlGH.Core.Physical.PhysicalRegularOpeningMatrix

/-!
# The unit of the physical regular opening

Appending a COPY unit sums over its colour with the old tuple held
fixed. The adjoint of each supported duplication reads this unit as
the identity on its copy of the regular summand.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}

/-- Append an unnormalized COPY unit to a tuple. -/
def appendCopyUnitMatrix : Matrix (Fin (n + 2) → C) (Fin (n + 1) → C) ℂ :=
  fun y x => if Fin.init y = x then 1 else 0

local notation "J" => appendCopyUnitMatrix (C := C) (n := n)
local notation "D" => copyLastWireMatrix (C := C) (K := ℂ) (n := n)

/-- The last-wire merge applied to a COPY unit fixes each old tuple. -/
theorem copyLastWireMatrix_adjoint_appendUnit : Dᴴ * J = 1 := by
  have rev : Jᴴ * D = 1 := by
    ext x y
    rw [mul_copyLastWireMatrix, Matrix.conjTranspose_apply]
    by_cases same : y = x
    · subst y
      simp [appendCopyUnitMatrix]
    · simp [appendCopyUnitMatrix, same, Ne.symm same]
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose rev

/-- Operators on the old tuple commute past the appended unit when
placed on the corresponding prefix. -/
theorem localizeMatrix_appendCopyUnit (M : Matrix (Fin (n + 1) → C) (Fin (n + 1) → C) ℂ) :
    localizeMatrix Fin.castSuccEmb M * J = J * M := by
  ext y x
  have old : (J * M) y x = M (Fin.init y) x := by
    simp [Matrix.mul_apply, appendCopyUnitMatrix, ite_mul]
  rw [old, Matrix.mul_apply]
  calc
    _ = ∑ w : C × (Fin (n + 1) → C),
        localizeMatrix Fin.castSuccEmb M y (Fin.snoc w.2 w.1) * J (Fin.snoc w.2 w.1) x :=
      (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 2) => C)) _ _ (fun _ => rfl)).symm
    _ = ∑ c : C, ∑ x' : Fin (n + 1) → C,
        localizeMatrix Fin.castSuccEmb M y (Fin.snoc x' c) * J (Fin.snoc x' c) x :=
      Fintype.sum_prod_type _
    _ = _ := by
      simp only [appendCopyUnitMatrix, Fin.init_snoc, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, localizeMatrix_apply, equalOffPorts_castSucc_iff,
        Fin.snoc_last]
      have read (c : C) : Fin.snoc x c ∘ Fin.castSuccEmb = x := Fin.init_snoc _ _
      simp only [read, show y ∘ Fin.castSuccEmb = Fin.init y from rfl]
      simp

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "Uᵢ" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "J₊" => appendCopyUnitMatrix (C := C) (n := n + 1)
local notation "D₊" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)
local notation "f" => (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "ρ₁" => physicalExchangeRepresentation (n := n + 2) R square braid
local notation "τ" => Perm.viaEmbeddingHom f

/-- Every slot merge reads the appended unit as the regular projection. -/
theorem physicalRegularSlotCopy_adjoint_appendUnit (i : Fin (n + 2)) :
    (Uᵢ i)ᴴ * J₊ = O := by
  let σ := swap (Fin.last (n + 1)) i
  let A := ρ₀ σ
  let B := ρ₁ (τ σ)
  have adjA : Aᴴ = ρ₀ σ⁻¹ := physicalExchangeRepresentation_conjTranspose R square braid self σ
  have adjB : Bᴴ = ρ₁ (τ σ)⁻¹ := physicalExchangeRepresentation_conjTranspose R square braid self (τ σ)
  have move : Bᴴ * J₊ = J₊ * Aᴴ := by
    rw [adjB, adjA, ← map_inv τ,
      physicalExchangeRepresentation_viaEmbedding R square braid f (by intro j; rfl)]
    exact localizeMatrix_appendCopyUnit _
  have unitA : A * Aᴴ = 1 := by rw [adjA, ← map_mul, mul_inv_cancel, map_one]
  have adjO : Oᴴ = O := physicalDistinctTupleProjection_adjoint R square braid self fix natural
  change (B * (D₊ * O) * Aᴴ)ᴴ * J₊ = O
  calc
    _ = A * (O * (D₊ᴴ * (Bᴴ * J₊))) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, adjO, Matrix.mul_assoc]
    _ = A * O * Aᴴ := by
      rw [move, ← Matrix.mul_assoc D₊ᴴ, copyLastWireMatrix_adjoint_appendUnit, Matrix.one_mul,
        Matrix.mul_assoc]
    _ = O := by
      rw [physicalDistinctTupleProjection_commute R square braid self fix natural σ, Matrix.mul_assoc,
        unitA, Matrix.mul_one]

/-- Opening the COPY unit gives one copy of the identity on the
regular space in every slot. -/
theorem physicalRegularOpeningMatrix_unit_read
    (i : Fin (n + 2)) (y x : Fin (n + 2) → C) :
    (physicalRegularOpeningMatrix (n := n) R square braid self fix natural * J₊) (i, y) x = O y x := by
  change ((Uᵢ i)ᴴ * J₊) y x = O y x
  rw [physicalRegularSlotCopy_adjoint_appendUnit R square braid self fix natural i]

end SymPlGH.CopyPartition
