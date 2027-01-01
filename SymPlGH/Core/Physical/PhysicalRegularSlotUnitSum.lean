module

public import SymPlGH.Core.Physical.PhysicalRegularSlotMultiplication
public import SymPlGH.Core.Physical.PhysicalRegularFrobenius
public import SymPlGH.Core.Physical.PhysicalRegularOpeningUnit

/-!
# The sum of the regular slot maps

The slot COPY ranges exhaust the full regular extension. The
adjoints of those COPYs therefore sum to the supported counit
on the extra wire. Evaluating at the base unit gives the sum of
the slot maps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

private theorem slotProduct_insertBaseUnit {H D : Type*}
    [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    (m : Matrix H (H × H) ℂ) (P : Matrix H H ℂ) (η : Matrix H Unit ℂ) (γ : Matrix H D ℂ)
    (unit : m * insertLeftUnit η = P) (support : P * γ = γ) :
    (m * ((1 : Matrix H H ℂ) ⊗ₖ γ)) *
      (η ⊗ₖ (1 : Matrix D D ℂ)).submatrix id (fun d => ((), d)) = γ := by
  let I : Matrix H H ℂ := 1
  let J : Matrix D D ℂ := 1
  let f (d : D) : Unit × D := ((), d)
  have compose := Matrix.submatrix_mul_equiv (I ⊗ₖ γ) (η ⊗ₖ J) id (Equiv.refl (H × D)) f
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul,
    show I * η = η from Matrix.one_mul _, show γ * J = γ from Matrix.mul_one _] at compose
  have entry : (η ⊗ₖ γ).submatrix id f = insertLeftUnit η * γ := by
    ext ⟨x, y⟩ d
    change η x () * γ y d =
      ∑ i : H, (η x () * (1 : Matrix H H ℂ) y i) * γ i d
    rw [Finset.sum_eq_single y]
    · simp
    · intro i _ off
      simp [Ne.symm off]
    · simp
  change (m * (I ⊗ₖ γ)) * (η ⊗ₖ J).submatrix id f = _
  rw [Matrix.mul_assoc, compose, entry, ← Matrix.mul_assoc, unit, support]

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin (n + 3) → C)
local notation "H₁" => (Fin 1 → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "I₁" => (1 : Matrix H₁ H₁ ℂ)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "O₊" => regularExtendedBaseProjection (n := n) R square braid self fix natural
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "β" => physicalRegularSlotMultiplication (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "J₊" => appendCopyUnitMatrix (C := C) (n := n + 1)
local notation "u" => physicalCableUnit (C := C) 1
local notation "v" => (Fin.appendEquiv (n + 2) 1 : H × H₁ ≃ W)

/-- The supported slot merges together apply the extra-wire
counit on the fully supported source. -/
theorem physicalRegularSlotCopy_adjoint_sum (full : Fintype.card C = n + 2) :
    (∑ i : Fin (n + 2), (U i)ᴴ) = J₊ᴴ * O₊ := by
  have cover : (∑ i : Fin (n + 2), U i * (U i)ᴴ) = O₊ := by
    have read := (physicalRegularOpeningMatrix_projections R square braid self fix natural full).1
    rw [physicalRegularOpeningMatrix, regularSlotOpeningMatrix_adjoint_mul] at read
    exact read
  have adj : Oᴴ = O := physicalDistinctTupleProjection_adjoint R square braid self fix natural
  have fact (i : Fin (n + 2)) : J₊ᴴ * U i = O := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, adj] using
      congrArg Matrix.conjTranspose (physicalRegularSlotCopy_adjoint_appendUnit R square braid self fix natural i)
  have keep (i : Fin (n + 2)) : O * (U i)ᴴ = (U i)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, adj] using
      congrArg Matrix.conjTranspose (physicalRegularSlotCopy_projections R square braid self fix natural i).2.1
  rw [← cover, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mul_assoc, fact, keep]

omit [Fintype C] in
private theorem appendCopyUnit_twoBlocks :
    J₊.submatrix v id = (I ⊗ₖ u).submatrix id (fun x : H => (x, ())) := by
  ext ⟨x, w⟩ y
  change (if Fin.init (Fin.append x w) = y then (1 : ℂ) else 0) = I x y * u w ()
  have init : Fin.init (Fin.append x w) = x := by
    funext i
    exact Fin.append_left _ _ _
  rw [init, Matrix.one_apply]
  change (if x = y then (1 : ℂ) else 0) = (if x = y then 1 else 0) * 1
  simp only [mul_one]

/-- Insert the supported base unit before one live code wire. -/
def physicalRegularBaseUnitInput : Matrix W H₁ ℂ :=
  (η ⊗ₖ I₁).submatrix (Equiv.symm v) (fun x => ((), x))

local notation "K" => physicalRegularBaseUnitInput (n := n) R square braid self fix natural

include flip in
/-- Applying a physical slot merge after inserting the regular
unit is the slot map into the base. -/
theorem physicalRegularSlotMap_fromChart (i : Fin (n + 2)) :
    (U i)ᴴ * K = γ i := by
  rw [← physicalRegularSlotMultiplication_eq_copy R square braid self fix natural flip i]
  change (m * (I ⊗ₖ γ i)).submatrix id (Equiv.symm v) *
    (η ⊗ₖ I₁).submatrix (Equiv.symm v) (fun x => ((), x)) = _
  rw [Matrix.submatrix_mul_equiv]
  have read := slotProduct_insertBaseUnit m O η (γ i)
    (physicalRegularProduct_specialDaggerFrobenius R square braid self fix natural flip).leftUnit
    (physicalRegularSlotMap_supported R square braid self fix natural i)
  have factor := Matrix.submatrix_mul_equiv (m * (I ⊗ₖ γ i)) (η ⊗ₖ I₁) id (Equiv.refl (H × H₁))
    (fun x : H₁ => ((), x))
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at factor
  exact factor.symm.trans read

/-- The base unit input is supported on the positive part. -/
theorem physicalRegularBaseUnitInput_support : O₊ * K = K := by
  have read : O₊.submatrix v v = O ⊗ₖ I₁ := by
    change (localizeMatrix (Fin.castAddEmb 1) O).submatrix v v = _
    exact localizeMatrix_castAdd_submatrix_append O
  let P : Matrix H H ℂ := O
  have squareP : P * P = P := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  have ηSupport : P * η = η := by
    unfold physicalRegularProductUnit
    change P * (P * _) = P * _
    rw [← Matrix.mul_assoc P, squareP]
  apply (Matrix.reindex (Equiv.symm v) (Equiv.refl H₁)).injective
  change (O₊ * K).submatrix v id = Matrix.submatrix K v id
  have reindex := Matrix.submatrix_mul_equiv O₊ K v v id
  rw [← reindex, read]
  unfold physicalRegularBaseUnitInput
  rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id]
  have mix := Matrix.submatrix_mul_equiv (P ⊗ₖ I₁) (η ⊗ₖ I₁) id (Equiv.refl (H × H₁))
    (fun x : H₁ => ((), x))
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, ηSupport,
    Matrix.mul_one] using mix

private theorem physicalRegularBaseUnitInput_counit : J₊ᴴ * K = η * uᴴ := by
  let f := (Equiv.prodUnique H Unit).symm
  let g := (Equiv.uniqueProd H₁ Unit).symm
  have read : J₊.submatrix v id = (I ⊗ₖ u).submatrix id f := appendCopyUnit_twoBlocks
  have comp := Matrix.submatrix_mul_equiv J₊ᴴ K id v id
  change (J₊ᴴ * K).submatrix id id = _
  rw [← comp, ← Matrix.conjTranspose_submatrix, read]
  have prep : Matrix.submatrix K v id = (η ⊗ₖ I₁).submatrix id g := by
    unfold physicalRegularBaseUnitInput
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id]
    rfl
  rw [prep, Matrix.conjTranspose_submatrix]
  have join := Matrix.submatrix_mul_equiv ((I ⊗ₖ u)ᴴ) (η ⊗ₖ I₁) f (Equiv.refl (H × H₁)) g
  simp only [Equiv.coe_refl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at join
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [join]
  ext x y
  simp [f, g, Matrix.mul_apply, Matrix.submatrix_apply]

include flip in
/-- The sum of the slot maps is the regular unit applied to the
ordinary COPY counit. -/
theorem physicalRegularSlotMap_sum (full : Fintype.card C = n + 2) :
    (∑ i : Fin (n + 2), γ i) = η * uᴴ := by
  simp_rw [← physicalRegularSlotMap_fromChart R square braid self fix natural flip]
  rw [← Matrix.sum_mul, physicalRegularSlotCopy_adjoint_sum R square braid self fix natural full,
    Matrix.mul_assoc, physicalRegularBaseUnitInput_support R square braid self fix natural]
  exact physicalRegularBaseUnitInput_counit R square braid self fix natural

end SymPlGH.CopyPartition
