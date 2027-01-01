module

public import SymPlGH.Core.AppendCodePointMatrix
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints

/-!
# Reading a point in the regular chart

Right multiplication by a regular slot point is the
corresponding physical slot readout followed by appending the
point. That operator is Hermitian. Applying its adjoint to
the unit therefore reads back the slot point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "H₁" => (Fin 1 → C)
local notation "W" => (Fin (n + 3) → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "I₁" => (1 : Matrix H₁ H₁ ℂ)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "P₊" => regularExtendedBaseProjection (n := n) R square braid self fix natural
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "L" => physicalRegularLastSlotCopy (n := n) R square braid self fix natural
local notation "v" => (Fin.appendEquiv (n + 2) 1 : H × H₁ ≃ W)
local notation "last" => Fin.last (n + 1)

include flip in
/-- The physical chart turns appending and reading the point into
right multiplication by its regular slot image. -/
theorem physicalRegularSlotPoint_rightRead (p : Matrix H₁ Unit ℂ) (i : Fin q) :
    (U i)ᴴ * (appendCodePointMatrix p : Matrix W H ℂ) = m * insertRightUnit (z p i) := by
  let r : H ≃ H × Unit := (Equiv.prodUnique H Unit).symm
  rw [← physicalRegularSlotMultiplication_eq_copy R square braid self fix natural flip i]
  change (m * (I ⊗ₖ γ i)).submatrix id (Equiv.symm v) *
    (I ⊗ₖ p).submatrix (Equiv.symm v) r = _
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have read := Matrix.submatrix_mul_equiv m (I ⊗ₖ z p i) id (Equiv.refl (H × H)) r
  change (m * (I ⊗ₖ z p i)).submatrix id r = m * (I ⊗ₖ z p i).submatrix id r
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using read.symm

/-- The last-wire readout commutes with the physical regular
support because COPY and point insertion preserve that support. -/
theorem physicalRegularPoint_selector_commutes (p : Matrix H₁ Unit ℂ) :
    let D : Matrix W H ℂ := copyLastWireMatrix
    let E : Matrix W H ℂ := appendCodePointMatrix p
    P * (Dᴴ * E) = (Dᴴ * E) * P := by
  let E : Matrix W H ℂ := appendCodePointMatrix p
  let D : Matrix W H ℂ := copyLastWireMatrix
  let Q : Matrix H H ℂ := P
  have adjQ : Qᴴ = Q := physicalDistinctTupleProjection_adjoint R square braid self fix natural
  have readP : P₊.submatrix v v = Q ⊗ₖ I₁ := by
    change (localizeMatrix (Fin.castAddEmb 1) Q).submatrix v v = _
    exact localizeMatrix_castAdd_submatrix_append Q
  have adjP : P₊ᴴ = P₊ := by
    apply (Matrix.reindex (Equiv.symm v) (Equiv.symm v)).injective
    change Matrix.submatrix (P₊ᴴ) v v = Matrix.submatrix P₊ v v
    rw [← Matrix.conjTranspose_submatrix, readP, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, adjQ]
  have copied : P₊ * D = D * Q := regularExtendedBaseProjection_copyLast R square braid self fix natural
  have adjCopy : Dᴴ * P₊ = Q * Dᴴ := by
    simpa only [Matrix.conjTranspose_mul, adjQ, adjP] using congrArg Matrix.conjTranspose copied
  have through : P₊ * E = E * Q := by
    change localizeMatrix (Fin.castSuccEmb : Fin q ↪ Fin (n + 3)) Q * E = E * Q
    rw [← appendWireMatrix_eq_localize]
    exact appendCodePointMatrix_intertwine Q p
  change Q * (Dᴴ * E) = (Dᴴ * E) * Q
  rw [← Matrix.mul_assoc Q Dᴴ E, ← adjCopy, Matrix.mul_assoc, through, ← Matrix.mul_assoc]

private theorem physicalRegularLastPointRead_hermitian (p : Matrix H₁ Unit ℂ) (point : OneWireCopyPoint p) :
    (Lᴴ * (appendCodePointMatrix p : Matrix W H ℂ))ᴴ = Lᴴ * (appendCodePointMatrix p : Matrix W H ℂ) := by
  let E : Matrix W H ℂ := appendCodePointMatrix p
  let D : Matrix W H ℂ := copyLastWireMatrix
  let Q : Matrix H H ℂ := P
  have adjQ : Qᴴ = Q := physicalDistinctTupleProjection_adjoint R square braid self fix natural
  have adjE : (Dᴴ * E)ᴴ = Dᴴ * E := by
    have read := appendCodePointMatrix_copied_adjoint (n := n + 1) p point
    change (Eᴴ * D)ᴴ = Eᴴ * D at read
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using read.symm
  have commute := physicalRegularPoint_selector_commutes (n := n) R square braid self fix natural p
  change ((D * Q)ᴴ * E)ᴴ = (D * Q)ᴴ * E
  have lastRead : (D * Q)ᴴ = Q * Dᴴ := by rw [Matrix.conjTranspose_mul, adjQ]
  rw [lastRead, Matrix.mul_assoc Q Dᴴ E, Matrix.conjTranspose_mul, adjE, adjQ]
  exact commute.symm

/-- Read a point in a moved slot by conjugating the final-slot
read with the same physical cable exchange representation. -/
theorem physicalRegularSlotPoint_read_conjugateLast (p : Matrix H₁ Unit ℂ)
    (σ : Perm (Fin q)) :
    let E : Matrix W H ℂ := appendCodePointMatrix p
    let N := physicalExchangeRepresentation R square braid σ⁻¹
    (U (σ last))ᴴ * E = Nᴴ * (Lᴴ * E) * N := by
  let E : Matrix W H ℂ := appendCodePointMatrix p
  let lift : Perm (Fin q) →* Perm (Fin (n + 3)) := Perm.viaEmbeddingHom Fin.castSuccEmb
  let N : Matrix H H ℂ := physicalExchangeRepresentation R square braid σ⁻¹
  let F : Matrix W W ℂ := physicalExchangeRepresentation R square braid (lift σ)
  have slot : U (σ last) = F * L * N :=
    physicalRegularSlotCopy_of_mover R square braid self fix natural σ
  have placed : Fᴴ = appendWireMatrix N := by
    change (physicalExchangeRepresentation R square braid (lift σ))ᴴ = _
    rw [physicalExchangeRepresentation_conjTranspose R square braid self, ← map_inv,
      appendWireMatrix_eq_localize]
    exact physicalExchangeRepresentation_viaEmbedding R square braid
      (Fin.castSuccEmb : Fin q ↪ Fin (n + 3)) (by intro k; rfl) σ⁻¹
  have through : Fᴴ * E = E * N := by
    rw [placed]
    exact appendCodePointMatrix_intertwine N p
  change (U (σ last))ᴴ * E = Nᴴ * (Lᴴ * E) * N
  rw [slot, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = Nᴴ * (Lᴴ * (Fᴴ * E)) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [through]
      simp only [Matrix.mul_assoc, E]

/-- The physical point readout is Hermitian in every slot. -/
theorem physicalRegularSlotPoint_read_hermitian (p : Matrix H₁ Unit ℂ) (point : OneWireCopyPoint p)
    (i : Fin q) : ((U i)ᴴ * (appendCodePointMatrix p : Matrix W H ℂ))ᴴ =
      (U i)ᴴ * (appendCodePointMatrix p : Matrix W H ℂ) := by
  let E : Matrix W H ℂ := appendCodePointMatrix p
  let σ := swap last i
  let N : Matrix H H ℂ := physicalExchangeRepresentation R square braid σ⁻¹
  have move : σ last = i := swap_apply_left _ _
  have reader := physicalRegularSlotPoint_read_conjugateLast R square braid self fix natural p σ
  rw [move] at reader
  change ((U i)ᴴ * E)ᴴ = (U i)ᴴ * E
  rw [reader]
  let A : Matrix H H ℂ := Lᴴ * E
  have adjA : Aᴴ = A := physicalRegularLastPointRead_hermitian R square braid self fix natural p point
  change (Nᴴ * A * N)ᴴ = Nᴴ * A * N
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, adjA]
  exact (Matrix.mul_assoc Nᴴ A N).symm

private theorem insertPoint_precompose_unit (η₀ a : Matrix H Unit ℂ) :
    insertRightUnit a * η₀ = insertLeftUnit η₀ * a := by
  ext ⟨x, y⟩ t
  cases t
  have right : (insertRightUnit a * η₀) (x, y) () = η₀ x () * a y () := by
    change (∑ i : H, (I x i * a y ()) * η₀ i ()) = _
    rw [Finset.sum_eq_single x]
    · simp [mul_comm]
    · intro i _ off
      simp [Ne.symm off]
    · simp
  have left : (insertLeftUnit η₀ * a) (x, y) () = η₀ x () * a y () := by
    change (∑ i : H, (η₀ x () * I y i) * a i ()) = _
    rw [Finset.sum_eq_single y]
    · simp
    · intro i _ off
      simp [Ne.symm off]
    · simp
  exact right.trans left.symm

include flip in
/-- Read the point effect on the physical chart's copy of the
regular unit. The result is the point in that slot of the base. -/
theorem physicalRegularSlotPoint_unitRead (p : Matrix H₁ Unit ℂ) (point : OneWireCopyPoint p)
    (i : Fin q) : (appendCodePointMatrix p : Matrix W H ℂ)ᴴ * U i * η = z p i := by
  let E : Matrix W H ℂ := appendCodePointMatrix p
  have adj := physicalRegularSlotPoint_read_hermitian R square braid self fix natural p point i
  change ((U i)ᴴ * E)ᴴ = (U i)ᴴ * E at adj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at adj
  change (Eᴴ * U i) * η = _
  rw [adj, physicalRegularSlotPoint_rightRead R square braid self fix natural flip,
    Matrix.mul_assoc, insertPoint_precompose_unit, ← Matrix.mul_assoc m,
    (physicalRegularProduct_specialDaggerFrobenius R square braid self fix natural flip).leftUnit,
    physicalRegularSlotPoint_supported]

end SymPlGH.CopyPartition
