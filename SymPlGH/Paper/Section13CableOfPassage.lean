module

public import SymPlGH.Paper.Section13MagicUnitary
public import SymPlGH.Evaluation.Frames.Transport
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Core.ChannelAnchoredOperator

/-!
# A passage applied to both legs of the matrices of a wire

Let `h : W ⊗ X → X ⊗ W` be a passage of a wire `W` with colour set `I` through a wire `X`, given by
its entries `passageBlock h b a` (orthogonal projections on `X`, orthogonal along rows and along
columns, with row and column sums the identity), and let `T = successiveCablePassage h h`, the map
`W ⊗ W ⊗ X → X ⊗ W ⊗ W` that passes both legs of a matrix `Y = ∑ Y x z e_x e_z^*` of `W`:
`T (e_x e_z^* ⊗ ξ) = ∑_{x', z'} h_{x'x} h_{z'z} ξ ⊗ e_{x'} e_{z'}^*`.
This file proves the properties of `T` used in the proof that the labels of a wire pass every wire
the wire passes (Section 13 of the paper).

* `successiveCable_unitary`: `T` is unitary.
* `successiveCable_identity`, `successiveCable_identityColumn`, `successiveCable_ones`: the identity
  matrix and the all-ones matrix pass unchanged.
* `successiveCable_productNatural`: `T` respects the product of matrices, in the sense of the second
  condition on a passage with the product of matrices in place of the adjoint of the copying tensor.
* `cableSlice_conjTranspose`: the slices `S_{ζξ}(Y) = (ζ^* ⊗ 1) T (Y ⊗ ξ)` satisfy
  `S_{ζξ}(Y)^* = S_{ξζ}(Y^*)`.
* `successiveCable_applyOnes`: `(1 ⊗ ev) T = h (ev ⊗ 1)`, where `ev` applies a matrix to the
  vector `1`.
* `successiveCable_conj_projection`: for an orthogonal projection `Π` of the matrices that fixes
  the identity matrix, if the projection transported by `T` has its positive powers on finitely
  many rays, then `T (Π ⊗ 1) T^* = 1 ⊗ Π'` for that orthogonal projection `Π'`, which fixes the
  identity matrix and has the trace of `Π`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.CableOfPassage

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.MagicUnitary
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- The product of matrices, `e_x e_y^* ⊗ e_{y'} e_z^* ↦ [y = y'] e_x e_z^*`, on the matrices of a
wire with colour set `I`. -/
def matrixProduct (I : Type) [DecidableEq I] : Matrix (I × I) ((I × I) × (I × I)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ p.2 = q.2.2 then 1 else 0

/-- The identity matrix as a vector of `W ⊗ W`. -/
def identityColumn (I : Type) [DecidableEq I] : Matrix (I × I) Unit ℂ :=
  Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

/-- Applying a matrix to the vector `1`. -/
def applyOnes (I : Type) [DecidableEq I] : Matrix I (I × I) ℂ :=
  Matrix.of fun x q => if x = q.1 then 1 else 0

/-- The exchange `Unit ⊗ X → X ⊗ Unit`. -/
def unitExchange (X : Type) [DecidableEq X] : Matrix (X × Unit) (Unit × X) ℂ :=
  Matrix.of fun a b => if a.1 = b.2 then 1 else 0

/-! ### Reading a passage on product vectors -/

section Reading

variable {U : Type} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
/-- A passage applied to `v ⊗ ξ`, read in the output colour `j`. -/
theorem passage_mulVec_tensorVec (P : Matrix (X × U) (U × X) ℂ) (v : U → ℂ) (ξ : X → ℂ)
    (y : X) (j : U) :
    (P *ᵥ tensorVec v ξ) (y, j) = ((∑ i, v i • passageBlock P j i) *ᵥ ξ) y := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, tensorVec, passageBlock, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (z : X) _ => Finset.sum_congr rfl fun (i : U) _ => ?_
  ring

omit [DecidableEq U] in
/-- Two passages agree on all product vectors with first factor `v` as soon as their summed
blocks agree. -/
theorem passage_mulVec_tensorVec_eq (P : Matrix (X × U) (U × X) ℂ) (v : U → ℂ)
    (blocks : ∀ j, ∑ i, v i • passageBlock P j i = v j • (1 : Matrix X X ℂ)) (ξ : X → ℂ) :
    P *ᵥ tensorVec v ξ = tensorVec ξ v := by
  funext ⟨y, j⟩
  rw [passage_mulVec_tensorVec, blocks, smul_mulVec, one_mulVec]
  simp [tensorVec, mul_comm]

omit [DecidableEq U] in
/-- A rectangular matrix on the first factor of a product vector. -/
theorem kronecker_one_mulVec_tensorVec {V : Type} (M : Matrix V U ℂ) (v : U → ℂ) (ξ : X → ℂ) :
    (M ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ tensorVec v ξ = tensorVec (M *ᵥ v) ξ := by
  funext ⟨a, y⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    tensorVec, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  ring

end Reading

variable {h : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections h)

/-! ### Unitarity -/

include blocks in
/-- The passage of both legs of the matrices is unitary. -/
theorem successiveCable_unitary :
    (successiveCablePassage h h)ᴴ * successiveCablePassage h h = 1 ∧
      successiveCablePassage h h * (successiveCablePassage h h)ᴴ = 1 := by
  have iso := isometry_of_blocks h blocks.hermitian blocks.rowProduct blocks.columnSum
  have coiso := coisometry_of_blocks h blocks.hermitian blocks.columnProduct blocks.rowSum
  exact successiveCablePassage_unitary h h iso coiso iso coiso

/-! ### The identity matrix and the all-ones matrix pass unchanged -/

include blocks in
/-- The blocks of `T` summed against the identity matrix: `∑_x h_{x'x} h_{z'x} = [x' = z']`. -/
theorem successiveCable_identity_blocks (v : I × I) :
    ∑ w, entries (1 : Matrix I I ℂ) w • passageBlock (successiveCablePassage h h) v w =
      entries (1 : Matrix I I ℂ) v • (1 : Matrix X X ℂ) := by
  obtain ⟨v₁, v₂⟩ := v
  rw [Fintype.sum_prod_type]
  simp only [passageBlock_successiveCablePassage, entries, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, blocks.columnProduct]
  by_cases same : v₁ = v₂
  · subst same
    simp only [ite_true]
    exact blocks.rowSum v₁
  · simp only [same, ite_false, Finset.sum_const_zero]

include blocks in
/-- **The identity matrix passes unchanged**: `T (1 ⊗ ξ) = ξ ⊗ 1` for every vector `ξ` of `X`. -/
theorem successiveCable_identity (ξ : X → ℂ) :
    successiveCablePassage h h *ᵥ tensorVec (entries (1 : Matrix I I ℂ)) ξ =
      tensorVec ξ (entries (1 : Matrix I I ℂ)) :=
  passage_mulVec_tensorVec_eq _ _ (successiveCable_identity_blocks blocks) ξ

include blocks in
/-- The identity matrix passes unchanged, as an equation of matrices: `T (1 ⊗ id_X)` is the
identity matrix placed after `X`. -/
theorem successiveCable_identityColumn :
    successiveCablePassage h h * (identityColumn I ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ identityColumn I) * unitExchange X := by
  ext ⟨y, v⟩ ⟨u, z⟩
  have left : (successiveCablePassage h h * (identityColumn I ⊗ₖ (1 : Matrix X X ℂ))) (y, v) (u, z) =
      (∑ w, entries (1 : Matrix I I ℂ) w • passageBlock (successiveCablePassage h h) v w) y z := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, identityColumn,
      Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, entries, passageBlock]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single z (fun c _ hc => by simp [hc]) (by simp)]
    by_cases e : a = b <;> simp [e]
  rw [left, successiveCable_identity_blocks blocks]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, identityColumn,
    unitExchange, Matrix.of_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, entries,
    mul_ite, mul_one, mul_zero]
  by_cases e₁ : y = z <;> by_cases e₂ : v.1 = v.2 <;> simp [e₁, e₂]

include blocks in
/-- The blocks of `T` summed against the all-ones matrix:
`∑_{x,z} h_{x'x} h_{z'z} = 1`. -/
theorem successiveCable_ones_blocks (v : I × I) :
    ∑ w, (fun _ : I × I => (1 : ℂ)) w • passageBlock (successiveCablePassage h h) v w =
      (fun _ : I × I => (1 : ℂ)) v • (1 : Matrix X X ℂ) := by
  obtain ⟨v₁, v₂⟩ := v
  simp only [one_smul]
  rw [Fintype.sum_prod_type]
  simp only [passageBlock_successiveCablePassage]
  rw [← Finset.sum_mul_sum, blocks.rowSum, blocks.rowSum, Matrix.one_mul]

include blocks in
/-- **The all-ones matrix passes unchanged**: `T (𝟙𝟙^* ⊗ ξ) = ξ ⊗ 𝟙𝟙^*`. -/
theorem successiveCable_ones (ξ : X → ℂ) :
    successiveCablePassage h h *ᵥ tensorVec (fun _ : I × I => (1 : ℂ)) ξ =
      tensorVec ξ (fun _ : I × I => (1 : ℂ)) :=
  passage_mulVec_tensorVec_eq _ _ (successiveCable_ones_blocks blocks) ξ

/-! ### The product of matrices is respected -/

include blocks in
/-- **The product of matrices is respected**: `T (m ⊗ 1) = (1 ⊗ m) (T ⊗ 1) (1 ⊗ T)`, where `m` is
the product of matrices; this is the second condition on a passage with the product of matrices
in place of the adjoint of the copying tensor. -/
theorem successiveCable_productNatural :
    MatrixPassNatural (successiveCablePassage (successiveCablePassage h h) (successiveCablePassage h h))
      (successiveCablePassage h h) (matrixProduct I) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨x', z'⟩ ⟨⟨x, y⟩, ⟨y', z⟩⟩
  have left : (∑ w : I × I, matrixProduct I w ((x, y), (y', z)) •
      passageBlock (successiveCablePassage h h) (x', z') w) =
      if y = y' then passageBlock h x' x * passageBlock h z' z else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [matrixProduct, Matrix.of_apply, passageBlock_successiveCablePassage, ite_smul,
      one_smul, zero_smul]
    rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single z (fun a _ ha => by simp [ha]) (by simp)]
    simp
  have right : (∑ w : (I × I) × (I × I), matrixProduct I (x', z') w •
      passageBlock (successiveCablePassage (successiveCablePassage h h)
        (successiveCablePassage h h)) w ((x, y), (y', z))) =
      passageBlock h x' x * (∑ m, passageBlock h m y * passageBlock h m y') * passageBlock h z' z := by
    simp only [Fintype.sum_prod_type, matrixProduct, Matrix.of_apply,
      passageBlock_successiveCablePassage, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_eq_single x' (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    simp only [true_and]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single m (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    rw [Finset.sum_eq_single z' (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    simp only [and_self, ite_true, Matrix.mul_assoc]
  rw [left, right]
  simp only [blocks.rowProduct]
  by_cases e : y = y'
  · subst e
    simp only [ite_true, blocks.columnSum, Matrix.mul_one]
  · simp only [e, ite_false, Finset.sum_const_zero, Matrix.mul_zero, Matrix.zero_mul]

/-! ### Slices and adjoints -/

/-- The slice `S_{ζξ}(Y) = (ζ^* ⊗ 1) T (Y ⊗ ξ)`, a matrix of the wire. -/
def cableSlice (T : Matrix (X × (I × I)) ((I × I) × X) ℂ) (ζ ξ : X → ℂ) (Y : Matrix I I ℂ) :
    Matrix I I ℂ :=
  fun x' z' => ∑ y, star (ζ y) * (T *ᵥ tensorVec (entries Y) ξ) (y, (x', z'))

omit [DecidableEq I] in
theorem cableSlice_successiveCable (ζ ξ : X → ℂ) (Y : Matrix I I ℂ) (x' z' : I) :
    cableSlice (successiveCablePassage h h) ζ ξ Y x' z' =
      star ζ ⬝ᵥ ((∑ x, ∑ z, Y x z • (passageBlock h x' x * passageBlock h z' z)) *ᵥ ξ) := by
  unfold cableSlice
  simp only [passage_mulVec_tensorVec, Fintype.sum_prod_type, entries,
    passageBlock_successiveCablePassage, dotProduct, Pi.star_apply]

include blocks in
/-- **Adjoints are respected**: `S_{ζξ}(Y)^* = S_{ξζ}(Y^*)`. -/
theorem cableSlice_conjTranspose (ζ ξ : X → ℂ) (Y : Matrix I I ℂ) :
    (cableSlice (successiveCablePassage h h) ζ ξ Y)ᴴ = cableSlice (successiveCablePassage h h) ξ ζ Yᴴ := by
  ext z' x'
  rw [Matrix.conjTranspose_apply, cableSlice_successiveCable, cableSlice_successiveCable,
    Matrix.star_dotProduct, star_star, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  congr 2
  rw [Matrix.conjTranspose_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (blocks.hermitian z' x).eq,
    (blocks.hermitian x' z).eq, Matrix.conjTranspose_apply]

/-! ### Reading the vector `1` -/

include blocks in
/-- **`T` and `h` read the vector `1` alike**: `(1 ⊗ ev) T = h (ev ⊗ 1)`, where `ev` applies a
matrix to the vector `1`; that is, `(1 ⊗ ev) T (Y ⊗ ξ) = h (Y 𝟙 ⊗ ξ)`. -/
theorem successiveCable_applyOnes :
    ((1 : Matrix X X ℂ) ⊗ₖ applyOnes I) * successiveCablePassage h h =
      h * (applyOnes I ⊗ₖ (1 : Matrix X X ℂ)) := by
  ext ⟨y, i⟩ ⟨⟨x, z⟩, y'⟩
  have left : (((1 : Matrix X X ℂ) ⊗ₖ applyOnes I) * successiveCablePassage h h) (y, i) ((x, z), y') =
      (passageBlock h i x * ∑ b, passageBlock h b z) y y' := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      applyOnes, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.mul_sum, Matrix.sum_apply]
    rw [Finset.sum_eq_single y (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    simp only [ite_true, successiveCablePassage, Matrix.mul_apply]
    rw [Finset.sum_comm]
  have right : (h * (applyOnes I ⊗ₖ (1 : Matrix X X ℂ))) (y, i) ((x, z), y') = passageBlock h i x y y' := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      applyOnes, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single y' (fun a _ ha => by simp [ha]) (by simp)]
    simp [passageBlock]
  rw [left, right, blocks.columnSum, Matrix.mul_one]

include blocks in
/-- `(1 ⊗ ev) T (Y ⊗ ξ) = h (Y 𝟙 ⊗ ξ)`. -/
theorem successiveCable_applyOnes_mulVec (Y : Matrix I I ℂ) (ξ : X → ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ applyOnes I) *ᵥ (successiveCablePassage h h *ᵥ tensorVec (entries Y) ξ) =
      h *ᵥ tensorVec (Y *ᵥ fun _ => 1) ξ := by
  have ev : applyOnes I *ᵥ entries Y = Y *ᵥ fun _ => 1 := by
    funext i
    simp only [mulVec, dotProduct, applyOnes, Matrix.of_apply, Fintype.sum_prod_type, entries,
      ite_mul, one_mul, zero_mul, mul_one]
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    simp
  rw [mulVec_mulVec, successiveCable_applyOnes blocks, ← mulVec_mulVec, kronecker_one_mulVec_tensorVec,
    ev]

/-! ### Transport of a projection that fixes the identity matrix -/

/-- `T` with its two ends read in the other order, `X ⊗ W ⊗ W → W ⊗ W ⊗ X` reflected: the form in
which the transport of ranges is stated. -/
def mirrorCable (T : Matrix (X × (I × I)) ((I × I) × X) ℂ) : Matrix ((I × I) × X) (X × (I × I)) ℂ :=
  T.submatrix (Equiv.prodComm (I × I) X) (Equiv.prodComm X (I × I))

omit [DecidableEq I] in
theorem mirrorCable_mulVec (T : Matrix (X × (I × I)) ((I × I) × X) ℂ) (v : X × (I × I) → ℂ)
    (p : (I × I) × X) :
    (mirrorCable T *ᵥ v) p = (T *ᵥ fun q : (I × I) × X => v (q.2, q.1)) (p.2, p.1) := by
  simp only [Matrix.mulVec, dotProduct, mirrorCable, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (Equiv.prodComm X (I × I)) _ _ (fun _ => rfl)

theorem kronecker_one_swap (P : Matrix (I × I) (I × I) ℂ) :
    (P ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodComm X (I × I)) (Equiv.prodComm X (I × I)) =
      (1 : Matrix X X ℂ) ⊗ₖ P := by
  ext ⟨u, a⟩ ⟨u', a'⟩
  simp [mul_comm]

theorem transportedRange_mirrorCable (T : Matrix (X × (I × I)) ((I × I) × X) ℂ)
    (P : Matrix (I × I) (I × I) ℂ) :
    transportedRange (mirrorCable T) P =
      (T * (P ⊗ₖ (1 : Matrix X X ℂ)) * Tᴴ).submatrix (Equiv.prodComm (I × I) X)
        (Equiv.prodComm (I × I) X) := by
  unfold transportedRange mirrorCable
  rw [Matrix.conjTranspose_submatrix, ← kronecker_one_swap P,
    Matrix.submatrix_mul_equiv T (P ⊗ₖ (1 : Matrix X X ℂ)) _ (Equiv.prodComm X (I × I)) _,
    Matrix.submatrix_mul_equiv _ Tᴴ _ (Equiv.prodComm X (I × I)) _]

include blocks in
/-- The hypotheses of the transport of ranges hold for the reflected `T`, with the identity
matrix as the vector carried across. -/
theorem mirrorCable_rangeTransport {P : Matrix (I × I) (I × I) ℂ} (projection : IsOrthProjection P)
    (fixed : P *ᵥ entries (1 : Matrix I I ℂ) = entries (1 : Matrix I I ℂ)) :
    RangeTransport (mirrorCable (successiveCablePassage h h)) (entries (1 : Matrix I I ℂ))
      (entries (1 : Matrix I I ℂ)) P := by
  obtain ⟨iso, coiso⟩ := successiveCable_unitary blocks
  obtain ⟨mIso, mCoiso⟩ := reindexPassage_unitary (Equiv.prodComm (I × I) X)
    (Equiv.prodComm X (I × I)) (successiveCablePassage h h) iso coiso
  refine ⟨mIso, mCoiso, fun ξ => ?_, projection, fixed⟩
  funext ⟨b, y⟩
  rw [mirrorCable_mulVec]
  have swap : (fun q : (I × I) × X => tensorVec ξ (entries (1 : Matrix I I ℂ)) (q.2, q.1)) =
      tensorVec (entries (1 : Matrix I I ℂ)) ξ := by
    funext ⟨b', y'⟩
    simp [tensorVec, mul_comm]
  rw [swap, successiveCable_identity blocks]
  simp [tensorVec, mul_comm]

include blocks in
/-- **Transport of a projection that fixes the identity matrix.** Let `Π` be an orthogonal
projection of the matrices of the wire that fixes the identity matrix, and let `Π'` be the
projection transported by `T` (the normalized partial trace over `X` of `T (Π ⊗ 1) T^*`, read in
the reflected form). If the positive powers of `Π'` lie on finitely many rays, then
`T (Π ⊗ 1) T^* = 1 ⊗ Π'`; `Π'` is an orthogonal projection, fixes the identity matrix and has the
trace of `Π`. -/
theorem successiveCable_conj_projection [Nonempty X] [Nonempty I] {P : Matrix (I × I) (I × I) ℂ}
    (projection : IsOrthProjection P)
    (fixed : P *ᵥ entries (1 : Matrix I I ℂ) = entries (1 : Matrix I I ℂ))
    (finite : FinitePowerRays (transportedProjection (mirrorCable (successiveCablePassage h h)) P)) :
    successiveCablePassage h h * (P ⊗ₖ (1 : Matrix X X ℂ)) * (successiveCablePassage h h)ᴴ =
        (1 : Matrix X X ℂ) ⊗ₖ transportedProjection (mirrorCable (successiveCablePassage h h)) P ∧
      IsOrthProjection (transportedProjection (mirrorCable (successiveCablePassage h h)) P) ∧
      transportedProjection (mirrorCable (successiveCablePassage h h)) P *ᵥ
          entries (1 : Matrix I I ℂ) = entries (1 : Matrix I I ℂ) ∧
      trace (transportedProjection (mirrorCable (successiveCablePassage h h)) P) = trace P := by
  have T := mirrorCable_rangeTransport blocks projection fixed
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have live : entries (1 : Matrix I I ℂ) ≠ 0 := fun e => by
    have := congrFun e (i₀, i₀)
    simp [entries] at this
  refine ⟨?_, T.projection_isOrthProjection live finite, T.projection_fixes, T.trace_projection_eq⟩
  have whole := T.range_eq_kronecker live finite
  rw [transportedRange_mirrorCable] at whole
  have back := congrArg (fun M => M.submatrix (Equiv.prodComm X (I × I)) (Equiv.prodComm X (I × I))) whole
  simp only [Matrix.submatrix_submatrix] at back
  rw [← kronecker_one_swap]
  convert back using 1
  simp only [Equiv.coe_prodComm]
  rfl

end SymPlGH.Paper.CableOfPassage
