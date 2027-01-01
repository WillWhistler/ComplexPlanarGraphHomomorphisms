module

public import SymPlGH.Paper.Section15StepsExchange
public import SymPlGH.Evaluation.Odd.Structure.OpenedFrobenius
public import SymPlGH.Evaluation.Odd.Fine.FrameCopy
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Frames.FrobeniusCompress
public import SymPlGH.Evaluation.Frames.CompressedPassUnitary
public import SymPlGH.Core.FrobeniusPointAdjoint
public import SymPlGH.Evaluation.Odd.Structure.ShoreMatrices

/-!
# Lemma 15.15: row functions with a numbering

Let `N = N_L ⊗ N_R` be the algebra of numberings of the two coarse label wires (Lemma 15.13), read
in orthonormal coordinates `E` of its range (`Eᴴ E = 1`, `E Eᴴ = O`): the product
`m_N = Eᴴ m (E ⊗ E)` and the unit `1_N = Eᴴ (1 ⊗ 1)`. Let `A` be a wire of functions with the
entrywise product `μ = copyᴴ` and the unit `𝟙`, passed by both label wires by passages between label
wires (the carrier column law `CarrierMagic` and the row law `CarrierRowUnit`; for the leg `L_0` of
the functions on the rows these are `ShoreMatrices.AL_magic`, `AL_rowUnit`). The passage
`P : N ⊗ A → A ⊗ N` is the passage of the two list wires through `A`, compressed by `E`
(`rowPass`). On `M_L = A ⊗ N` the product is

  `m = (μ ⊗ m_N) (1 ⊗ P ⊗ 1)`, `(f ⊗ η) (f' ⊗ η') = ∑_j f f'_j ⊗ η_j η'` where `P (η ⊗ f') = ∑_j f'_j ⊗ η_j`

(`rowMul = openedMul μ P m_N`).

`row_functions_numbering`: **Lemma 15.15**: `m` is associative with the unit `𝟙 ⊗ 1_N`; the maps
`f ↦ f ⊗ 1_N` and `η ↦ 𝟙 ⊗ η` are homomorphisms; the multiplications by these elements are given by
(15.fourmult); and `M_L` satisfies the three hypotheses of the step *An algebra in standard form*:
`m m^* = 1`, the adjoint of every left multiplication is a left multiplication, `‖1‖² = dim M_L`.
`row_functions_numbering_rows`: the same for the leg `L_0` of the matrices of the shores.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

/-! ### Carrier laws of successive passages -/

section Laws

variable {R U V : Type} [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [DecidableEq R] [DecidableEq U] [DecidableEq V] in
theorem sum4_reorder {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  have s1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [s1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_comm

omit [DecidableEq R] [DecidableEq U] [DecidableEq V] in
theorem sum4_pair_swap (f : U → V → R → R → ℂ) :
    ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, f x₁ x₂ y₁ y₂ = ∑ y₁, ∑ y₂, ∑ x₁, ∑ x₂, f x₁ x₂ y₁ y₂ := by
  have s1 : ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, f x₁ x₂ y₁ y₂ = ∑ x₁, ∑ y₁, ∑ y₂, ∑ x₂, f x₁ x₂ y₁ y₂ := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
  rw [s1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  exact Finset.sum_comm

theorem carrierMagic_successive (X : Matrix (R × U) (U × R) ℂ) (Y : Matrix (R × V) (V × R) ℂ)
    (hX : CarrierMagic X) (hY : CarrierMagic Y) : CarrierMagic (successiveCablePassage X Y) := by
  rintro ⟨u₁, u₂⟩ ⟨w₁, w₂⟩ x a c
  simp only [passageBlock_successiveCablePassage, Matrix.mul_apply, Fintype.sum_prod_type]
  calc ∑ v₁ : U, ∑ v₂ : V, (∑ b : R, passageBlock X v₁ u₁ x b * passageBlock Y v₂ u₂ b a) *
        (∑ d : R, passageBlock X w₁ v₁ x d * passageBlock Y w₂ v₂ d c)
      = ∑ b : R, ∑ d : R, (∑ v₁ : U, passageBlock X v₁ u₁ x b * passageBlock X w₁ v₁ x d) *
          ∑ v₂ : V, passageBlock Y v₂ u₂ b a * passageBlock Y w₂ v₂ d c := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [sum4_pair_swap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun v₁ _ => ?_
        ring
    _ = ∑ b : R, passageBlock X w₁ u₁ x b * ∑ v₂ : V, passageBlock Y v₂ u₂ b a * passageBlock Y w₂ v₂ b c := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single b]
        · rw [hX u₁ w₁ x b b, if_pos rfl]
        · intro d _ hd
          rw [hX u₁ w₁ x b d, if_neg (Ne.symm hd), zero_mul]
        · simp
    _ = _ := by
        simp only [hY u₂ w₂, mul_ite, mul_zero]
        split_ifs <;> simp

theorem carrierRowUnit_successive (X : Matrix (R × U) (U × R) ℂ) (Y : Matrix (R × V) (V × R) ℂ)
    (hX : CarrierRowUnit X) (hY : CarrierRowUnit Y) : CarrierRowUnit (successiveCablePassage X Y) := by
  rintro ⟨u₁, u₂⟩ ⟨w₁, w₂⟩ a
  simp only [passageBlock_successiveCablePassage, Matrix.mul_apply]
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ x, passageBlock X w₁ u₁ x b * passageBlock Y w₂ u₂ b a =
      (if u₁ = w₁ then 1 else 0) * passageBlock Y w₂ u₂ b a := fun b => by rw [← Finset.sum_mul, hX]
  simp only [e]
  rw [← Finset.mul_sum, hY u₂ w₂ a]
  by_cases h1 : u₁ = w₁ <;> by_cases h2 : u₂ = w₂ <;> simp [h1, h2]

theorem carrierMagic_orderedCable (P : Matrix (R × U) (U × R) ℂ) (hP : CarrierMagic P) (w : ℕ) :
    CarrierMagic (orderedCablePassage P w) :=
  carrierMagic_cablePass (fun _ : Fin w => P) fun _ => hP

theorem carrierRowUnit_orderedCable (P : Matrix (R × U) (U × R) ℂ) (hP : CarrierRowUnit P) (w : ℕ) :
    CarrierRowUnit (orderedCablePassage P w) :=
  carrierRowUnit_cablePass (fun _ : Fin w => P) fun _ => hP

/-- A passage whose blocks have row sums `1` carries the constant vector across. -/
theorem unitNatural_of_rowUnit (P : Matrix (V × R) (R × V) ℂ) (h : RowUnit P) :
    MatrixPassNatural unitCarrierPassage P (onesCol R) := by
  rw [matrixPassNatural_iff_block]
  intro v u
  simp only [onesCol, Matrix.of_apply, one_smul, Fintype.univ_punit, Finset.sum_singleton]
  rw [h v]
  ext i j
  simp [passageBlock, unitCarrierPassage, Matrix.one_apply]

end Laws

/-- The product of two vectors is the left multiplication by the first applied to the second. -/
theorem mul_columnTensor_eq_leftAction {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
    (a b : Matrix X Unit ℂ) : m * columnTensor a b = frobeniusLeftAction m a * b := by
  have e : insertLeftUnit a * b = columnTensor a b := by
    ext ⟨p, q⟩ ⟨⟩
    simp [insertLeftUnit, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [frobeniusLeftAction, Matrix.mul_assoc, e]

/-! ### The algebra of row functions with a numbering -/

section Rows

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (sL sR : σ) (nL nR : ℕ)
  {R : Type} [Fintype R] [DecidableEq R] (A : F.Carrier R) {l : ℕ}
  (E : Matrix ((Fin (nL + 2) → F.X sL) × (Fin (nR + 2) → F.X sR)) (Fin l) ℂ)

local notation "G" => (Fin (nL + 2) → F.X sL) × (Fin (nR + 2) → F.X sR)

/-- The passage of the two list wires through `A`, one after the other. -/
abbrev rowCable : Matrix (R × G) (G × R) ℂ :=
  successiveCablePassage (orderedCablePassage (A.pass sL) (nL + 2)) (orderedCablePassage (A.pass sR) (nR + 2))

/-- **The passage `P : N ⊗ A → A ⊗ N`** in the coordinates `E` of `N`. -/
abbrev rowPass : Matrix (R × Fin l) (Fin l × R) ℂ :=
  ((1 : Matrix R R ℂ) ⊗ₖ Eᴴ) * rowCable F sL sR nL nR A * (E ⊗ₖ (1 : Matrix R R ℂ))

/-- The product of `N` in the coordinates `E`. -/
abbrev numProdC : Matrix (Fin l) (Fin l × Fin l) ℂ := Eᴴ * numProd2 F sL sR nL nR * (E ⊗ₖ E)

/-- The unit of `N` in the coordinates `E`. -/
abbrev numUnitC : Matrix (Fin l) Unit ℂ := Eᴴ * numUnit2 F sL sR nL nR

/-- **The product of `M_L = A ⊗ N`**: `m = (μ ⊗ m_N) (1 ⊗ P ⊗ 1)`. -/
abbrev rowMul : Matrix (R × Fin l) ((R × Fin l) × (R × Fin l)) ℂ :=
  openedMul (coordinateCopy (C := R))ᴴ (rowPass F sL sR nL nR A E) (numProdC F sL sR nL nR E)

/-- The unit `𝟙 ⊗ 1_N` of `M_L`. -/
abbrev rowUnit : Matrix (R × Fin l) Unit ℂ := columnTensor (onesCol R) (numUnitC F sL sR nL nR E)

variable (iso : Eᴴ * E = 1) (range : E * Eᴴ = numProj2 F sL sR nL nR)

theorem rowCable_unitary :
    (rowCable F sL sR nL nR A)ᴴ * rowCable F sL sR nL nR A = 1 ∧
      rowCable F sL sR nL nR A * (rowCable F sL sR nL nR A)ᴴ = 1 := by
  have uL := orderedCablePassage_unitary (A.pass sL) (A.unitary sL).1 (A.unitary sL).2 (nL + 2)
  have uR := orderedCablePassage_unitary (A.pass sR) (A.unitary sR).1 (A.unitary sR).2 (nR + 2)
  exact successiveCablePassage_unitary _ _ uL.1 uL.2 uR.1 uR.2

theorem rowCable_comm :
    rowCable F sL sR nL nR A * (numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix R R ℂ)) =
      ((1 : Matrix R R ℂ) ⊗ₖ numProj2 F sL sR nL nR) * rowCable F sL sR nL nR A :=
  F.cable_regular_pair A sL sR nL nR

include iso range in
theorem rowPass_unitary :
    (rowPass F sL sR nL nR A E)ᴴ * rowPass F sL sR nL nR A E = 1 ∧
      rowPass F sL sR nL nR A E * (rowPass F sL sR nL nR A E)ᴴ = 1 :=
  CodeFamily.compressedPass_unitary _ E iso (rowCable_unitary F sL sR nL nR A)
    (by rw [range]; exact rowCable_comm F sL sR nL nR A)

include iso range in
theorem rowPass_to_numPass : MatrixPassNatural (rowPass F sL sR nL nR A E) (numPass2 F sL sR nL nR A) E := by
  unfold MatrixPassNatural
  rw [numPass2_eq]
  unfold projectedMatrixPassage
  rw [← range]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

include iso range in
theorem numPass_to_rowPass : MatrixPassNatural (numPass2 F sL sR nL nR A) (rowPass F sL sR nL nR A E) Eᴴ := by
  unfold MatrixPassNatural
  have hO : Eᴴ * numProj2 F sL sR nL nR = Eᴴ := by rw [← range, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  rw [numPass2_eq]
  unfold projectedMatrixPassage
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, range, Matrix.mul_assoc,
    rowCable_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hO]

variable (exch : F.cross sL sR = coordinateCodeExchange (D := F.X sL) (X := F.X sR))

include iso range exch in
/-- The product law of `P` for the product of `N`. -/
theorem rowPass_mulNatural :
    MatrixPassNatural (successiveCablePassage (rowPass F sL sR nL nR A E) (rowPass F sL sR nL nR A E))
      (rowPass F sL sR nL nR A E) (numProdC F sL sR nL nR E) := by
  obtain ⟨-, -, -, -, prod⟩ := numPass2_laws F sL sR nL nR A exch
  have kron := MatrixPassNatural.kronecker (rowPass_to_numPass F sL sR nL nR A E iso range)
    (rowPass_to_numPass F sL sR nL nR A E iso range)
  have h := (numPass_to_rowPass F sL sR nL nR A E iso range).mul (prod.mul kron)
  simpa only [numProdC, Matrix.mul_assoc] using h

include iso range in
/-- `P` carries `1_N` across. -/
theorem rowPass_unitNatural :
    MatrixPassNatural unitCarrierPassage (rowPass F sL sR nL nR A E) (numUnitC F sL sR nL nR E) := by
  obtain ⟨-, -, -, uL, -⟩ := AdjoiningNumbering.numbering_passage F sL nL A
  obtain ⟨-, -, -, uR, -⟩ := AdjoiningNumbering.numbering_passage F sR nR A
  exact (numPass_to_rowPass F sL sR nL nR A E iso range).mul (successive_unitNatural _ _ _ _ uL uR)

theorem numUnit2_supported :
    numProj2 F sL sR nL nR * numUnit2 F sL sR nL nR = numUnit2 F sL sR nL nR := by
  have hL : F.regularProjection sL nL * regUnitCol F sL nL = regUnitCol F sL nL :=
    physicalRegularProductUnit_supported (F.selfPorts sL) (F.selfPorts_square sL) (F.selfPorts_braid sL)
      (F.selfPorts_adjoint sL) (F.selfPorts_fix sL) (F.selfPorts_natural sL)
  have hR : F.regularProjection sR nR * regUnitCol F sR nR = regUnitCol F sR nR :=
    physicalRegularProductUnit_supported (F.selfPorts sR) (F.selfPorts_square sR) (F.selfPorts_braid sR)
      (F.selfPorts_adjoint sR) (F.selfPorts_fix sR) (F.selfPorts_natural sR)
  have e : numUnit2 F sL sR nL nR =
      (regUnitCol F sL nL ⊗ₖ regUnitCol F sR nR).submatrix id (fun _ : Unit => ((), ())) := by
    ext p u
    rfl
  rw [e, ← Matrix.submatrix_id_id (numProj2 F sL sR nL nR),
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, numProj2, ← Matrix.mul_kronecker_mul, hL, hR]

theorem numProd2_bothInputs :
    numProd2 F sL sR nL nR * (numProj2 F sL sR nL nR ⊗ₖ numProj2 F sL sR nL nR) = numProd2 F sL sR nL nR := by
  have split : numProj2 F sL sR nL nR ⊗ₖ numProj2 F sL sR nL nR =
      (numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix G G ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ numProj2 F sL sR nL nR) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [split, ← Matrix.mul_assoc, numProd2_leftInput, numProd2_rightInput]

include iso range in
theorem numProdC_sdf :
    SpecialDaggerFrobeniusMatrix (numProdC F sL sR nL nR E) (numUnitC F sL sR nL nR E) 1 :=
  specialDaggerFrobeniusMatrix_compress _ _ _ (numProd2_sdf F sL sR nL nR) (numProd2_output F sL sR nL nR)
    (numProd2_bothInputs F sL sR nL nR) (numUnit2_supported F sL sR nL nR) E iso range

/-- The adjoint of `P` is the restriction of the inverse cable between the coordinates `E`. -/
theorem rowPass_adjoint_eq :
    (rowPass F sL sR nL nR A E)ᴴ = restrictBetweenCurrentCharts E E (rowCable F sL sR nL nR A)ᴴ := by
  unfold restrictBetweenCurrentCharts
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

variable (magic : ∀ t, CarrierMagic (A.pass t)) (rowU : ∀ t, CarrierRowUnit (A.pass t))

include iso range magic in
/-- The inverse of `P` carries the coproduct of `A`. -/
theorem rowPass_copyNatural :
    MatrixPassNatural (rowPass F sL sR nL nR A E)ᴴ
      (successiveCablePassage (rowPass F sL sR nL nR A E)ᴴ (rowPass F sL sR nL nR A E)ᴴ)
      (coordinateCopy (C := R)) := by
  refine copyNatural_of_columnProduct _ ?_
  rw [rowPass_adjoint_eq]
  refine columnProduct_restrict E iso _ ?_ ?_
  · exact (columnProduct_adjoint_iff _).mpr (carrierMagic_successive _ _
      (carrierMagic_orderedCable _ (magic sL) _) (carrierMagic_orderedCable _ (magic sR) _))
  · refine block_comm_of_carried _ _ ?_
    have h := congrArg Matrix.conjTranspose (rowCable_comm F sL sR nL nR A)
    have k1 : (numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix R R ℂ))ᴴ = numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix R R ℂ) := by
      rw [Matrix.conjTranspose_kronecker (numProj2 F sL sR nL nR) (1 : Matrix R R ℂ), numProj2_adjoint,
        Matrix.conjTranspose_one]
    have k2 : ((1 : Matrix R R ℂ) ⊗ₖ numProj2 F sL sR nL nR)ᴴ = (1 : Matrix R R ℂ) ⊗ₖ numProj2 F sL sR nL nR := by
      rw [Matrix.conjTranspose_kronecker (1 : Matrix R R ℂ) (numProj2 F sL sR nL nR), numProj2_adjoint,
        Matrix.conjTranspose_one]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, k1, k2] at h
    rw [range]
    exact h.symm

include iso rowU in
/-- The inverse of `P` carries the unit `𝟙` of `A` across. -/
theorem rowPass_rowUnitNatural :
    MatrixPassNatural unitCarrierPassage (rowPass F sL sR nL nR A E)ᴴ (onesCol R) := by
  refine unitNatural_of_rowUnit _ ?_
  rw [rowPass_adjoint_eq]
  exact rowUnit_restrict E iso _ ((rowUnit_adjoint_iff _).mpr (carrierRowUnit_successive _ _
    (carrierRowUnit_orderedCable _ (rowU sL) _) (carrierRowUnit_orderedCable _ (rowU sR) _)))

include iso range exch magic rowU in
/-- **`M_L` is a special dagger Frobenius algebra** with the unit `𝟙 ⊗ 1_N`. -/
theorem rowMul_sdf :
    SpecialDaggerFrobeniusMatrix (rowMul F sL sR nL nR A E) (rowUnit F sL sR nL nR E) 1 := by
  have u := rowPass_unitary F sL sR nL nR A E iso range
  have natA := (rowPass_mulNatural F sL sR nL nR A E iso range exch).adjoint
    (successiveCablePassage_unitary _ _ u.1 u.2 u.1 u.2).2 u.1
  have h := opened_specialDaggerFrobenius (coordinateCopy (C := R))ᴴ (rowPass F sL sR nL nR A E)ᴴ
    (numProdC F sL sR nL nR E) (onesCol R) (numUnitC F sL sR nL nR E) coordinateCopy_specialDaggerFrobenius
    (numProdC_sdf F sL sR nL nR E iso range) (by rw [Matrix.conjTranspose_conjTranspose]; exact u.2)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact u.1)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact rowPass_copyNatural F sL sR nL nR A E iso range magic)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact natA)
    (rowPass_rowUnitNatural F sL sR nL nR A E iso rowU)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact rowPass_unitNatural F sL sR nL nR A E iso range)
  rwa [Matrix.conjTranspose_conjTranspose] at h

include iso range in
/-- `‖1_N‖² = dim N` in the coordinates `E`. -/
theorem numUnitC_normSq :
    ((numUnitC F sL sR nL nR E)ᴴ * numUnitC F sL sR nL nR E) () () = (l : ℂ) := by
  have hu := numUnit2_supported F sL sR nL nR
  have hadj := numProj2_adjoint F sL sR nL nR
  have e : (numUnitC F sL sR nL nR E)ᴴ * numUnitC F sL sR nL nR E =
      (numUnit2 F sL sR nL nR)ᴴ * numUnit2 F sL sR nL nR := by
    unfold numUnitC
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc E,
      range, hu]
  have tr : (numProj2 F sL sR nL nR).trace = (l : ℂ) := by
    rw [← range, Matrix.trace_mul_comm, iso, Matrix.trace_one, Fintype.card_fin]
  rw [e, numUnit2_normSq, ← trace_eq_rank_of_idem' (numProj2_idem F sL sR nL nR), tr]

include iso range exch magic rowU in
/-- **`M_L` satisfies the three hypotheses of an algebra in standard form**: `m m^* = 1`; the adjoint
of every left multiplication is a left multiplication; `‖1‖² = dim M_L`. -/
theorem rowMul_standardForm :
    rowMul F sL sR nL nR A E * (rowMul F sL sR nL nR A E)ᴴ = 1 ∧
      (∀ x : Matrix (R × Fin l) Unit ℂ, ∃ x' : Matrix (R × Fin l) Unit ℂ,
        frobeniusLeftAction (rowMul F sL sR nL nR A E) x' = (frobeniusLeftAction (rowMul F sL sR nL nR A E) x)ᴴ) ∧
      ((rowUnit (R := R) F sL sR nL nR E)ᴴ * rowUnit (R := R) F sL sR nL nR E) () () =
        (Fintype.card (R × Fin l) : ℂ) := by
  have laws := rowMul_sdf F sL sR nL nR A E iso range exch magic rowU
  refine ⟨laws.special, fun x => ⟨frobeniusPointAdjoint (rowMul F sL sR nL nR A E) (rowUnit (R := R) F sL sR nL nR E) x,
    frobeniusLeftAction_adjoint_point x laws Matrix.conjTranspose_one (Matrix.one_mul _)
      (by rw [Matrix.one_kronecker_one, Matrix.mul_one]) (by rw [Matrix.one_kronecker_one, Matrix.mul_one])⟩, ?_⟩
  rw [columnTensor_unitNormSq, numUnitC_normSq F sL sR nL nR E iso range, Fintype.card_prod, Fintype.card_fin]
  simp [Matrix.mul_apply, onesCol]

include iso range in
/-- `P` carries `1_N` across, in entries: `∑_g 1_N(g) P((s, y'), (g, r')) = [s = r'] 1_N(y')`. -/
theorem rowPass_unit_apply (s r' : R) (y' : Fin l) :
    ∑ g, numUnitC F sL sR nL nR E g () * rowPass F sL sR nL nR A E (s, y') (g, r') =
      if s = r' then numUnitC F sL sR nL nR E y' () else 0 := by
  have h := congrFun (congrFun (rowPass_unitNatural F sL sR nL nR A E iso range) (s, y')) ((), r')
  generalize rowPass F sL sR nL nR A E = P at h ⊢
  generalize numUnitC F sL sR nL nR E = u at h ⊢
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    unitCarrierPassage, Matrix.submatrix_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.univ_punit,
    Finset.sum_singleton] at h
  rw [← h]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

include iso range rowU in
/-- `P` carries `𝟙` across: `∑_{r'} P((s, y'), (g, r')) = [y' = g]`. -/
theorem rowPass_ones_apply (s : R) (y' g : Fin l) :
    ∑ r', rowPass F sL sR nL nR A E (s, y') (g, r') = if y' = g then 1 else 0 := by
  have u := rowPass_unitary F sL sR nL nR A E iso range
  have hU : RowUnit (rowPass F sL sR nL nR A E)ᴴ := by
    rw [rowPass_adjoint_eq]
    exact rowUnit_restrict E iso _ ((rowUnit_adjoint_iff _).mpr (carrierRowUnit_successive _ _
      (carrierRowUnit_orderedCable _ (rowU sL) _) (carrierRowUnit_orderedCable _ (rowU sR) _)))
  generalize rowPass F sL sR nL nR A E = P at u hU ⊢
  have back : Pᴴ *ᵥ (fun q : R × Fin l => if q.2 = g then (1 : ℂ) else 0) =
      fun q : Fin l × R => if q.1 = g then (1 : ℂ) else 0 := by
    funext ⟨y, r⟩
    have h := congrFun (congrFun (hU r) y) g
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply] at h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← h]
  have fwd := congrArg (fun v => P *ᵥ v) back
  simp only [Matrix.mulVec_mulVec, u.2, Matrix.one_mulVec] at fwd
  have e := congrFun fwd (s, y')
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  exact e.symm

include iso range in
theorem numProdC_left_apply (g₀ g' : Fin l) :
    ∑ y', numProdC F sL sR nL nR E g₀ (y', g') * numUnitC F sL sR nL nR E y' () = if g₀ = g' then 1 else 0 := by
  have h := congrFun (congrFun (numProdC_sdf F sL sR nL nR E iso range).leftUnit g₀) g'
  generalize numProdC F sL sR nL nR E = M at h ⊢
  generalize numUnitC F sL sR nL nR E = u at h ⊢
  simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, Fintype.univ_punit, Finset.sum_singleton, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [← h]

include iso range in
theorem numProdC_right_apply (g₀ y' : Fin l) :
    ∑ g', numProdC F sL sR nL nR E g₀ (y', g') * numUnitC F sL sR nL nR E g' () = if g₀ = y' then 1 else 0 := by
  have h := congrFun (congrFun (numProdC_sdf F sL sR nL nR E iso range).rightUnit g₀) y'
  generalize numProdC F sL sR nL nR E = M at h ⊢
  generalize numUnitC F sL sR nL nR E = u at h ⊢
  simp only [Matrix.mul_apply, insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, Fintype.univ_punit, Finset.sum_singleton, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  rw [← h]
  simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

include iso range in
/-- **(15.fourmult), first**: `L_{f ⊗ 1} = M_f ⊗ 1`. -/
theorem rowMul_leftMul_function (f : Matrix R Unit ℂ) :
    frobeniusLeftAction (rowMul F sL sR nL nR A E) (columnTensor f (numUnitC F sL sR nL nR E)) =
      frobeniusLeftAction (coordinateCopy (C := R))ᴴ f ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
  have hU := rowPass_unit_apply F sL sR nL nR A E iso range
  have hL := numProdC_left_apply F sL sR nL nR E iso range
  unfold rowMul frobeniusLeftAction
  generalize rowPass F sL sR nL nR A E = P at hU ⊢
  generalize numProdC F sL sR nL nR E = M at hL ⊢
  generalize numUnitC F sL sR nL nR E = u at hU hL ⊢
  ext ⟨r₀, g₀⟩ ⟨r', g'⟩
  simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, openedMul, Matrix.of_apply, columnTensor_apply,
    coordinateCopy, Matrix.conjTranspose_apply, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one, star_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  have e : ∑ g, (∑ y', P (r₀, y') (g, r') * M g₀ (y', g')) * (f r₀ () * u g ()) =
      f r₀ () * ∑ y', M g₀ (y', g') * ∑ g, u g () * P (r₀, y') (g, r') := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun g _ => by ring
  rw [e]
  simp only [hU]
  by_cases h : r₀ = r'
  · subst h
    simp only [if_true, hL]
    split_ifs <;> simp
  · simp [h, Ne.symm h]

include iso range rowU in
/-- **(15.fourmult), second**: `R_{𝟙 ⊗ η} = 1 ⊗ R_η`. -/
theorem rowMul_rightMul_numbering (η : Matrix (Fin l) Unit ℂ) :
    rowMul F sL sR nL nR A E * insertRightUnit (columnTensor (onesCol R) η) =
      (1 : Matrix R R ℂ) ⊗ₖ (numProdC F sL sR nL nR E * insertRightUnit η) := by
  have hO := rowPass_ones_apply F sL sR nL nR A E iso range rowU
  unfold rowMul
  generalize rowPass F sL sR nL nR A E = P at hO ⊢
  generalize numProdC F sL sR nL nR E = M
  ext ⟨r₀, g₀⟩ ⟨r, g⟩
  simp only [Matrix.mul_apply, insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, openedMul, Matrix.of_apply, columnTensor_apply, onesCol,
    coordinateCopy, Matrix.conjTranspose_apply, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one, star_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  have e : ∑ x, ∑ x₁, (∑ x₂, P (r₀, x₂) (g, x) * M g₀ (x₂, x₁)) * η x₁ () = ∑ x₁, M g₀ (g, x₁) * η x₁ () := by
    have h1 : ∀ x₁, ∑ x, (∑ x₂, P (r₀, x₂) (g, x) * M g₀ (x₂, x₁)) * η x₁ () = M g₀ (g, x₁) * η x₁ () := by
      intro x₁
      calc ∑ x, (∑ x₂, P (r₀, x₂) (g, x) * M g₀ (x₂, x₁)) * η x₁ ()
          = ∑ x₂, (∑ x, P (r₀, x₂) (g, x)) * (M g₀ (x₂, x₁) * η x₁ ()) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x _ => by ring
        _ = M g₀ (g, x₁) * η x₁ () := by
            simp only [hO, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₁ _ => h1 x₁
  rw [e]
  by_cases h : r = r₀
  · subst h; simp
  · simp [h, Ne.symm h]

include iso range exch in
/-- **(15.fourmult), third**: `L_{𝟙 ⊗ η} P = P (L_η ⊗ 1)`, so `L_{𝟙 ⊗ η} = P (L_η ⊗ 1) P^*`. -/
theorem rowMul_leftMul_numbering (η : Matrix (Fin l) Unit ℂ) :
    frobeniusLeftAction (rowMul F sL sR nL nR A E) (columnTensor (onesCol R) η) =
      rowPass F sL sR nL nR A E * (frobeniusLeftAction (numProdC F sL sR nL nR E) η ⊗ₖ (1 : Matrix R R ℂ)) *
        (rowPass F sL sR nL nR A E)ᴴ := by
  have u := rowPass_unitary F sL sR nL nR A E iso range
  have hM := rowPass_mulNatural F sL sR nL nR A E iso range exch
  suffices key : frobeniusLeftAction (rowMul F sL sR nL nR A E) (columnTensor (onesCol R) η) *
      rowPass F sL sR nL nR A E =
      rowPass F sL sR nL nR A E * (frobeniusLeftAction (numProdC F sL sR nL nR E) η ⊗ₖ (1 : Matrix R R ℂ)) by
    rw [← key, Matrix.mul_assoc, u.2, Matrix.mul_one]
  unfold rowMul frobeniusLeftAction
  unfold MatrixPassNatural at hM
  generalize rowPass F sL sR nL nR A E = P at hM ⊢
  generalize numProdC F sL sR nL nR E = M at hM ⊢
  ext ⟨r₀, g₀⟩ ⟨b, r'⟩
  have h : ∀ g, (P * (M ⊗ₖ (1 : Matrix R R ℂ))) (r₀, g₀) ((g, b), r') =
      (((1 : Matrix R R ℂ) ⊗ₖ M) * successiveCablePassage P P) (r₀, g₀) ((g, b), r') :=
    fun g => congrFun (congrFun hM (r₀, g₀)) ((g, b), r')
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    successiveCablePassage, passageBlock, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, openedMul, Matrix.of_apply, columnTensor_apply, onesCol,
    coordinateCopy, Matrix.conjTranspose_apply, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one, star_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  have rhs : ∑ x, P (r₀, g₀) (x, r') * ∑ x₁, M x (x₁, b) * η x₁ () =
      ∑ g, η g () * ∑ x, P (r₀, g₀) (x, r') * M x (g, b) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => by ring
  rw [rhs]
  simp only [h]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum4_reorder]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y₁ _ =>
    Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun r₁ _ => ?_
  ring

include iso range magic in
/-- `P` has the carrier column law: the coproduct of `A` passes it. -/
theorem rowPass_carrierMagic : CarrierMagic (rowPass F sL sR nL nR A E) := by
  refine (columnProduct_adjoint_iff _).mp ?_
  rw [rowPass_adjoint_eq]
  refine columnProduct_restrict E iso _ ?_ ?_
  · exact (columnProduct_adjoint_iff _).mpr (carrierMagic_successive _ _
      (carrierMagic_orderedCable _ (magic sL) _) (carrierMagic_orderedCable _ (magic sR) _))
  · refine block_comm_of_carried _ _ ?_
    have h := congrArg Matrix.conjTranspose (rowCable_comm F sL sR nL nR A)
    have k1 : (numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix R R ℂ))ᴴ = numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix R R ℂ) := by
      rw [Matrix.conjTranspose_kronecker (numProj2 F sL sR nL nR) (1 : Matrix R R ℂ), numProj2_adjoint,
        Matrix.conjTranspose_one]
    have k2 : ((1 : Matrix R R ℂ) ⊗ₖ numProj2 F sL sR nL nR)ᴴ = (1 : Matrix R R ℂ) ⊗ₖ numProj2 F sL sR nL nR := by
      rw [Matrix.conjTranspose_kronecker (1 : Matrix R R ℂ) (numProj2 F sL sR nL nR), numProj2_adjoint,
        Matrix.conjTranspose_one]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, k1, k2] at h
    rw [range]
    exact h.symm

include iso range magic in
/-- **(15.fourmult), fourth**: `R_{f ⊗ 1} P = P (1 ⊗ M_f)`, so `R_{f ⊗ 1} = P (1 ⊗ M_f) P^*`. -/
theorem rowMul_rightMul_function (f : Matrix R Unit ℂ) :
    rowMul F sL sR nL nR A E * insertRightUnit (columnTensor f (numUnitC F sL sR nL nR E)) =
      rowPass F sL sR nL nR A E *
        ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ frobeniusLeftAction (coordinateCopy (C := R))ᴴ f) *
          (rowPass F sL sR nL nR A E)ᴴ := by
  have u := rowPass_unitary F sL sR nL nR A E iso range
  have hR := numProdC_right_apply F sL sR nL nR E iso range
  have cm := rowPass_carrierMagic F sL sR nL nR A E iso range magic
  suffices key : rowMul F sL sR nL nR A E * insertRightUnit (columnTensor f (numUnitC F sL sR nL nR E)) *
      rowPass F sL sR nL nR A E =
      rowPass F sL sR nL nR A E * ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ frobeniusLeftAction (coordinateCopy (C := R))ᴴ f) by
    rw [← key, Matrix.mul_assoc, u.2, Matrix.mul_one]
  unfold rowMul frobeniusLeftAction
  generalize rowPass F sL sR nL nR A E = P at cm ⊢
  generalize numProdC F sL sR nL nR E = M at hR ⊢
  generalize numUnitC F sL sR nL nR E = w at hR ⊢
  ext ⟨r₀, g₀⟩ ⟨b, r'⟩
  have h := fun r'' => cm b g₀ r₀ r' r''
  simp only [Matrix.mul_apply, insertRightUnit, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, openedMul, Matrix.of_apply, columnTensor_apply,
    coordinateCopy, Matrix.conjTranspose_apply, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one, star_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  simp only [passageBlock] at h
  have inner : ∀ g r'', ∑ g'', (∑ y', P (r₀, y') (g, r'') * M g₀ (y', g'')) * (f r'' () * w g'' ()) =
      P (r₀, g₀) (g, r'') * f r'' () := by
    intro g r''
    calc ∑ g'', (∑ y', P (r₀, y') (g, r'') * M g₀ (y', g'')) * (f r'' () * w g'' ())
        = ∑ y', P (r₀, y') (g, r'') * f r'' () * ∑ g'', M g₀ (y', g'') * w g'' () := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun g'' _ => by ring
      _ = _ := by
          simp only [hR, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [inner]
  calc ∑ g, (∑ r'', P (r₀, g₀) (g, r'') * f r'' ()) * P (r₀, g) (b, r')
      = ∑ r'', f r'' () * ∑ g, P (r₀, g) (b, r') * P (r₀, g₀) (g, r'') := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r'' _ => Finset.sum_congr rfl fun g _ => by ring
    _ = _ := by
        simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring

include iso range rowU in
/-- The inverse of `P` carries `𝟙 ⊗ x` to `x ⊗ 𝟙`, and `P` carries `x ⊗ 𝟙` to `𝟙 ⊗ x`. -/
theorem rowPass_ones_vector (x : Matrix (Fin l) Unit ℂ) :
    (rowPass F sL sR nL nR A E)ᴴ * columnTensor (onesCol R) x = columnTensor x (onesCol R) ∧
      rowPass F sL sR nL nR A E * columnTensor x (onesCol R) = columnTensor (onesCol R) x := by
  have u := rowPass_unitary F sL sR nL nR A E iso range
  have hU : RowUnit (rowPass F sL sR nL nR A E)ᴴ := by
    rw [rowPass_adjoint_eq]
    exact rowUnit_restrict E iso _ ((rowUnit_adjoint_iff _).mpr (carrierRowUnit_successive _ _
      (carrierRowUnit_orderedCable _ (rowU sL) _) (carrierRowUnit_orderedCable _ (rowU sR) _)))
  generalize rowPass F sL sR nL nR A E = P at u hU ⊢
  have back : Pᴴ * columnTensor (onesCol R) x = columnTensor x (onesCol R) := by
    ext ⟨y, r⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, onesCol, Matrix.of_apply, one_mul,
      mul_one]
    have e : ∀ g, ∑ r', Pᴴ (y, r) (r', g) = if y = g then 1 else 0 := by
      intro g
      have h := congrFun (congrFun (hU r) y) g
      simpa [Matrix.sum_apply, passageBlock, Matrix.one_apply] using h
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine ⟨back, ?_⟩
  rw [← back, ← Matrix.mul_assoc, u.2, Matrix.one_mul]

include iso range exch magic rowU in
/-- **The maps `f ↦ f ⊗ 1_N` and `η ↦ 𝟙 ⊗ η` are homomorphisms.** -/
theorem rowMul_homs (f f' : Matrix R Unit ℂ) (η η' : Matrix (Fin l) Unit ℂ) :
    rowMul F sL sR nL nR A E * columnTensor (columnTensor f (numUnitC F sL sR nL nR E))
        (columnTensor f' (numUnitC F sL sR nL nR E)) =
      columnTensor ((coordinateCopy (C := R))ᴴ * columnTensor f f') (numUnitC F sL sR nL nR E) ∧
    rowMul F sL sR nL nR A E * columnTensor (columnTensor (onesCol R) η) (columnTensor (onesCol R) η') =
      columnTensor (onesCol R) (numProdC F sL sR nL nR E * columnTensor η η') := by
  constructor
  · rw [mul_columnTensor_eq_leftAction, rowMul_leftMul_function F sL sR nL nR A E iso range,
      kronecker_mul_columnTensor, Matrix.one_mul, ← mul_columnTensor_eq_leftAction]
  · have hv := rowPass_ones_vector F sL sR nL nR A E iso range rowU
    rw [mul_columnTensor_eq_leftAction, rowMul_leftMul_numbering F sL sR nL nR A E iso range exch,
      Matrix.mul_assoc, (hv η').1, Matrix.mul_assoc, kronecker_mul_columnTensor, Matrix.one_mul,
      (hv _).2, ← mul_columnTensor_eq_leftAction]

include iso range exch magic rowU in
/-- **Lemma 15.15 (row functions with a numbering)**: on `M_L = A ⊗ N` the product `m` is associative
with the unit `𝟙 ⊗ 1_N`; the maps `f ↦ f ⊗ 1_N` and `η ↦ 𝟙 ⊗ η` are homomorphisms; the
multiplications by these elements are (15.fourmult),
`L_{f ⊗ 1} = M_f ⊗ 1`, `R_{𝟙 ⊗ η} = 1 ⊗ R_η`, `L_{𝟙 ⊗ η} = P (L_η ⊗ 1) P^*`, `R_{f ⊗ 1} = P (1 ⊗ M_f) P^*`;
and `M_L` satisfies the three hypotheses of an algebra in standard form. -/
theorem row_functions_numbering :
    (rowMul F sL sR nL nR A E * multiplyFirstPair (rowMul F sL sR nL nR A E) =
        rowMul F sL sR nL nR A E * ((1 : Matrix (R × Fin l) (R × Fin l) ℂ) ⊗ₖ rowMul F sL sR nL nR A E) ∧
      rowMul F sL sR nL nR A E * insertLeftUnit (rowUnit (R := R) F sL sR nL nR E) = 1 ∧
      rowMul F sL sR nL nR A E * insertRightUnit (rowUnit (R := R) F sL sR nL nR E) = 1) ∧
    (∀ (f f' : Matrix R Unit ℂ) (η η' : Matrix (Fin l) Unit ℂ),
      rowMul F sL sR nL nR A E * columnTensor (columnTensor f (numUnitC F sL sR nL nR E))
          (columnTensor f' (numUnitC F sL sR nL nR E)) =
        columnTensor ((coordinateCopy (C := R))ᴴ * columnTensor f f') (numUnitC F sL sR nL nR E) ∧
      rowMul F sL sR nL nR A E * columnTensor (columnTensor (onesCol R) η) (columnTensor (onesCol R) η') =
        columnTensor (onesCol R) (numProdC F sL sR nL nR E * columnTensor η η')) ∧
    (∀ f : Matrix R Unit ℂ,
      frobeniusLeftAction (rowMul F sL sR nL nR A E) (columnTensor f (numUnitC F sL sR nL nR E)) =
        frobeniusLeftAction (coordinateCopy (C := R))ᴴ f ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)) ∧
    (∀ η : Matrix (Fin l) Unit ℂ,
      rowMul F sL sR nL nR A E * insertRightUnit (columnTensor (onesCol R) η) =
        (1 : Matrix R R ℂ) ⊗ₖ (numProdC F sL sR nL nR E * insertRightUnit η)) ∧
    (∀ η : Matrix (Fin l) Unit ℂ,
      frobeniusLeftAction (rowMul F sL sR nL nR A E) (columnTensor (onesCol R) η) =
        rowPass F sL sR nL nR A E * (frobeniusLeftAction (numProdC F sL sR nL nR E) η ⊗ₖ (1 : Matrix R R ℂ)) *
          (rowPass F sL sR nL nR A E)ᴴ) ∧
    (∀ f : Matrix R Unit ℂ,
      rowMul F sL sR nL nR A E * insertRightUnit (columnTensor f (numUnitC F sL sR nL nR E)) =
        rowPass F sL sR nL nR A E *
          ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ frobeniusLeftAction (coordinateCopy (C := R))ᴴ f) *
            (rowPass F sL sR nL nR A E)ᴴ) ∧
    type_of% (rowMul_standardForm F sL sR nL nR A E iso range exch magic rowU) := by
  have laws := rowMul_sdf F sL sR nL nR A E iso range exch magic rowU
  exact ⟨⟨laws.assoc, laws.leftUnit, laws.rightUnit⟩,
    fun f f' η η' => rowMul_homs F sL sR nL nR A E iso range exch magic rowU f f' η η',
    rowMul_leftMul_function F sL sR nL nR A E iso range,
    rowMul_rightMul_numbering F sL sR nL nR A E iso range rowU,
    rowMul_leftMul_numbering F sL sR nL nR A E iso range exch,
    rowMul_rightMul_function F sL sR nL nR A E iso range magic,
    rowMul_standardForm F sL sR nL nR A E iso range exch magic rowU⟩

end Rows

/-! ### The functions on the rows of the matrices of the shores -/

section Shores

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **Lemma 15.15 at the matrices of the shores** (`W` of finite type): for the leg `L_0` of the functions
on the rows (`M.AL`), passed by the two coarse label wires, and every orthonormal coordinates `E` of the
algebra of numberings `N`, the algebra `M_L = L_0 ⊗ N` has the properties of Lemma 15.15; coordinates
`E` exist. -/
theorem row_functions_numbering_rows (M : pair.ShoreMatrices C finite charts) (nL nR : ℕ) :
    (∃ (l : ℕ) (E : Matrix (((Fin (nL + 2) → (outerCodeFamily _ _ M.hL M.hR).X false)) ×
        (Fin (nR + 2) → (outerCodeFamily _ _ M.hL M.hR).X true)) (Fin l) ℂ),
      Eᴴ * E = 1 ∧ E * Eᴴ = numProj2 (outerCodeFamily _ _ M.hL M.hR) false true nL nR) ∧
    ∀ (l : ℕ) (E : Matrix (((Fin (nL + 2) → (outerCodeFamily _ _ M.hL M.hR).X false)) ×
        (Fin (nR + 2) → (outerCodeFamily _ _ M.hL M.hR).X true)) (Fin l) ℂ)
      (iso : Eᴴ * E = 1) (range : E * Eᴴ = numProj2 (outerCodeFamily _ _ M.hL M.hR) false true nL nR),
      type_of% (row_functions_numbering (outerCodeFamily _ _ M.hL M.hR) false true nL nR M.AL E iso range rfl
        M.AL_magic M.AL_rowUnit) :=
  ⟨hermitianProjection_coordinates _ (numProj2_idem _ false true nL nR) (numProj2_adjoint _ false true nL nR),
    fun _ E iso range => row_functions_numbering _ false true nL nR M.AL E iso range rfl M.AL_magic M.AL_rowUnit⟩

end Shores

end SymPlGH.Paper.Section15Steps
