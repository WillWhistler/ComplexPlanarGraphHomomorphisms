module

public import SymPlGH.Decision.Diagram.WordDecode

/-!
# Columns of opened words and their products

Section 43: for `a ∈ F(X)` and `b ∈ F(Y)`, `a ⋆ b ∈ F(XY)` is the image under the balanced
tensorator; the product is associative by the passage law and has unit `η`, and for bimodule maps
`(B ⊗_K C)(a ⋆ b) = B(a) ⋆ C(b)`. In a flat reading a column of an object is a flat column fixed by the
projection of the object (`IsCol`), and the product of two columns is their balanced Kronecker encoding
(`tensorEnc` with one literal coordinate on each side).

* `tensorEnc_fmul`: the balanced Kronecker encoding followed by a Kronecker product of matrices is the
  balanced encoding of the products;
* `read_tensorEnc`: a tensor product of maps acts factorwise, `(B ⊗ C)(a ⋆ b) = B a ⋆ C b`;
* `tensorEnc` is linear in each of its two encodings (`tensorEncL`, `tensorEncR`);
* `UnitL`, `UnitR`: the unitors of an object read `η ⋆ P_X` and `P_X ⋆ η` as its projection `P_X`; they pass to
  tensor products (`UnitL.tensor`, `UnitR.tensor`), and on a column they give `λ (η ⋆ a) = a`, `ρ (a ⋆ η) = a`
  and the inverse unitors (`UnitL.col`, `UnitL.col_inv`, `UnitR.col`, `UnitR.col_inv`); the right unitor
  intertwines the column `a ⋆ η` with `a` (`UnitR.intw`);
* `assoc_tensorEnc`, `assoc_inv_tensorEnc`: the associator and its inverse rebracket balanced Kronecker encodings.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Diagram

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} {r : FlatCat d}

/-! ### Products of encodings -/

/-- The tensor encoding of two encodings is boxed at the size of the tensor object by `n n'`. -/
theorem boxed_tensorEnc (X X' : C) (n n' : ℕ) (J J' : FM) :
    Boxed (r.osz (X ⊗ X')) (n * n') (tensorEnc r X X' n n' J J') :=
  boxed_fmul _ _ _ _ _

/-- The reading of a composite applied to a matrix. -/
theorem read_comp_fmul {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (v : FM) :
    fmul (r.osz Z) (r.osz X) n (r.read (f ≫ g)) v =
      fmul (r.osz Z) (r.osz Y) n (r.read g) (fmul (r.osz Y) (r.osz X) n (r.read f) v) := by
  rw [r.read_comp, mL, fmul_assoc]

/-- The balanced Kronecker encoding followed by a Kronecker product of matrices. -/
theorem tensorEnc_fmul (X X' : C) {n n' m m' : ℕ} (J J' U U' : FM) :
    fmul (r.osz (X ⊗ X')) (n * n') (m * m') (tensorEnc r X X' n n' J J') (fkron n m n' m' U U') =
      tensorEnc r X X' m m' (fmul (r.osz X) n m J U) (fmul (r.osz X') n' m' J' U') := by
  unfold tensorEnc
  rw [fmul_assoc, osz_tensor, fmul_fkron]

/-- **A tensor product of maps acts factorwise on a balanced Kronecker encoding**:
`(f ⊗ g)(J ⋆ J') = f J ⋆ g J'`. -/
theorem read_tensorEnc {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') {n n' : ℕ} (J J' : FM) :
    fmul (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (n * n') (r.read (f ⊗ₘ g)) (tensorEnc r X X' n n' J J') =
      tensorEnc r Y Y' n n' (fmul (r.osz Y) (r.osz X) n (r.read f) J)
        (fmul (r.osz Y') (r.osz X') n' (r.read g) J') := by
  have eX := osz_tensor (r := r) X X'
  have eY := osz_tensor (r := r) Y Y'
  unfold tensorEnc
  rw [read_mul_fP, r.read_tensor, mL, kL]
  simp only [← r.ol_tensor]
  change fmul (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (n * n')
      (fmul (r.osz (Y ⊗ Y')) (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (r.fP (r.ol (Y ⊗ Y')))
        (fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g)))
      (fkron (r.osz X) n (r.osz X') n' J J') = _
  rw [fmul_assoc, eX, eY, fmul_fkron, ← eY]

/-! ### Linearity -/

/-- The tensor encoding is additive in its first column. -/
theorem tensorEnc_add_left (X X' : C) (n n' : ℕ) (J₁ J₂ J' : FM) :
    tensorEnc r X X' n n' (J₁ + J₂) J' = tensorEnc r X X' n n' J₁ J' + tensorEnc r X X' n n' J₂ J' := by
  unfold tensorEnc
  rw [fkron_add_left, fmul_add_right]

/-- The tensor encoding is additive in its second column. -/
theorem tensorEnc_add_right (X X' : C) (n n' : ℕ) (J J₁' J₂' : FM) :
    tensorEnc r X X' n n' J (J₁' + J₂') = tensorEnc r X X' n n' J J₁' + tensorEnc r X X' n n' J J₂' := by
  unfold tensorEnc
  rw [fkron_add_right, fmul_add_right]

/-- The tensor encoding commutes with scalars in its first column. -/
theorem tensorEnc_smul_left (X X' : C) (n n' : ℕ) (a : ℂ) (J J' : FM) :
    tensorEnc r X X' n n' (a • J) J' = a • tensorEnc r X X' n n' J J' := by
  unfold tensorEnc
  rw [fkron_smul_left, fmul_smul_right]

/-- The tensor encoding commutes with scalars in its second column. -/
theorem tensorEnc_smul_right (X X' : C) (n n' : ℕ) (a : ℂ) (J J' : FM) :
    tensorEnc r X X' n n' J (a • J') = a • tensorEnc r X X' n n' J J' := by
  unfold tensorEnc
  rw [fkron_smul_right, fmul_smul_right]

variable (r) in
/-- The balanced Kronecker encoding with a fixed first encoding, as a linear map. -/
def tensorEncL (X X' : C) (n n' : ℕ) (J : FM) : FM →ₗ[ℂ] FM where
  toFun J' := tensorEnc r X X' n n' J J'
  map_add' _ _ := tensorEnc_add_right X X' n n' J _ _
  map_smul' _ _ := tensorEnc_smul_right X X' n n' _ J _

variable (r) in
/-- The balanced Kronecker encoding with a fixed second encoding, as a linear map. -/
def tensorEncR (X X' : C) (n n' : ℕ) (J' : FM) : FM →ₗ[ℂ] FM where
  toFun J := tensorEnc r X X' n n' J J'
  map_add' _ _ := tensorEnc_add_left X X' n n' _ _ J'
  map_smul' _ _ := tensorEnc_smul_left X X' n n' _ _ J'

/-- Left multiplication by a matrix, as a linear map. -/
def fmulL (rr n c : ℕ) (A : FM) : FM →ₗ[ℂ] FM where
  toFun B := fmul rr n c A B
  map_add' B B' := fmul_add_right rr n c A B B'
  map_smul' a B := fmul_smul_right rr n c a A B

/-- Left multiplication by a matrix distributes over finite sums. -/
theorem fmul_sum_right (rr n c : ℕ) (A : FM) {ι : Type*} (t : Finset ι) (B : ι → FM) :
    fmul rr n c A (∑ j ∈ t, B j) = ∑ j ∈ t, fmul rr n c A (B j) :=
  map_sum (fmulL rr n c A) B t

/-- Right multiplication by a matrix, as a linear map. -/
def fmulR (rr n c : ℕ) (B : FM) : FM →ₗ[ℂ] FM where
  toFun A := fmul rr n c A B
  map_add' A A' := fmul_add_left rr n c A A' B
  map_smul' a A := fmul_smul_left rr n c a A B

/-! ### Columns -/

variable (r) in
/-- **A column of an object**: one literal coordinate, fixed by the projection of the object. -/
structure IsCol (X : C) (v : FM) : Prop where
  boxed : Boxed (r.osz X) 1 v
  fix : fmul (r.osz X) (r.osz X) 1 (r.fP (r.ol X)) v = v

/-- Columns fixed by the projection are closed under addition. -/
theorem IsCol.add {X : C} {v w : FM} (hv : IsCol r X v) (hw : IsCol r X w) : IsCol r X (v + w) :=
  ⟨hv.boxed.add hw.boxed, by rw [fmul_add_right, hv.fix, hw.fix]⟩

/-- Columns fixed by the projection are closed under scalar multiplication. -/
theorem IsCol.smul {X : C} {v : FM} (a : ℂ) (hv : IsCol r X v) : IsCol r X (a • v) :=
  ⟨hv.boxed.smul a, by rw [fmul_smul_right, hv.fix]⟩

/-- The zero column is fixed by the projection. -/
theorem IsCol.zero (X : C) : IsCol r X 0 := ⟨boxed_zero _ _, fmul_zero_right _ _ _ _⟩

/-- The reading of a map sends columns to columns. -/
theorem IsCol.read {X Y : C} (f : X ⟶ Y) (v : FM) :
    IsCol r Y (fmul (r.osz Y) (r.osz X) 1 (r.read f) v) := by
  refine ⟨boxed_fmul _ _ _ _ _, ?_⟩
  rw [← fmul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  exact r.read_mul_id f

/-- The product of two columns is a column. -/
theorem IsCol.tensorEnc (X X' : C) (v v' : FM) : IsCol r (X ⊗ X') (tensorEnc r X X' 1 1 v v') := by
  have e : (1 : ℕ) * 1 = 1 := rfl
  refine ⟨(boxed_fmul _ _ _ _ _).mono rfl e, ?_⟩
  unfold SymPlGH.Decision.Diagram.tensorEnc
  rw [e, ← fmul_assoc, fP_idem]

/-! ### Unit laws -/

/-- The projection of an object is boxed at its size. -/
theorem fProgram_boxed (X : C) : Boxed (r.osz X) (r.osz X) (r.fP (r.ol X)) := r.boxed_fP X

/-- The tensor encoding of the two flat projections is the flat projection of the tensor. -/
theorem tensorEnc_fP (Y Z : C) :
    tensorEnc r Y Z (r.osz Y) (r.osz Z) (r.fP (r.ol Y)) (r.fP (r.ol Z)) = r.fP (r.ol (Y ⊗ Z)) := by
  unfold tensorEnc
  rw [← osz_tensor]
  exact fProgram_tensor_absorb Y Z

variable (r) in
/-- **The left unit law at an object**: its left unitor reads `η ⋆ P_X` as the projection `P_X`. -/
def UnitL (η : FM) (X : C) : Prop :=
  Intw r (1 * r.osz X) (r.osz X) (tensorEnc r (𝟙_ C) X 1 (r.osz X) η (r.fP (r.ol X))) (r.fP (r.ol X))
    (λ_ X).hom (fid (r.osz X))

variable (r) in
/-- **The right unit law at an object**: its right unitor reads `P_X ⋆ η` as the projection `P_X`. -/
def UnitR (η : FM) (X : C) : Prop :=
  Intw r (r.osz X * 1) (r.osz X) (tensorEnc r X (𝟙_ C) (r.osz X) 1 (r.fP (r.ol X)) η) (r.fP (r.ol X))
    (ρ_ X).hom (fid (r.osz X))

/-- **The left unit law passes to tensor products** from the first factor. -/
theorem UnitL.tensor {η : FM} (hη : fmul (r.osz (𝟙_ C)) (r.osz (𝟙_ C)) 1 (r.fP (r.ol (𝟙_ C))) η = η)
    {Y : C} (hY : UnitL r η Y) (Z : C) : UnitL r η (Y ⊗ Z) := by
  have h := Intw.lunitor_tensor (r := r) (Y := Y) (Z := Z) (nY := r.osz Y) (nZ := r.osz Z)
    (JY := r.fP (r.ol Y)) (JZ := r.fP (r.ol Z)) hη (fProgram_boxed Z) (fP_idem Z) hY
  rw [tensorEnc_fP, ← osz_tensor] at h
  exact h

/-- **The right unit law passes to tensor products** from the last factor. -/
theorem UnitR.tensor {η : FM} (hη : fmul (r.osz (𝟙_ C)) (r.osz (𝟙_ C)) 1 (r.fP (r.ol (𝟙_ C))) η = η)
    (X : C) {Y : C} (hY : UnitR r η Y) : UnitR r η (X ⊗ Y) := by
  have h := Intw.runitor_tensor (r := r) (X := X) (Y := Y) (nX := r.osz X) (nY := r.osz Y)
    (JX := r.fP (r.ol X)) (JY := r.fP (r.ol Y)) hη (fProgram_boxed X) (fP_idem X) hY
  rw [tensorEnc_fP, ← osz_tensor] at h
  exact h

/-- `η ⋆ a` as the encoding `η ⋆ P_X` followed by the column. -/
theorem tensorEnc_unit_left {η : FM} (hηb : Boxed (r.osz (𝟙_ C)) 1 η) {X : C} {v : FM} (hv : IsCol r X v) :
    fmul (r.osz (𝟙_ C ⊗ X)) (r.osz X) 1 (tensorEnc r (𝟙_ C) X 1 (r.osz X) η (r.fP (r.ol X))) v =
      tensorEnc r (𝟙_ C) X 1 1 η v := by
  have e := tensorEnc_fmul (r := r) (𝟙_ C) X (n := 1) (n' := r.osz X) (m := 1) (m' := 1) η (r.fP (r.ol X))
    (fid 1) v
  rw [fmul_fid_right hηb, hv.fix, fkron_one_left hv.boxed] at e
  simpa only [Nat.one_mul] using e

/-- `a ⋆ η` as the encoding `P_X ⋆ η` followed by the column. -/
theorem tensorEnc_unit_right {η : FM} (hηb : Boxed (r.osz (𝟙_ C)) 1 η) {X : C} {v : FM} (hv : IsCol r X v) :
    fmul (r.osz (X ⊗ 𝟙_ C)) (r.osz X) 1 (tensorEnc r X (𝟙_ C) (r.osz X) 1 (r.fP (r.ol X)) η) v =
      tensorEnc r X (𝟙_ C) 1 1 v η := by
  have e := tensorEnc_fmul (r := r) X (𝟙_ C) (n := r.osz X) (n' := 1) (m := 1) (m' := 1) (r.fP (r.ol X)) η
    v (fid 1)
  rw [fmul_fid_right hηb, hv.fix, fkron_one_right hv.boxed] at e
  simpa only [Nat.mul_one] using e

/-- **The left unitor on a column**: `λ (η ⋆ a) = a`. -/
theorem UnitL.col {η : FM} (hηb : Boxed (r.osz (𝟙_ C)) 1 η) {X : C} (hX : UnitL r η X) {v : FM}
    (hv : IsCol r X v) :
    fmul (r.osz X) (r.osz (𝟙_ C ⊗ X)) 1 (r.read (λ_ X).hom) (tensorEnc r (𝟙_ C) X 1 1 η v) = v := by
  have h1 := hX.2.1
  simp only [Nat.one_mul] at h1
  rw [fmul_fid_right (fProgram_boxed X)] at h1
  rw [← tensorEnc_unit_left hηb hv, ← fmul_assoc, h1, hv.fix]

/-- **The inverse left unitor on a column**: `λ⁻¹ a = η ⋆ a`. -/
theorem UnitL.col_inv {η : FM} (hηb : Boxed (r.osz (𝟙_ C)) 1 η) {X : C} (hX : UnitL r η X) {v : FM}
    (hv : IsCol r X v) :
    fmul (r.osz (𝟙_ C ⊗ X)) (r.osz X) 1 (r.read (λ_ X).inv) v = tensorEnc r (𝟙_ C) X 1 1 η v := by
  have ha : r.read (λ_ X).inv = fadj (r.osz X) (r.osz (𝟙_ C ⊗ X)) (r.read (λ_ X).hom) := by
    rw [← d.adjoint_leftUnitor, r.read_adjoint]; rfl
  have hb : Boxed (r.osz (𝟙_ C ⊗ X)) (r.osz X) (tensorEnc r (𝟙_ C) X 1 (r.osz X) η (r.fP (r.ol X))) :=
    (boxed_fmul _ _ _ _ _).mono rfl (Nat.one_mul _)
  have h2 := hX.2.2
  simp only [Nat.one_mul] at h2
  rw [fadj_fid, fmul_fid_right hb, ← ha] at h2
  rw [← tensorEnc_unit_left hηb hv, ← h2, fmul_assoc, hv.fix]

/-- **The right unitor on a column**: `ρ (a ⋆ η) = a`. -/
theorem UnitR.col {η : FM} (hηb : Boxed (r.osz (𝟙_ C)) 1 η) {X : C} (hX : UnitR r η X) {v : FM}
    (hv : IsCol r X v) :
    fmul (r.osz X) (r.osz (X ⊗ 𝟙_ C)) 1 (r.read (ρ_ X).hom) (tensorEnc r X (𝟙_ C) 1 1 v η) = v := by
  have h1 := hX.2.1
  simp only [Nat.mul_one] at h1
  rw [fmul_fid_right (fProgram_boxed X)] at h1
  rw [← tensorEnc_unit_right hηb hv, ← fmul_assoc, h1, hv.fix]

/-- **The inverse right unitor on a column**: `ρ⁻¹ a = a ⋆ η`. -/
theorem UnitR.col_inv {η : FM} (hηb : Boxed (r.osz (𝟙_ C)) 1 η) {X : C} (hX : UnitR r η X) {v : FM}
    (hv : IsCol r X v) :
    fmul (r.osz (X ⊗ 𝟙_ C)) (r.osz X) 1 (r.read (ρ_ X).inv) v = tensorEnc r X (𝟙_ C) 1 1 v η := by
  have ha : r.read (ρ_ X).inv = fadj (r.osz X) (r.osz (X ⊗ 𝟙_ C)) (r.read (ρ_ X).hom) := by
    rw [← d.adjoint_rightUnitor, r.read_adjoint]; rfl
  have hb : Boxed (r.osz (X ⊗ 𝟙_ C)) (r.osz X) (tensorEnc r X (𝟙_ C) (r.osz X) 1 (r.fP (r.ol X)) η) :=
    (boxed_fmul _ _ _ _ _).mono rfl (Nat.mul_one _)
  have h2 := hX.2.2
  simp only [Nat.mul_one] at h2
  rw [fadj_fid, fmul_fid_right hb, ← ha] at h2
  rw [← tensorEnc_unit_right hηb hv, ← h2, fmul_assoc, hv.fix]

/-! ### Associativity -/

/-- **The associator on balanced Kronecker encodings**: `α ((J ⋆ J') ⋆ J'') = J ⋆ (J' ⋆ J'')`. -/
theorem assoc_tensorEnc (X Y Z : C) {nX nY nZ : ℕ} {JX JY JZ : FM}
    (hX : fmul (r.osz X) (r.osz X) nX (r.fP (r.ol X)) JX = JX)
    (hZ : fmul (r.osz Z) (r.osz Z) nZ (r.fP (r.ol Z)) JZ = JZ) :
    fmul (r.osz (X ⊗ (Y ⊗ Z))) (r.osz ((X ⊗ Y) ⊗ Z)) (nX * nY * nZ) (r.read (α_ X Y Z).hom)
      (tensorEnc r (X ⊗ Y) Z (nX * nY) nZ (tensorEnc r X Y nX nY JX JY) JZ) =
      tensorEnc r X (Y ⊗ Z) nX (nY * nZ) JX (tensorEnc r Y Z nY nZ JY JZ) := by
  have h := (Intw.assoc_p (r := r) (X := X) (Y := Y) (Z := Z) (nY := nY) (JY := JY) hX hZ).2.1
  rw [h, show nX * nY * nZ = nX * (nY * nZ) from Nat.mul_assoc _ _ _,
    fmul_fid_right (boxed_tensorEnc _ _ _ _ _ _)]

/-- **The inverse associator on balanced Kronecker encodings**: `α⁻¹ (J ⋆ (J' ⋆ J'')) = (J ⋆ J') ⋆ J''`. -/
theorem assoc_inv_tensorEnc (X Y Z : C) {nX nY nZ : ℕ} {JX JY JZ : FM}
    (hX : fmul (r.osz X) (r.osz X) nX (r.fP (r.ol X)) JX = JX)
    (hZ : fmul (r.osz Z) (r.osz Z) nZ (r.fP (r.ol Z)) JZ = JZ) :
    fmul (r.osz ((X ⊗ Y) ⊗ Z)) (r.osz (X ⊗ (Y ⊗ Z))) (nX * (nY * nZ)) (r.read (α_ X Y Z).inv)
      (tensorEnc r X (Y ⊗ Z) nX (nY * nZ) JX (tensorEnc r Y Z nY nZ JY JZ)) =
      tensorEnc r (X ⊗ Y) Z (nX * nY) nZ (tensorEnc r X Y nX nY JX JY) JZ := by
  have h := (Intw.assoc_p (r := r) (X := X) (Y := Y) (Z := Z) (nY := nY) (JY := JY) hX hZ).adjoint.2.1
  rw [d.adjoint_associator, Nat.mul_assoc nX nY nZ, fadj_fid] at h
  rw [h, fmul_fid_right ((boxed_tensorEnc _ _ _ _ _ _).mono rfl (Nat.mul_assoc _ _ _))]

/-- **The right unitor intertwines on a column**: it carries the column `a ⋆ η` of one literal coordinate
to `a`. -/
theorem UnitR.intw {η : FM} (hηb : Boxed (r.osz (𝟙_ C)) 1 η) {X : C} (hX : UnitR r η X) {v : FM}
    (hv : IsCol r X v) : Intw r 1 1 (tensorEnc r X (𝟙_ C) 1 1 v η) v (ρ_ X).hom (fid 1) := by
  have ha : fadj (r.osz X) (r.osz (X ⊗ 𝟙_ C)) (r.read (ρ_ X).hom) = r.read (ρ_ X).inv := by
    rw [← d.adjoint_rightUnitor, r.read_adjoint]; rfl
  refine ⟨boxed_fid 1, ?_, ?_⟩
  · rw [UnitR.col hηb hX hv, fmul_fid_right hv.boxed]
  · rw [ha, UnitR.col_inv hηb hX hv, fadj_fid,
      fmul_fid_right ((boxed_tensorEnc _ _ _ _ _ _).mono rfl (Nat.mul_one 1))]

end SymPlGH.Decision.Diagram
