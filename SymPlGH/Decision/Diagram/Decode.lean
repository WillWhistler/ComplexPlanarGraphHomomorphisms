module

public import SymPlGH.Decision.Compile.Bal.Read
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Decoded readings of a flat reading

See Section 43. An object `X` of a category with a flat reading is
**encoded** by an isometry `J` from `n` literal coordinates into its flat coordinates whose range
is fixed by the projection of `X` (`Encoded`). A map `f : X → Y` **intertwines** the encodings with
the literal matrix `t` (`Intw`) when `read f · J_X = J_Y · t` and `read f† · J_Y = J_X · t†`; then
`t = J_Y† · read f · J_X` is its decoded reading.

Intertwining maps are closed under composition, adjoints, linear combinations and, for encodings
of tensor products that are Kronecker products of the encodings of the factors, under tensor
products; identities and associators intertwine with identities (`Intw.comp`, `Intw.adjoint`,
`Intw.tensor`, `Intw.id`, `Intw.assoc`). A map whose reading is `J_Y · t · J_X†` intertwines with `t`
(`Intw.of_read`). So the decoded reading is a strict monoidal dagger functor on intertwining
maps.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Diagram

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} (r : FlatCat d)

/-- An encoding of `X`: an isometry from `n` literal coordinates whose range is fixed by the
projection of `X`. -/
structure Encoded (X : C) (n : ℕ) (J : FM) : Prop where
  boxed : Boxed (r.osz X) n J
  isom : fmul n (r.osz X) n (fadj (r.osz X) n J) J = fid n
  fix : fmul (r.osz X) (r.osz X) n (r.fP (r.ol X)) J = J

/-- `f` intertwines the encodings with the literal matrix `t`. -/
def Intw {X Y : C} (nX nY : ℕ) (JX JY : FM) (f : X ⟶ Y) (t : FM) : Prop :=
  Boxed nY nX t ∧
    fmul (r.osz Y) (r.osz X) nX (r.read f) JX = fmul (r.osz Y) nY nX JY t ∧
    fmul (r.osz X) (r.osz Y) nY (fadj (r.osz Y) (r.osz X) (r.read f)) JY =
      fmul (r.osz X) nX nY JX (fadj nY nX t)

variable {r}

/-- The projection of an object is self-adjoint. -/
theorem fProgram_selfAdjoint (X : C) :
    fadj (r.osz X) (r.osz X) (r.fP (r.ol X)) = r.fP (r.ol X) := by
  have h := r.read_adjoint (𝟙 X)
  rw [d.adjoint_id, r.read_id] at h
  exact h.symm

/-- The decoded reading of an intertwining map. -/
theorem Intw.decode {X Y : C} {nX nY : ℕ} {JX JY : FM} {f : X ⟶ Y} {t : FM}
    (h : Intw r nX nY JX JY f t) (hY : Encoded r Y nY JY) :
    fmul nY (r.osz Y) nX (fadj (r.osz Y) nY JY) (fmul (r.osz Y) (r.osz X) nX (r.read f) JX) = t := by
  rw [h.2.1, ← fmul_assoc, hY.isom, fmul_fid_left h.1]

/-- Intertwined pairs are closed under composition. -/
theorem Intw.comp {X Y Z : C} {nX nY nZ : ℕ} {JX JY JZ : FM} {f : X ⟶ Y} {g : Y ⟶ Z}
    {t s : FM} (hf : Intw r nX nY JX JY f t) (hg : Intw r nY nZ JY JZ g s) :
    Intw r nX nZ JX JZ (f ≫ g) (fmul nZ nY nX s t) := by
  refine ⟨boxed_fmul _ _ _ _ _, ?_, ?_⟩
  · rw [r.read_comp, mL, fmul_assoc, hf.2.1, ← fmul_assoc, hg.2.1, fmul_assoc]
  · rw [r.read_comp, mL, fadj_fmul, fmul_assoc, hg.2.2, ← fmul_assoc, hf.2.2, fmul_assoc,
      ← fadj_fmul]

/-- Intertwined pairs are closed under adjoints. -/
theorem Intw.adjoint {X Y : C} {nX nY : ℕ} {JX JY : FM} {f : X ⟶ Y} {t : FM}
    (h : Intw r nX nY JX JY f t) : Intw r nY nX JY JX (d.adjoint f) (fadj nY nX t) := by
  refine ⟨boxed_fadj _ _ _, ?_, ?_⟩
  · rw [r.read_adjoint]; exact h.2.2
  · rw [r.read_adjoint, aL, fadj_fadj (r.boxed f), fadj_fadj h.1]; exact h.2.1

/-- The identity of an encoded object is intertwined with the flat identity. -/
theorem Intw.id {X : C} {n : ℕ} {J : FM} (hX : Encoded r X n J) : Intw r n n J J (𝟙 X) (fid n) := by
  refine ⟨boxed_fid _, ?_, ?_⟩
  · rw [r.read_id, hX.fix, fmul_fid_right hX.boxed]
  · rw [r.read_id, fProgram_selfAdjoint, hX.fix, fadj_fid, fmul_fid_right hX.boxed]

/-- Intertwined pairs are closed under addition. -/
theorem Intw.add {X Y : C} {nX nY : ℕ} {JX JY : FM} {f g : X ⟶ Y} {t s : FM}
    (hf : Intw r nX nY JX JY f t) (hg : Intw r nX nY JX JY g s) :
    Intw r nX nY JX JY (f + g) (t + s) := by
  refine ⟨hf.1.add hg.1, ?_, ?_⟩
  · rw [r.read_add, fmul_add_left, hf.2.1, hg.2.1, fmul_add_right]
  · rw [r.read_add, fadj_add, fmul_add_left, hf.2.2, hg.2.2, fadj_add, fmul_add_right]

/-- Intertwined pairs are closed under scalar multiplication. -/
theorem Intw.smul {X Y : C} {nX nY : ℕ} {JX JY : FM} {f : X ⟶ Y} {t : FM} (c : ℂ)
    (hf : Intw r nX nY JX JY f t) : Intw r nX nY JX JY (c • f) (c • t) := by
  refine ⟨hf.1.smul c, ?_, ?_⟩
  · rw [r.read_smul, fmul_smul_left, hf.2.1, fmul_smul_right]
  · rw [r.read_smul, fadj_smul, fmul_smul_left, hf.2.2, fadj_smul, fmul_smul_right]

/-- A map whose reading is `J_Y · t · J_X†` intertwines with `t`. -/
theorem Intw.of_read {X Y : C} {nX nY : ℕ} {JX JY : FM} {f : X ⟶ Y} {t : FM}
    (hX : Encoded r X nX JX) (hY : Encoded r Y nY JY) (ht : Boxed nY nX t)
    (hf : r.read f = fmul (r.osz Y) nX (r.osz X) (fmul (r.osz Y) nY nX JY t) (fadj (r.osz X) nX JX)) :
    Intw r nX nY JX JY f t := by
  refine ⟨ht, ?_, ?_⟩
  · rw [hf, fmul_assoc, hX.isom, fmul_fid_right (boxed_fmul _ _ _ _ _)]
  · rw [hf, fadj_fmul, fadj_fmul, fadj_fadj hX.boxed, fmul_assoc, fmul_assoc, hY.isom,
      fmul_fid_right (boxed_fadj _ _ _)]

/-- The size of a tensor of objects is the product of the sizes. -/
theorem osz_tensor (X Y : C) : r.osz (X ⊗ Y) = r.osz X * r.osz Y := by
  simp only [FlatCat.osz, r.ol_tensor, szL_append]

/-- **Tensor products** of intertwining maps, for Kronecker encodings fixed by the projections. -/
theorem Intw.tensor {X Y X' Y' : C} {nX nY nX' nY' : ℕ} {JX JY JX' JY' : FM} {f : X ⟶ Y}
    {g : X' ⟶ Y'} {t s : FM} (hf : Intw r nX nY JX JY f t) (hg : Intw r nX' nY' JX' JY' g s)
    (hXX : fmul (r.osz (X ⊗ X')) (r.osz (X ⊗ X')) (nX * nX') (r.fP (r.ol (X ⊗ X')))
      (fkron (r.osz X) nX (r.osz X') nX' JX JX') = fkron (r.osz X) nX (r.osz X') nX' JX JX')
    (hYY : fmul (r.osz (Y ⊗ Y')) (r.osz (Y ⊗ Y')) (nY * nY') (r.fP (r.ol (Y ⊗ Y')))
      (fkron (r.osz Y) nY (r.osz Y') nY' JY JY') = fkron (r.osz Y) nY (r.osz Y') nY' JY JY') :
    Intw r (nX * nX') (nY * nY') (fkron (r.osz X) nX (r.osz X') nX' JX JX')
      (fkron (r.osz Y) nY (r.osz Y') nY' JY JY') (f ⊗ₘ g) (fkron nY nX nY' nX' t s) := by
  have eX := osz_tensor (r := r) X X'
  have eY := osz_tensor (r := r) Y Y'
  refine ⟨boxed_fkron _ _ _ _ _ _, ?_, ?_⟩
  · rw [r.read_tensor, mL, kL]
    simp only [← r.ol_tensor]
    change fmul (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (nX * nX')
      (fmul (r.osz (Y ⊗ Y')) (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (r.fP (r.ol (Y ⊗ Y')))
        (fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g)))
      (fkron (r.osz X) nX (r.osz X') nX' JX JX') = _
    rw [fmul_assoc, eX, eY, fmul_fkron, hf.2.1, hg.2.1, ← fmul_fkron, ← fmul_assoc, ← eY, hYY]
  · rw [r.read_tensor', mL, kL]
    simp only [← r.ol_tensor]
    change fmul (r.osz (X ⊗ X')) (r.osz (Y ⊗ Y')) (nY * nY')
      (fadj (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X'))
        (fmul (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (r.osz (X ⊗ X'))
          (fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g)) (r.fP (r.ol (X ⊗ X')))))
      (fkron (r.osz Y) nY (r.osz Y') nY' JY JY') = _
    rw [fadj_fmul, fProgram_selfAdjoint, fmul_assoc, eX, eY, fadj_fkron, fmul_fkron, hf.2.2, hg.2.2,
      ← fmul_fkron, ← fmul_assoc, ← eX, hXX, fadj_fkron]

/-- **Associators** intertwine with identities, for Kronecker encodings. -/
theorem Intw.assoc {X Y Z : C} {nX nY nZ : ℕ} {JX JY JZ : FM}
    (h : Encoded r (X ⊗ (Y ⊗ Z)) (nX * (nY * nZ))
      (fkron (r.osz X) nX (r.osz Y * r.osz Z) (nY * nZ) JX
        (fkron (r.osz Y) nY (r.osz Z) nZ JY JZ))) :
    Intw r ((nX * nY) * nZ) (nX * (nY * nZ))
      (fkron (r.osz X * r.osz Y) (nX * nY) (r.osz Z) nZ (fkron (r.osz X) nX (r.osz Y) nY JX JY) JZ)
      (fkron (r.osz X) nX (r.osz Y * r.osz Z) (nY * nZ) JX (fkron (r.osz Y) nY (r.osz Z) nZ JY JZ))
      (α_ X Y Z).hom (fid (nX * (nY * nZ))) := by
  have hJ := (fkron_assoc (r.osz X) nX (r.osz Y) nY (r.osz Z) nZ JX JY JZ).symm
  have e1 : r.osz ((X ⊗ Y) ⊗ Z) = r.osz (X ⊗ (Y ⊗ Z)) := by simp only [osz_tensor, mul_assoc]
  have e2 : nX * nY * nZ = nX * (nY * nZ) := mul_assoc _ _ _
  have hread : r.read (α_ X Y Z).hom = r.fP (r.ol (X ⊗ (Y ⊗ Z))) := by
    rw [r.read_assoc, r.ol_tensor, r.ol_tensor]
  have hb := h.boxed
  rw [osz_tensor, osz_tensor] at hb
  rw [hJ, e2]
  unfold Intw
  rw [e1, hread]
  refine ⟨boxed_fid _, ?_, ?_⟩
  · rw [h.fix, fmul_fid_right]
    rw [osz_tensor, osz_tensor]; exact hb
  · rw [fProgram_selfAdjoint, h.fix, fadj_fid, fmul_fid_right]
    rw [osz_tensor, osz_tensor]; exact hb

/-- The encoding of a tensor product: the balanced projection of the Kronecker product. -/
def tensorEnc (r : FlatCat d) (X X' : C) (nX nX' : ℕ) (JX JX' : FM) : FM :=
  fmul (r.osz (X ⊗ X')) (r.osz (X ⊗ X')) (nX * nX') (r.fP (r.ol (X ⊗ X')))
    (fkron (r.osz X) nX (r.osz X') nX' JX JX')

/-- The reading of a map absorbs the projection of its source. -/
theorem read_mul_fP {X Y : C} (f : X ⟶ Y) {n : ℕ} (A : FM) :
    fmul (r.osz Y) (r.osz X) n (r.read f) (fmul (r.osz X) (r.osz X) n (r.fP (r.ol X)) A) =
      fmul (r.osz Y) (r.osz X) n (r.read f) A := by
  rw [← fmul_assoc]
  congr 1
  exact r.read_id_mul f

/-- **Tensor products** of intertwining maps, for the balanced Kronecker encodings. -/
theorem Intw.tensorP {X Y X' Y' : C} {nX nY nX' nY' : ℕ} {JX JY JX' JY' : FM} {f : X ⟶ Y}
    {g : X' ⟶ Y'} {t s : FM} (hf : Intw r nX nY JX JY f t) (hg : Intw r nX' nY' JX' JY' g s) :
    Intw r (nX * nX') (nY * nY') (tensorEnc r X X' nX nX' JX JX') (tensorEnc r Y Y' nY nY' JY JY')
      (f ⊗ₘ g) (fkron nY nX nY' nX' t s) := by
  have eX := osz_tensor (r := r) X X'
  have eY := osz_tensor (r := r) Y Y'
  refine ⟨boxed_fkron _ _ _ _ _ _, ?_, ?_⟩
  · rw [tensorEnc, read_mul_fP, tensorEnc]
    rw [r.read_tensor, mL, kL]
    simp only [← r.ol_tensor]
    change fmul (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (nX * nX')
      (fmul (r.osz (Y ⊗ Y')) (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (r.fP (r.ol (Y ⊗ Y')))
        (fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g)))
      (fkron (r.osz X) nX (r.osz X') nX' JX JX') = _
    rw [fmul_assoc, eX, eY, fmul_fkron, hf.2.1, hg.2.1, ← fmul_fkron, ← fmul_assoc, ← eY]
  · have hY : fmul (r.osz (X ⊗ X')) (r.osz (Y ⊗ Y')) (nY * nY')
        (fadj (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (r.read (f ⊗ₘ g)))
        (fmul (r.osz (Y ⊗ Y')) (r.osz (Y ⊗ Y')) (nY * nY') (r.fP (r.ol (Y ⊗ Y')))
          (fkron (r.osz Y) nY (r.osz Y') nY' JY JY')) =
        fmul (r.osz (X ⊗ X')) (r.osz (Y ⊗ Y')) (nY * nY')
          (fadj (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (r.read (f ⊗ₘ g)))
          (fkron (r.osz Y) nY (r.osz Y') nY' JY JY') := by
      rw [← fmul_assoc]
      congr 1
      rw [← fProgram_selfAdjoint (Y ⊗ Y'), ← fadj_fmul, ← mL, r.read_mul_id]
    rw [tensorEnc, tensorEnc, hY, r.read_tensor', mL, kL]
    simp only [← r.ol_tensor]
    change fmul (r.osz (X ⊗ X')) (r.osz (Y ⊗ Y')) (nY * nY')
      (fadj (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X'))
        (fmul (r.osz (Y ⊗ Y')) (r.osz (X ⊗ X')) (r.osz (X ⊗ X'))
          (fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g)) (r.fP (r.ol (X ⊗ X')))))
      (fkron (r.osz Y) nY (r.osz Y') nY' JY JY') = _
    rw [fadj_fmul, fProgram_selfAdjoint, fmul_assoc, eX, eY, fadj_fkron, fmul_fkron, hf.2.2, hg.2.2,
      ← fmul_fkron, ← fmul_assoc, ← eX, fadj_fkron]

/-- The balanced projection of a tensor product absorbs the projections of the factors. -/
theorem fProgram_tensor_absorb (X Y : C) :
    fmul (r.osz (X ⊗ Y)) (r.osz (X ⊗ Y)) (r.osz (X ⊗ Y)) (r.fP (r.ol (X ⊗ Y)))
      (fkron (r.osz X) (r.osz X) (r.osz Y) (r.osz Y) (r.fP (r.ol X)) (r.fP (r.ol Y))) =
      r.fP (r.ol (X ⊗ Y)) := by
  have h := r.read_tensor (𝟙 X) (𝟙 Y)
  rw [id_tensorHom_id, r.read_id, r.read_id, r.read_id, mL, kL] at h
  simp only [← r.ol_tensor] at h
  exact h.symm

/-- A balanced Kronecker encoding of `(X ⊗ Y) ⊗ Z` is the projection of the triple Kronecker
product. -/
theorem tensorEnc_left (X Y Z : C) (nX nY nZ : ℕ) (JX JY JZ : FM)
    (hZ : fmul (r.osz Z) (r.osz Z) nZ (r.fP (r.ol Z)) JZ = JZ) :
    tensorEnc r (X ⊗ Y) Z (nX * nY) nZ (tensorEnc r X Y nX nY JX JY) JZ =
      fmul (r.osz ((X ⊗ Y) ⊗ Z)) (r.osz ((X ⊗ Y) ⊗ Z)) (nX * nY * nZ) (r.fP (r.ol ((X ⊗ Y) ⊗ Z)))
        (fkron (r.osz (X ⊗ Y)) (nX * nY) (r.osz Z) nZ
          (fkron (r.osz X) nX (r.osz Y) nY JX JY) JZ) := by
  unfold tensorEnc
  have e := fmul_fkron (r.osz (X ⊗ Y)) (r.osz (X ⊗ Y)) (nX * nY) (r.osz Z) (r.osz Z) nZ
    (r.fP (r.ol (X ⊗ Y))) (r.fP (r.ol Z)) (fkron (r.osz X) nX (r.osz Y) nY JX JY) JZ
  rw [hZ, ← osz_tensor] at e
  rw [← e, ← fmul_assoc, fProgram_tensor_absorb]

/-- A balanced Kronecker encoding of `X ⊗ (Y ⊗ Z)` is the projection of the triple Kronecker
product. -/
theorem tensorEnc_right (X Y Z : C) (nX nY nZ : ℕ) (JX JY JZ : FM)
    (hX : fmul (r.osz X) (r.osz X) nX (r.fP (r.ol X)) JX = JX) :
    tensorEnc r X (Y ⊗ Z) nX (nY * nZ) JX (tensorEnc r Y Z nY nZ JY JZ) =
      fmul (r.osz (X ⊗ (Y ⊗ Z))) (r.osz (X ⊗ (Y ⊗ Z))) (nX * (nY * nZ))
        (r.fP (r.ol (X ⊗ (Y ⊗ Z))))
        (fkron (r.osz X) nX (r.osz (Y ⊗ Z)) (nY * nZ) JX
          (fkron (r.osz Y) nY (r.osz Z) nZ JY JZ)) := by
  unfold tensorEnc
  have e := fmul_fkron (r.osz X) (r.osz X) nX (r.osz (Y ⊗ Z)) (r.osz (Y ⊗ Z)) (nY * nZ)
    (r.fP (r.ol X)) (r.fP (r.ol (Y ⊗ Z))) JX (fkron (r.osz Y) nY (r.osz Z) nZ JY JZ)
  rw [hX, ← osz_tensor] at e
  rw [← e, ← fmul_assoc, fProgram_tensor_absorb]

/-- The projection of an object is idempotent. -/
theorem fP_idem (X : C) :
    fmul (r.osz X) (r.osz X) (r.osz X) (r.fP (r.ol X)) (r.fP (r.ol X)) = r.fP (r.ol X) := by
  have h := r.read_comp (𝟙 X) (𝟙 X)
  rw [Category.comp_id, r.read_id] at h
  exact h.symm

/-- Applying the projection of an object twice is applying it once. -/
theorem fProgram_fmul_fP (X : C) {n : ℕ} (A : FM) :
    fmul (r.osz X) (r.osz X) n (r.fP (r.ol X)) (fmul (r.osz X) (r.osz X) n (r.fP (r.ol X)) A) =
      fmul (r.osz X) (r.osz X) n (r.fP (r.ol X)) A := by
  rw [← fmul_assoc, fP_idem]

/-- **Associators** intertwine with identities, for balanced Kronecker encodings. -/
theorem Intw.assoc_p {X Y Z : C} {nX nY nZ : ℕ} {JX JY JZ : FM}
    (hX : fmul (r.osz X) (r.osz X) nX (r.fP (r.ol X)) JX = JX)
    (hZ : fmul (r.osz Z) (r.osz Z) nZ (r.fP (r.ol Z)) JZ = JZ) :
    Intw r (nX * nY * nZ) (nX * (nY * nZ))
      (tensorEnc r (X ⊗ Y) Z (nX * nY) nZ (tensorEnc r X Y nX nY JX JY) JZ)
      (tensorEnc r X (Y ⊗ Z) nX (nY * nZ) JX (tensorEnc r Y Z nY nZ JY JZ))
      (α_ X Y Z).hom (fid (nX * (nY * nZ))) := by
  rw [tensorEnc_left X Y Z nX nY nZ JX JY JZ hZ, tensorEnc_right X Y Z nX nY nZ JX JY JZ hX]
  have hol : r.ol ((X ⊗ Y) ⊗ Z) = r.ol (X ⊗ (Y ⊗ Z)) := by
    simp only [r.ol_tensor, List.append_assoc]
  have hosz : r.osz ((X ⊗ Y) ⊗ Z) = r.osz (X ⊗ (Y ⊗ Z)) := by simp only [FlatCat.osz, hol]
  have hk : fkron (r.osz (X ⊗ Y)) (nX * nY) (r.osz Z) nZ (fkron (r.osz X) nX (r.osz Y) nY JX JY) JZ =
      fkron (r.osz X) nX (r.osz (Y ⊗ Z)) (nY * nZ) JX (fkron (r.osz Y) nY (r.osz Z) nZ JY JZ) := by
    rw [osz_tensor, osz_tensor]
    exact (fkron_assoc _ _ _ _ _ _ _ _ _).symm
  have hread : r.read (α_ X Y Z).hom = r.fP (r.ol (X ⊗ (Y ⊗ Z))) := by
    rw [r.read_assoc, r.ol_tensor, r.ol_tensor]
  unfold Intw
  rw [hol, hosz, hk, show nX * nY * nZ = nX * (nY * nZ) from mul_assoc _ _ _, hread]
  refine ⟨boxed_fid _, ?_, ?_⟩
  · rw [fProgram_fmul_fP, fmul_fid_right (boxed_fmul _ _ _ _ _)]
  · rw [fProgram_selfAdjoint, fProgram_fmul_fP, fadj_fid, fmul_fid_right (boxed_fmul _ _ _ _ _)]

/-- An isomorphism with adjoint inverse intertwines with the identity as soon as its reading carries
the encoding of its source to that of its target. -/
theorem Intw.of_unitary {X Y : C} {n : ℕ} {JX JY : FM} (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X)
    (hadj : d.adjoint f = g) (hX : fmul (r.osz X) (r.osz X) n (r.fP (r.ol X)) JX = JX)
    (hJY : Boxed (r.osz Y) n JY)
    (h : fmul (r.osz Y) (r.osz X) n (r.read f) JX = JY) : Intw r n n JX JY f (fid n) := by
  refine ⟨boxed_fid _, by rw [h, fmul_fid_right hJY], ?_⟩
  have hb : Boxed (r.osz X) n JX := by rw [← hX]; exact boxed_fmul _ _ _ _ _
  have e := r.read_comp f g
  rw [hfg, r.read_id] at e
  have ra : fadj (r.osz Y) (r.osz X) (r.read f) = r.read g := by
    rw [← hadj, r.read_adjoint]; rfl
  rw [ra, ← h, fadj_fid, fmul_fid_right hb, ← fmul_assoc]
  change fmul (r.osz X) (r.osz X) n (mL r.dim (r.ol X) (r.ol Y) (r.ol X) (r.read g) (r.read f)) JX = JX
  rw [← e, hX]

/-- The identity of an object is intertwined with the flat identity along every boxed encoding
    fixed by its projection. -/
theorem Intw.idF {X : C} {n : ℕ} {J : FM} (hb : Boxed (r.osz X) n J)
    (hfix : fmul (r.osz X) (r.osz X) n (r.fP (r.ol X)) J = J) : Intw r n n J J (𝟙 X) (fid n) := by
  refine ⟨boxed_fid _, ?_, ?_⟩
  · rw [r.read_id, hfix, fmul_fid_right hb]
  · rw [r.read_id, fProgram_selfAdjoint, hfix, fadj_fid, fmul_fid_right hb]

/-- **Left unitors of tensor products** intertwine once the left unitor of the first factor does. -/
theorem Intw.lunitor_tensor {Y Z : C} {nY nZ : ℕ} {η JY JZ : FM}
    (hη : fmul (r.osz (𝟙_ C)) (r.osz (𝟙_ C)) 1 (r.fP (r.ol (𝟙_ C))) η = η)
    (hbZ : Boxed (r.osz Z) nZ JZ) (hZ : fmul (r.osz Z) (r.osz Z) nZ (r.fP (r.ol Z)) JZ = JZ)
    (hY : Intw r (1 * nY) nY (tensorEnc r (𝟙_ C) Y 1 nY η JY) JY (λ_ Y).hom (fid nY)) :
    Intw r (1 * (nY * nZ)) (nY * nZ)
      (tensorEnc r (𝟙_ C) (Y ⊗ Z) 1 (nY * nZ) η (tensorEnc r Y Z nY nZ JY JZ))
      (tensorEnc r Y Z nY nZ JY JZ) (λ_ (Y ⊗ Z)).hom (fid (nY * nZ)) := by
  rw [leftUnitor_tensor_hom']
  have ha := (Intw.assoc_p (r := r) (X := 𝟙_ C) (Y := Y) (Z := Z) (nX := 1) (nY := nY) (JY := JY)
    hη hZ).adjoint
  rw [d.adjoint_associator] at ha
  have hc := ha.comp (Intw.tensorP hY (Intw.idF hbZ hZ))
  convert hc using 1
  simp only [one_mul]
  rw [fadj_fid, fkron_fid, fmul_fid_right (boxed_fid _)]

/-- **Right unitors of tensor products** intertwine once the right unitor of the last factor
does. -/
theorem Intw.runitor_tensor {X Y : C} {nX nY : ℕ} {η JX JY : FM}
    (hη : fmul (r.osz (𝟙_ C)) (r.osz (𝟙_ C)) 1 (r.fP (r.ol (𝟙_ C))) η = η)
    (hbX : Boxed (r.osz X) nX JX) (hX : fmul (r.osz X) (r.osz X) nX (r.fP (r.ol X)) JX = JX)
    (hY : Intw r (nY * 1) nY (tensorEnc r Y (𝟙_ C) nY 1 JY η) JY (ρ_ Y).hom (fid nY)) :
    Intw r (nX * nY * 1) (nX * nY)
      (tensorEnc r (X ⊗ Y) (𝟙_ C) (nX * nY) 1 (tensorEnc r X Y nX nY JX JY) η)
      (tensorEnc r X Y nX nY JX JY) (ρ_ (X ⊗ Y)).hom (fid (nX * nY)) := by
  rw [rightUnitor_tensor_hom, ← id_tensorHom]
  have ha := Intw.assoc_p (r := r) (X := X) (Y := Y) (Z := 𝟙_ C) (nY := nY) (nZ := 1) (JY := JY) hX hη
  have hc := ha.comp (Intw.tensorP (Intw.idF hbX hX) hY)
  convert hc using 1
  simp only [mul_one]
  rw [fkron_fid, fmul_fid_right (boxed_fid _)]

/-- The zero map is intertwined with the zero matrix. -/
theorem Intw.zero {X Y : C} {nX nY : ℕ} {JX JY : FM} :
    Intw r nX nY JX JY (0 : X ⟶ Y) 0 := by
  refine ⟨boxed_zero _ _, ?_, ?_⟩
  · rw [r.read_zero, fmul_zero_left, fmul_zero_right]
  · rw [r.read_zero, fadj_zero, fmul_zero_left, fadj_zero, fmul_zero_right]

end SymPlGH.Decision.Diagram
