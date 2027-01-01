module

public import SymPlGH.Tensor.Symmetry.SuperSnakes
public import SymPlGH.Tensor.Symmetry.SuperBraiding
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive bends are ordinary

Theorem 13.32, positive traces: the same holds for any given pair whose two positive closures agree on
**every** endomorphism. Then the two positive closures are traces with weights `H = (A*A)^t` and `H⁻¹` on the
original leg in conjugate bases; both weights belong to the image endomorphisms by the mate operation, and
testing their difference gives `Tr((H − H⁻¹)²) = 0`, whence `H = 1`.

For conjugate cups `R : 1 → X̄ X`, `Rb : 1 → X X̄` write `M`, `Mb` for their coordinate
matrices. The snakes say `Mb M̄ = 1` and `M M̄b = 1` (`cmap_snake`). The two positive closures of
`f` are `Tr(F H)` and `Tr(F K)` with `H = Mᵀ M̄` and `K = Mb Mb*`, and both weights are readings of
endomorphisms: the mates of the cups against the changed symmetry, which is read as the plain flip
(`cmap_snake'`, `cmap_changed`). Equal closures at `H − K` give `Tr((H − K)²) = 0`, so `H = K`;
then `K H = 1` makes `H` a positive square root of one, hence `H = 1` (`conjMul_eq_one`). So `M` is
unitary, `Mb = Mᵀ`, and both cups are the ordinary cups of `w = M` (`positive_bends`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.CompactOpening OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker ComplexOrder

universe u v

/-- **A positive square root of one is one.** -/
theorem conjMul_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (N : Matrix κ ι ℂ)
    (h : (Nᴴ * N) * (Nᴴ * N) = 1) : Nᴴ * N = 1 := by
  set H := Nᴴ * N with hH
  set P : Matrix ι ι ℂ := 1 - H with hP
  have hHs : Hᴴ = H := by rw [hH, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPs : Pᴴ = P := by rw [hP, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHs]
  have hHP : H * P = -P := by
    rw [hP, Matrix.mul_sub, Matrix.mul_one, h, neg_sub]
  have key : (N * P)ᴴ * (N * P) + Pᴴ * P = 0 := by
    rw [Matrix.conjTranspose_mul, hPs, Matrix.mul_assoc, ← Matrix.mul_assoc Nᴴ, ← hH, hHP,
      Matrix.mul_neg, neg_add_cancel]
  have htr := congrArg Matrix.trace key
  rw [Matrix.trace_add, Matrix.trace_zero] at htr
  have h1 := (Matrix.posSemidef_conjTranspose_mul_self (N * P)).trace_nonneg
  have h2 := (Matrix.posSemidef_conjTranspose_mul_self P).trace_nonneg
  have h3 : (Pᴴ * P).trace = 0 := ((add_eq_zero_iff_of_nonneg h1 h2).mp htr).2
  have hP0 : P = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h3
  exact (sub_eq_zero.mp hP0).symm

section Sums

variable {α β ι κ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype κ]

/-- An entry of `(1 ⊗ F) * v` is the sum over the second index of `F` against `v`. -/
theorem one_kron_mul_apply (F : Matrix β β ℂ) (v : Matrix (α × β) ι ℂ) (a : α) (i : β) (u : ι) :
    (((1 : Matrix α α ℂ) ⊗ₖ F) * v) (a, i) u = ∑ j, F i j * v (a, j) u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
  · simp

/-- An entry of `(F ⊗ 1) * v` is the sum over the first index of `F` against `v`. -/
theorem kron_one_mul_apply (F : Matrix β β ℂ) (v : Matrix (β × α) ι ℂ) (i : β) (a : α) (u : ι) :
    ((F ⊗ₖ (1 : Matrix α α ℂ)) * v) (i, a) u = ∑ j, F i j * v (j, a) u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
  · simp

/-- `(F * (Mᵀ * M.map star)).trace = ∑ a, ∑ i', star (M a i') * ∑ i, F i' i * M a i`. -/
theorem trace_mul_weight (F : Matrix β β ℂ) (M : Matrix κ β ℂ) :
    (F * (Mᵀ * M.map star)).trace =
      ∑ a, ∑ i', star (M a i') * ∑ i, F i' i * M a i := by
  have e1 : (F * (Mᵀ * M.map star)).trace = ∑ i', ∑ i, ∑ a, F i' i * (M a i * star (M a i')) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Finset.mul_sum]
  have e2 : (∑ a, ∑ i', star (M a i') * ∑ i, F i' i * M a i) =
      ∑ a, ∑ i', ∑ i, F i' i * (M a i * star (M a i')) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i' _ =>
      Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  calc (∑ i', ∑ i, ∑ a, F i' i * (M a i * star (M a i'))) =
        ∑ i', ∑ a, ∑ i, F i' i * (M a i * star (M a i')) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Entrywise conjugation is multiplicative. -/
theorem map_star_mul (A : Matrix κ β ℂ) (B : Matrix β ι ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply, star_sum]

/-- Entrywise conjugation is an involution. -/
theorem map_star_star (A : Matrix κ β ℂ) : (A.map star).map star = A := by
  ext i j
  simp

/-- Entrywise conjugation fixes the identity. -/
theorem map_star_one : (1 : Matrix β β ℂ).map star = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The adjoint of the entrywise conjugate is the transpose. -/
theorem conjTranspose_map_star (A : Matrix κ β ℂ) : (A.map star)ᴴ = Aᵀ := by
  ext i j
  simp

/-- The adjoint of the transpose is the entrywise conjugate. -/
theorem conjTranspose_transpose' (A : Matrix κ β ℂ) : (Aᵀ)ᴴ = A.map star := by
  ext i j
  simp

end Sums

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]
  {d : MonoidalDagger C} (S : SymmetricSetting d) {V : Bool → C} {ω : WordReading d V}
  (hβ : ∀ U W : Word Bool, ω.map (U := .tensor U W) (U' := .tensor W U)
    (S.changedBraiding (real V U) (real V W)).hom =
      ofEquiv (Equiv.prodComm (Word.Index (fun _ : Bool => ω.n) U) (Word.Index (fun _ : Bool => ω.n) W)))
  (c : ∀ Y : C, FrameCoord ω Y) (hc : c (𝟙_ C) = unitCoord ω) (h : (c (𝟙_ C)).m = 1)

/-- The cost row of an adjoint state is the conjugate state column. -/
theorem costRow_adjoint {A B : C} (s : 𝟙_ C ⟶ A ⊗ B) (q : Fin (c A).m × Fin (c B).m) :
    costRow c (d.adjoint s) (u₀ c h) q = star (stateCol c s q (u₀ c h)) := by
  rw [costRow, cmap_adjoint, cmap_state, Matrix.conjTranspose_mul, Matrix.mul_assoc, j_inv',
    Matrix.mul_one, Matrix.conjTranspose_apply]

include hβ in
/-- The cost row through the changed braiding is the conjugate swapped state column. -/
theorem costRow_changed_adjoint {A B : C} (s : 𝟙_ C ⟶ B ⊗ A) (a : Fin (c A).m) (b : Fin (c B).m) :
    costRow c ((S.changedBraiding A B).hom ≫ d.adjoint s) (u₀ c h) (a, b) =
      star (stateCol c s (b, a) (u₀ c h)) := by
  rw [costRow, cmap_comp, Matrix.mul_assoc, cmap_changed S hβ c, ← Matrix.mul_assoc, mul_ofEquiv,
    Matrix.submatrix_apply]
  exact costRow_adjoint c h s (b, a)

/-- The coordinate value of closing an endomorphism with a state and its dagger on the left is the
    corresponding double sum of state coordinates against the endomorphism's matrix. -/
theorem closure_left {X Xb : C} (R : 𝟙_ C ⟶ Xb ⊗ X) (f : X ⟶ X) :
    cmap c (R ≫ (Xb ◁ f) ≫ d.adjoint R) (u₀ c h) (u₀ c h) =
      ∑ a, ∑ i', star (stateCol c R (a, i') (u₀ c h)) *
        ∑ i, cmap c f i' i * stateCol c R (a, i) (u₀ c h) := by
  rw [cmap_comp, cmap_comp, cmap_adjoint, cmap_state, Matrix.mul_assoc, cmap_whiskerLeft_J,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Jmat c Xb X)ᴴ, j_inv',
    Matrix.one_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, one_kron_mul_apply]

/-- The coordinate of a right closure of `f` at the unit is the sum over the state columns of the
    conjugate entries against `f` applied to the state. -/
theorem closure_right {X Xb : C} (Rb : 𝟙_ C ⟶ X ⊗ Xb) (f : X ⟶ X) :
    cmap c (Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb) (u₀ c h) (u₀ c h) =
      ∑ i', ∑ a, star (stateCol c Rb (i', a) (u₀ c h)) *
        ∑ i, cmap c f i' i * stateCol c Rb (i, a) (u₀ c h) := by
  rw [cmap_comp, cmap_comp, cmap_adjoint, cmap_state, Matrix.mul_assoc, cmap_whiskerRight_J,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Jmat c X Xb)ᴴ, j_inv',
    Matrix.one_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, kron_one_mul_apply]

/-- The coordinate matrix of a state. -/
def cupMat {A B : C} (s : 𝟙_ C ⟶ A ⊗ B) : Matrix (Fin (c A).m) (Fin (c B).m) ℂ :=
  Matrix.of fun i a => stateCol c s (i, a) (u₀ c h)

/-- State columns read the cup matrix. -/
theorem stateCol_eq {A B : C} (s : 𝟙_ C ⟶ A ⊗ B) (q : Fin (c A).m × Fin (c B).m)
    (k : Fin (c (𝟙_ C)).m) : stateCol c s q k = cupMat c h s q.1 q.2 := by
  rw [eq_u₀ c h k]
  rfl

include hc in
/-- The snake identity gives that one cup matrix times the conjugate of the other is the identity. -/
theorem snake_matrix {X Xb : C} (R : 𝟙_ C ⟶ Xb ⊗ X) (Rb : 𝟙_ C ⟶ X ⊗ Xb)
    (hs : (λ_ X).inv ≫ (Rb ▷ X) ≫ (α_ X Xb X).hom ≫ (X ◁ d.adjoint R) ≫ (ρ_ X).hom = 𝟙 X) :
    cupMat c h Rb * (cupMat c h R).map star = 1 := by
  have e := congrArg (cmap c) hs
  rw [cmap_snake c hc h, cmap_id] at e
  ext i l
  have el := congrFun (congrFun e i) l
  rw [Matrix.of_apply] at el
  rw [← el, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [costRow_adjoint c h R (a, l)]
  rfl

include hβ hc in
/-- The right bend has weight the cup matrix times its adjoint. -/
theorem weight_right {X Xb : C} (Rb : 𝟙_ C ⟶ X ⊗ Xb) :
    cmap c ((λ_ X).inv ≫ (Rb ▷ X) ≫ (α_ X Xb X).hom ≫
        (X ◁ ((S.changedBraiding Xb X).hom ≫ d.adjoint Rb)) ≫ (ρ_ X).hom) =
      cupMat c h Rb * (cupMat c h Rb)ᴴ := by
  rw [cmap_snake c hc h]
  ext i l
  rw [Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [costRow_changed_adjoint S hβ c h Rb a l]
  rfl

include hβ hc in
/-- The left bend has weight the transpose times the conjugate of the cup matrix. -/
theorem weight_left {X Xb : C} (R : 𝟙_ C ⟶ Xb ⊗ X) :
    cmap c ((ρ_ X).inv ≫ (X ◁ R) ≫ (α_ X Xb X).inv ≫
        (((S.changedBraiding X Xb).hom ≫ d.adjoint R) ▷ X) ≫ (λ_ X).hom) =
      (cupMat c h R)ᵀ * (cupMat c h R).map star := by
  rw [cmap_snake' c hc h]
  ext i l
  rw [Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [costRow_changed_adjoint S hβ c h R l a, mul_comm]
  rfl

include hβ hc in
/-- **Positive bends are ordinary bends** (Theorem 13.32). -/
theorem positive_bends (X Xb : C) (R : 𝟙_ C ⟶ Xb ⊗ X) (Rb : 𝟙_ C ⟶ X ⊗ Xb)
    (h1 : (λ_ X).inv ≫ (Rb ▷ X) ≫ (α_ X Xb X).hom ≫ (X ◁ d.adjoint R) ≫ (ρ_ X).hom = 𝟙 X)
    (h2 : (λ_ Xb).inv ≫ (R ▷ Xb) ≫ (α_ Xb X Xb).hom ≫ (Xb ◁ d.adjoint Rb) ≫ (ρ_ Xb).hom = 𝟙 Xb)
    (h3 : ∀ f : X ⟶ X, R ≫ (Xb ◁ f) ≫ d.adjoint R = Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb) :
    ∃ w : Matrix (Fin (c Xb).m) (Fin (c X).m) ℂ, wᴴ * w = 1 ∧ w * wᴴ = 1 ∧
      cmap c Rb = Jmat c X Xb * ordinaryCup w * ofEquiv (finCongr h) ∧
      cmap c R = Jmat c Xb X * ordinaryCup' w * ofEquiv (finCongr h) := by
  set M := cupMat c h R with hM
  set Mb := cupMat c h Rb with hMb
  have s1 : Mb * M.map star = 1 := snake_matrix c hc h R Rb h1
  have s2 : M * Mb.map star = 1 := snake_matrix c hc h Rb R h2
  have s2' : M.map star * Mb = 1 := by
    have : (M * Mb.map star).map star = (1 : Matrix _ _ ℂ).map star := by rw [s2]
    rwa [map_star_mul, map_star_star, map_star_one] at this
  set H := Mᵀ * M.map star with hH
  set K := Mb * Mbᴴ with hK
  have hHs : Hᴴ = H := by
    rw [hH, Matrix.conjTranspose_mul, conjTranspose_map_star, conjTranspose_transpose']
  have hKs : Kᴴ = K := by rw [hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcl : ∀ f : X ⟶ X, (cmap c f * H).trace = (cmap c f * K).trace := by
    intro f
    have e := congrArg (fun g => cmap c g (u₀ c h) (u₀ c h)) (h3 f)
    rw [closure_left c h, closure_right c h] at e
    rw [hH, trace_mul_weight, hK]
    rw [show (cmap c f * (Mb * Mbᴴ)).trace = ∑ i', ∑ a, star (Mb i' a) * ∑ i, cmap c f i' i * Mb i a by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring]
    exact e
  have hHK : H = K := by
    have e := hcl ((ρ_ X).inv ≫ (X ◁ R) ≫ (α_ X Xb X).inv ≫
        (((S.changedBraiding X Xb).hom ≫ d.adjoint R) ▷ X) ≫ (λ_ X).hom -
      ((λ_ X).inv ≫ (Rb ▷ X) ≫ (α_ X Xb X).hom ≫
        (X ◁ ((S.changedBraiding Xb X).hom ≫ d.adjoint Rb)) ≫ (ρ_ X).hom))
    rw [map_sub, weight_left S hβ c hc h, weight_right S hβ c hc h, ← hH, ← hK] at e
    have e2 : ((H - K)ᴴ * (H - K)).trace = 0 := by
      rw [Matrix.conjTranspose_sub, hHs, hKs, Matrix.mul_sub, Matrix.trace_sub, e, sub_self]
    exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp e2)
  have hKH : K * H = 1 := by
    have e : Mbᴴ * Mᵀ = 1 := by
      have := congrArg Matrix.conjTranspose s2'
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, conjTranspose_map_star] at this
    rw [hK, hH, Matrix.mul_assoc, ← Matrix.mul_assoc Mbᴴ, e, Matrix.one_mul, s1]
  have hH1 : H = 1 := by
    have hN : (M.map star)ᴴ = Mᵀ := conjTranspose_map_star M
    have := conjMul_eq_one (M.map star) (by rw [hN, ← hH]; nth_rewrite 1 [hHK]; exact hKH)
    rw [hN] at this
    exact this
  have hMb : Mb = Mᵀ := by
    calc Mb = (Mᵀ * M.map star) * Mb := by rw [← hH, hH1, Matrix.one_mul]
      _ = Mᵀ := by rw [Matrix.mul_assoc, s2', Matrix.mul_one]
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · have : (Mᵀ * M.map star).map star = (1 : Matrix _ _ ℂ).map star := by rw [← hH, hH1]
    rwa [map_star_mul, map_star_star, map_star_one] at this
  · rw [hMb] at s2
    exact s2
  · rw [cmap_state c Rb, Matrix.mul_assoc]
    congr 1
    rw [mul_ofEquiv]
    ext ⟨i, a⟩ k
    rw [stateCol_eq c h Rb (i, a) k, Matrix.submatrix_apply]
    change Mb i a = M a i
    rw [hMb]
    rfl
  · rw [cmap_state c R, Matrix.mul_assoc]
    congr 1
    rw [mul_ofEquiv]
    ext ⟨a, i⟩ k
    rw [stateCol_eq c h R (a, i) k, Matrix.submatrix_apply]
    rfl

end SymPlGH.Tensor.Symmetry
