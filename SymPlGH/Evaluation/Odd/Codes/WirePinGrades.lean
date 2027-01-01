module

public import SymPlGH.Evaluation.Odd.Codes.CutWireGradedHost
public import SymPlGH.Util.SharedFacts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The position grades of the wire algebra at a point: the shift of the outer points (Section 15)

Section 15 (the codes act on `Wᵛ e` and `eW` in the middle by the `C`-actions; the position
codes grade `C` by the product `G` of their two position groups, and the restriction of the product to
`C_g ⊗ C_h` is a coisometry onto `C_(g+h)`).

At the point `t₀` the blocks `B_a` of the magic passage `P` of the points past `Wᵛ` into `t₀` are orthogonal
projections summing to `1`: they split `S = e W` by the outer point `a` from which `Wᵛ` reaches the middle point. With
the points a torsor of an abelian group `G` (an equivalence `e : T ≃ G`, `a + g := e⁻¹(e a + g)`), the matching cut
`End(S) = Matrix Y Y` is graded by the shift of the outer point,

  `C_g = Σ_a B_a · Matrix Y Y · B_(a+g)`,

the elements carrying the outer point `a + g` of `W` to the outer point `a` of `Wᵛ`.

* `pinGrades`: the projections `Γ_g = Σ_a B_a ⊗ B_(a+g)ᵀ` onto these grades, read flat (`pinGrades_mulVec`);
* `pinGrades_mul_mat`, `pinGrades_one`: the grades are multiplicative for the product of `Matrix Y Y` and the unit
  lies in grade `0`;
* `pinGrades_coiso`: the product restricted to `C_g ⊗ C_h` is coisometric onto `C_(g+h)` with Gram the common trace
  `c` of the blocks, `m (Γ_g ⊗ Γ_h) mᴴ = c Γ_(g+h)`;
* `wirePinGrades`: the grades carried to the wire algebra by the middle cut `F`, `F Γ_g Fᴴ`, the complement of the
  cut in grade `0`; they satisfy the laws of `WireHostGrades` (`wirePinGrades_comm`, `_mul`, `_one`, `_coiso`), and
  `WireHostGrades.ofPins` is the wire algebra with these grades.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Frames
open scoped Kronecker

section Shift

/-- An `if` with a true condition is its first branch. -/
alias pinIte_pos := SymPlGH.Shared.ite_of_2

variable {T G : Type} [Fintype T] [DecidableEq T] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The shift of a point of a torsor: `a + g := e⁻¹ (e a + g)`. -/
def pinShift (e : T ≃ G) (a : T) (g : G) : T := e.symm (e a + g)

/-- Pin shifts compose additively. -/
theorem pinShift_shift (e : T ≃ G) (a : T) (g h : G) : pinShift e (pinShift e a g) h = pinShift e a (g + h) := by
  simp only [pinShift, Equiv.apply_symm_apply, add_assoc]

/-- The zero pin shift does nothing. -/
theorem pinShift_zero (e : T ≃ G) (a : T) : pinShift e a 0 = a := by
  simp only [pinShift, add_zero, Equiv.symm_apply_apply]

/-- Pin shifts of one pin agree exactly when the grades agree. -/
theorem pinShift_eq_iff (e : T ≃ G) (a : T) (g h : G) : pinShift e a g = pinShift e a h ↔ g = h := by
  constructor
  · intro h1
    have h2 := congrArg e h1
    simp only [pinShift, Equiv.apply_symm_apply] at h2
    exact add_left_cancel h2
  · rintro rfl; rfl

/-- The shifts of a point run over all points. -/
theorem sum_pinShift {M : Type} [AddCommMonoid M] (e : T ≃ G) (a : T) (f : T → M) :
    ∑ g, f (pinShift e a g) = ∑ b, f b :=
  Fintype.sum_equiv ((Equiv.addLeft (e a)).trans e.symm) _ _ (fun _ => rfl)

end Shift

section Flat

variable {T Y G : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y] [AddCommGroup G] [Fintype G]
  [DecidableEq G]

/-- A Kronecker product with a transpose acts on the flat coordinates as a two-sided multiplication. -/
theorem kron_transpose_mulVec_cflat (A C x : Matrix Y Y ℂ) : (A ⊗ₖ Cᵀ) *ᵥ cflat x = cflat (A * x * C) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [mulVec, dotProduct, kroneckerMap_apply, transpose_apply, cflat, Fintype.sum_prod_type,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

variable (B : T → Matrix Y Y ℂ) (e : T ≃ G)

/-- The two-sided sum `Σ_c B_c W_c B_(c+g)`, the general element of grade `g`. -/
def pinHom (g : G) (W : T → Matrix Y Y ℂ) : Matrix Y Y ℂ := ∑ c, B c * W c * B (pinShift e c g)

/-- **The grade projections of the matching cut by the shift of the outer point**, read flat:
`Γ_g = Σ_a B_a ⊗ B_(a+g)ᵀ`. -/
def pinGradeMat (g : G) : Matrix (Y × Y) (Y × Y) ℂ := ∑ a, B a ⊗ₖ (B (pinShift e a g))ᵀ

/-- The pin grade matrix acts on flattened matrices through the pin homomorphism. -/
theorem pinGradeMat_mulVec (g : G) (x : Matrix Y Y ℂ) :
    pinGradeMat B e g *ᵥ cflat x = cflat (pinHom B e g fun _ => x) := by
  unfold pinGradeMat pinHom
  rw [Matrix.sum_mulVec]
  simp only [kron_transpose_mulVec_cflat]
  funext p
  simp only [Finset.sum_apply, cflat, Matrix.sum_apply]

/-- A Kronecker vector of matrix units is a basis vector. -/
theorem kvec2_single_pin (i j k l : Y) :
    kvec2 (single i j (1 : ℂ)) (single k l 1) = Pi.single ((i, j), (k, l)) 1 := by
  funext q
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  simp only [kvec2, single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> by_cases h3 : k = c <;> by_cases h4 : l = d <;>
    simp [h1, h2, h3, h4, eq_comm]

/-- Matrices on flat coordinates agreeing on every flat vector are equal. -/
theorem pinFlat_ext {α : Type} [Fintype α] {M N : Matrix α (Y × Y) ℂ} (h : ∀ x, M *ᵥ cflat x = N *ᵥ cflat x) :
    M = N := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  have hv := h (cunflat v)
  rw [cflat_cunflat] at hv
  simpa only [Matrix.toLin'_apply] using hv

/-- Matrices on pairs of flat coordinates agreeing on pure tensors are equal. -/
theorem pinFlat2_ext {α : Type} [Fintype α] {M N : Matrix α ((Y × Y) × (Y × Y)) ℂ}
    (h : ∀ x y, M *ᵥ kvec2 x y = N *ᵥ kvec2 x y) : M = N := by
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨⟨i, j⟩, ⟨k, l⟩⟩ := q
  rw [← kvec2_single_pin]
  exact h _ _

/-- The transpose of a self-adjoint matrix is self-adjoint. -/
theorem pinTranspose_herm {C : Matrix Y Y ℂ} (hC : Cᴴ = C) : (Cᵀ)ᴴ = Cᵀ := by
  ext i j
  rw [conjTranspose_apply, transpose_apply, transpose_apply]
  conv_rhs => rw [← hC]
  rfl

/-- The adjoint of the product on a flat basis vector: the sum of the splittings `e_ij ⊗ e_jl`. -/
theorem matUnitMul_adj_single (i l : Y) :
    (matUnitMul Y)ᴴ *ᵥ cflat (single i l (1 : ℂ)) = ∑ j, kvec2 (single i j 1) (single j l 1) := by
  funext q
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  simp only [mulVec, dotProduct, conjTranspose_apply, matUnitMul, Matrix.of_apply, cflat, single_apply,
    Fintype.sum_prod_type, Finset.sum_apply, kvec2]
  by_cases h1 : i = a <;> by_cases h2 : l = d <;> by_cases h3 : b = c <;>
    simp [h1, h2, h3, eq_comm, Finset.sum_ite_eq', ite_and]

/-- A matrix unit sandwich summed over the middle index is the trace. -/
theorem sum_single_mul_single_pin (i l : Y) (X : Matrix Y Y ℂ) :
    ∑ j, single i j (1 : ℂ) * X * single j l 1 = X.trace • single i l 1 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, single_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag]
  by_cases h1 : i = a <;> by_cases h2 : l = b <;> simp [h1, h2, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- Scalars factor out of matrix-vector products. -/
theorem smul_mulVec_pin {α β : Type} [Fintype β] (a : ℂ) (M : Matrix α β ℂ) (v : β → ℂ) :
    (a • M) *ᵥ v = a • (M *ᵥ v) := by
  funext p
  simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum, mul_assoc]

/-- The flattening of a matrix unit is an indicator. -/
theorem cflat_single_pin (i l : Y) : cflat (single i l (1 : ℂ)) = Pi.single (i, l) 1 := by
  funext p
  obtain ⟨a, b⟩ := p
  simp only [cflat, single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : i = a <;> by_cases h2 : l = b <;> simp [h1, h2, eq_comm]

variable {B}

/-- Orthogonal projections summing to `1`. -/
structure PinBlocks (B : T → Matrix Y Y ℂ) : Prop where
  herm : ∀ a, (B a)ᴴ = B a
  orth : ∀ a b, B a * B b = if a = b then B a else 0
  sum : ∑ a, B a = 1

/-- Pin blocks are idempotent. -/
theorem PinBlocks.sq (hB : PinBlocks B) (a : T) : B a * B a = B a := by simpa using hB.orth a a

/-- Distinct pin blocks are orthogonal. -/
theorem PinBlocks.mul_ne (hB : PinBlocks B) {a b : T} (h : a ≠ b) : B a * B b = 0 := by
  simpa [h] using hB.orth a b

/-- Summing against pin blocks on the right picks out the block `u`. -/
theorem PinBlocks.mul_sum (hB : PinBlocks B) (X : Matrix Y Y ℂ) (u : T) (f : T → Matrix Y Y ℂ) :
    ∑ d, X * B u * (B d * f d) = X * B u * f u := by
  rw [Finset.sum_eq_single u]
  · rw [← Matrix.mul_assoc (X * B u), Matrix.mul_assoc X, hB.sq]
  · intro d _ hd
    rw [← Matrix.mul_assoc (X * B u), Matrix.mul_assoc X, hB.mul_ne (Ne.symm hd), Matrix.mul_zero,
      Matrix.zero_mul]
  · simp

/-- Summing against pin blocks on the left picks out the block `u`. -/
theorem PinBlocks.sum_mul (hB : PinBlocks B) (X : Matrix Y Y ℂ) (u : T) (f : T → Matrix Y Y ℂ) :
    ∑ d, f d * B d * (B u * X) = f u * B u * X := by
  rw [Finset.sum_eq_single u]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B u), hB.sq, Matrix.mul_assoc]
  · intro d _ hd
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B d), hB.mul_ne hd, Matrix.zero_mul, Matrix.mul_zero]
  · simp

variable (hB : PinBlocks B)
include hB

/-- **Products of homogeneous elements**: `(Σ_c B_c W_c B_(c+g)) (Σ_d B_d V_d B_(d+h)) =
Σ_c B_c (W_c B_(c+g) V_(c+g)) B_(c+g+h)`. -/
theorem pinHom_mul (g h : G) (W V : T → Matrix Y Y ℂ) :
    pinHom B e g W * pinHom B e h V =
      pinHom B e (g + h) fun c => W c * B (pinShift e c g) * V (pinShift e c g) := by
  unfold pinHom
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_sum]
  have h1 : ∀ d, B c * W c * B (pinShift e c g) * (B d * V d * B (pinShift e d h)) =
      B c * W c * B (pinShift e c g) * (B d * (V d * B (pinShift e d h))) := by
    intro d; simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun d _ => h1 d, hB.mul_sum, pinShift_shift]
  simp only [Matrix.mul_assoc]

/-- The grade projection of a homogeneous element: `Γ_g (Σ_c B_c W_c B_(c+h)) = [g = h] Σ_c B_c W_c B_(c+h)`. -/
theorem pinHom_pinHom (g h : G) (W : T → Matrix Y Y ℂ) :
    (pinHom B e g fun _ => pinHom B e h W) = if g = h then pinHom B e h W else 0 := by
  have h1 : ∀ f, B f * pinHom B e h W * B (pinShift e f g) =
      B f * W f * (B (pinShift e f h) * B (pinShift e f g)) := by
    intro f
    unfold pinHom
    rw [Matrix.mul_sum, Finset.sum_mul]
    have h2 : ∀ c, B f * (B c * W c * B (pinShift e c h)) * B (pinShift e f g) =
        1 * B f * (B c * (W c * B (pinShift e c h) * B (pinShift e f g))) := by
      intro c; simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [Finset.sum_congr rfl fun c _ => h2 c, hB.mul_sum]
    simp only [Matrix.mul_assoc, Matrix.one_mul]
  rw [show (pinHom B e g fun _ => pinHom B e h W) = ∑ f, B f * pinHom B e h W * B (pinShift e f g) from rfl]
  simp only [h1]
  split_ifs with hgh
  · subst hgh
    unfold pinHom
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hB.sq]
  · refine Finset.sum_eq_zero fun f _ => ?_
    rw [hB.mul_ne (by rw [Ne, pinShift_eq_iff]; exact Ne.symm hgh), Matrix.mul_zero]

/-- The grades of an element sum to it. -/
theorem sum_pinHom (x : Matrix Y Y ℂ) : ∑ g, (pinHom B e g fun _ => x) = x := by
  unfold pinHom
  rw [Finset.sum_comm]
  have h1 : ∀ c, ∑ g, B c * x * B (pinShift e c g) = B c * x := by
    intro c
    rw [← Matrix.mul_sum, sum_pinShift e c B, hB.sum, Matrix.mul_one]
  simp only [h1, ← Finset.sum_mul, hB.sum, Matrix.one_mul]

/-- **The grade projections, read flat, are grade projections.** -/
def pinGrades : GradeProjections (Y × Y) G where
  proj g := pinGradeMat B e g
  herm g := by
    unfold pinGradeMat
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_kronecker, hB.herm, pinTranspose_herm (hB.herm _)]
  mul g h := by
    apply pinFlat_ext
    intro x
    rw [← Matrix.mulVec_mulVec, pinGradeMat_mulVec, pinGradeMat_mulVec, pinHom_pinHom e hB]
    split_ifs with hgh
    · subst hgh
      rw [pinGradeMat_mulVec]
    · rw [Matrix.zero_mulVec]
      funext p
      rfl
  sum := by
    apply pinFlat_ext
    intro x
    rw [Matrix.sum_mulVec]
    simp only [pinGradeMat_mulVec]
    have h1 : ∑ g, cflat (pinHom B e g fun _ => x) = cflat (∑ g, pinHom B e g fun _ => x) := by
      funext p
      simp only [Finset.sum_apply, cflat, Matrix.sum_apply]
    rw [h1, sum_pinHom e hB, Matrix.one_mulVec]

/-- **The unit lies in grade `0`.** -/
theorem pinGradeMat_one : pinGradeMat B e 0 * (oneColumn : Matrix (Y × Y) Unit ℂ) = oneColumn := by
  have e1 : ∀ q, (oneColumn : Matrix (Y × Y) Unit ℂ) q () = cflat (1 : Matrix Y Y ℂ) q := by
    intro q
    simp only [cflat, oneColumn, Matrix.of_apply, Matrix.one_apply]
  have e2 : (pinHom B e 0 fun _ => (1 : Matrix Y Y ℂ)) = 1 := by
    unfold pinHom
    simp only [pinShift_zero, Matrix.mul_one, hB.sq, hB.sum]
  ext p u
  have h := congrFun (pinGradeMat_mulVec B e 0 1) p
  rw [e2] at h
  rw [Matrix.mul_apply, e1]
  simpa only [mulVec, dotProduct, e1] using h

omit hB in
/-- The Kronecker product of pin grade matrices acts on pairs factorwise. -/
theorem pinGradeMat_kron_kvec2 (g h : G) (x y : Matrix Y Y ℂ) :
    (pinGradeMat B e g ⊗ₖ pinGradeMat B e h) *ᵥ kvec2 x y =
      kvec2 (pinHom B e g fun _ => x) (pinHom B e h fun _ => y) := by
  rw [kronecker_mulVec_kvec2, pinGradeMat_mulVec, pinGradeMat_mulVec, cunflat_cflat, cunflat_cflat]

/-- **The grades are multiplicative for the product of `Matrix Y Y`.** -/
theorem pinGradeMat_mul_mat (a b : G) :
    pinGradeMat B e (a + b) * matUnitMul Y * (pinGradeMat B e a ⊗ₖ pinGradeMat B e b) =
      matUnitMul Y * (pinGradeMat B e a ⊗ₖ pinGradeMat B e b) := by
  apply pinFlat2_ext
  intro x y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pinGradeMat_kron_kvec2,
    matUnitMul_mulVec_kvec2, pinGradeMat_mulVec, pinHom_mul e hB, pinHom_pinHom e hB, pinIte_pos rfl]

/-- **The product on `C_g ⊗ C_h` is coisometric onto `C_(g+h)`** with Gram the common trace `c` of the blocks:
`m (Γ_g ⊗ Γ_h) mᴴ = c Γ_(g+h)`. -/
theorem pinGradeMat_coiso (c : ℂ) (htr : ∀ a, (B a).trace = c) (g h : G) :
    matUnitMul Y * (pinGradeMat B e g ⊗ₖ pinGradeMat B e h) * (matUnitMul Y)ᴴ = c • pinGradeMat B e (g + h) := by
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨i, l⟩ := q
  rw [← cflat_single_pin, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matUnitMul_adj_single, Matrix.mulVec_sum,
    Matrix.mulVec_sum]
  simp only [pinGradeMat_kron_kvec2, matUnitMul_mulVec_kvec2, pinHom_mul e hB]
  rw [smul_mulVec_pin, pinGradeMat_mulVec]
  have h1 : ∑ j, cflat (pinHom B e (g + h) fun c => single i j (1 : ℂ) * B (pinShift e c g) * single j l 1) =
      cflat (pinHom B e (g + h) fun c => ∑ j, single i j (1 : ℂ) * B (pinShift e c g) * single j l 1) := by
    funext p
    simp only [Finset.sum_apply, cflat, pinHom, Matrix.sum_apply, Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_comm]
  rw [h1]
  simp only [sum_single_mul_single_pin, htr]
  funext p
  simp only [cflat, pinHom, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

end Flat

section Extend

variable {M N G : Type} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] [AddCommGroup G] [Fintype G]
  [DecidableEq G]

/-- **Grades carried by an isometry**: `F Γ_g Fᴴ`, with the complement `1 − F Fᴴ` of the range in grade `0`. -/
def _root_.SymPlGH.Evaluation.Odd.Record.GradeProjections.extendIso (Γ : GradeProjections N G) (F : Matrix M N ℂ)
    (hF : Fᴴ * F = 1) : GradeProjections M G where
  proj g := F * Γ.proj g * Fᴴ + if g = 0 then 1 - F * Fᴴ else 0
  herm g := by
    have h1 : (F * Γ.proj g * Fᴴ)ᴴ = F * Γ.proj g * Fᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Γ.conjTranspose_proj, Matrix.mul_assoc]
    have h2 : (1 - F * Fᴴ)ᴴ = 1 - F * Fᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, isoRange_herm]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, h1]
    split_ifs
    · rw [h2]
    · rw [Matrix.conjTranspose_zero]
  mul g h := by
    have k1 : (1 - F * Fᴴ) * F = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hF, Matrix.mul_one,
      sub_self]
    have k2 : Fᴴ * (1 - F * Fᴴ) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hF,
      Matrix.one_mul, sub_self]
    have k3 : (1 - F * Fᴴ) * (1 - F * Fᴴ) = 1 - F * Fᴴ := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, k1, Matrix.zero_mul, sub_zero]
    have a1 : ∀ X Z : Matrix N N ℂ, F * X * Fᴴ * (F * Z * Fᴴ) = F * (X * Z) * Fᴴ := by
      intro X Z
      calc F * X * Fᴴ * (F * Z * Fᴴ) = F * X * (Fᴴ * F) * Z * Fᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hF, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have a2 : ∀ X : Matrix N N ℂ, F * X * Fᴴ * (1 - F * Fᴴ) = 0 := by
      intro X; rw [Matrix.mul_assoc, k2, Matrix.mul_zero]
    have a3 : ∀ X : Matrix N N ℂ, (1 - F * Fᴴ) * (F * X * Fᴴ) = 0 := by
      intro X; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, k1, Matrix.zero_mul, Matrix.zero_mul]
    rw [add_mul, mul_add, mul_add, a1, Γ.mul]
    by_cases hgh : g = h
    · subst hgh
      by_cases hg : g = 0
      · subst hg
        simp only [eq_self_iff_true, ite_true, a2, a3, k3, add_zero, zero_add]
      · simp only [eq_self_iff_true, ite_true, hg, ite_false, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · by_cases hg : g = 0 <;> by_cases hh : h = 0
      · exact absurd (hg.trans hh.symm) hgh
      · subst hg
        simp only [hgh, hh, eq_self_iff_true, ite_true, ite_false, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, a3]
      · subst hh
        simp only [hgh, hg, eq_self_iff_true, ite_true, ite_false, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, zero_add, a2]
      · simp only [hgh, hg, hh, ite_false, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  sum := by
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, Γ.sum, Matrix.mul_one,
      Finset.sum_ite_eq' Finset.univ (0 : G), pinIte_pos (Finset.mem_univ _), add_sub_cancel]

/-- The grade projections extended along an isometry `F` are `F * proj g * Fᴴ`, plus `1 - F * Fᴴ`
    in grade zero. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.GradeProjections.extendIso_proj (Γ : GradeProjections N G)
    (F : Matrix M N ℂ) (hF : Fᴴ * F = 1) (g : G) :
    (Γ.extendIso F hF).proj g = F * Γ.proj g * Fᴴ + if g = 0 then 1 - F * Fᴴ else 0 := rfl

/-- The carried grades on the range: `π_g F = F Γ_g`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.GradeProjections.extendIso_mul_iso (Γ : GradeProjections N G)
    (F : Matrix M N ℂ) (hF : Fᴴ * F = 1) (g : G) : (Γ.extendIso F hF).proj g * F = F * Γ.proj g := by
  have k1 : (1 - F * Fᴴ) * F = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hF, Matrix.mul_one,
      sub_self]
  rw [GradeProjections.extendIso_proj, Matrix.add_mul, Matrix.mul_assoc, hF, Matrix.mul_one]
  split_ifs
  · rw [k1, add_zero]
  · rw [Matrix.zero_mul, add_zero]

/-- The carried grades times the range projection: `π_g F Fᴴ = F Γ_g Fᴴ`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.GradeProjections.extendIso_mul_range (Γ : GradeProjections N G)
    (F : Matrix M N ℂ) (hF : Fᴴ * F = 1) (g : G) :
    (Γ.extendIso F hF).proj g * (F * Fᴴ) = F * Γ.proj g * Fᴴ := by
  rw [← Matrix.mul_assoc, GradeProjections.extendIso_mul_iso]

/-- The extended grade projections commute with the range of the isometry. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.GradeProjections.extendIso_comm (Γ : GradeProjections N G)
    (F : Matrix M N ℂ) (hF : Fᴴ * F = 1) (g : G) :
    (Γ.extendIso F hF).proj g * (F * Fᴴ) = F * Fᴴ * (Γ.extendIso F hF).proj g := by
  have k2 : Fᴴ * (1 - F * Fᴴ) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hF,
      Matrix.one_mul, sub_self]
  rw [GradeProjections.extendIso_mul_range, GradeProjections.extendIso_proj, Matrix.mul_add]
  have e1 : F * Fᴴ * (F * Γ.proj g * Fᴴ) = F * Γ.proj g * Fᴴ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc F Fᴴ F, hF, Matrix.mul_one]
  rw [e1]
  split_ifs
  · rw [Matrix.mul_assoc F Fᴴ (1 - F * Fᴴ), k2, Matrix.mul_zero, add_zero]
  · rw [Matrix.mul_zero, add_zero]

end Extend

section Wire

variable {T Y G : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y] [AddCommGroup G] [Fintype G]
  [DecidableEq G] {P Q : Matrix (Y × T) (T × Y) ℂ} {R : Matrix ((Y × Y) × T) (T × (Y × Y)) ℂ}

/-- The blocks of a magic passage into a point are orthogonal projections summing to `1`. -/
theorem pinBlocks_into (hm : CheckerboardBlockProjections P) (t₀ : T) :
    PinBlocks (fun a => passageBlock P t₀ a) where
  herm a := hm.hermitian t₀ a
  orth a b := hm.rowProduct t₀ a b
  sum := hm.rowSum t₀

/-- **The position grades of the wire algebra at `t₀`** (Section 15): the grades of `End(S)` by the
shift of the outer point, `Σ_a B_a · B_(a+g)` with `B_a` the block of the passage past `Wᵛ` from `a` into `t₀`,
carried to the wire algebra by the middle cut, the complement of the cut in grade `0`. -/
def wirePinGrades (hP : P * Pᴴ = 1) (hm : CheckerboardBlockProjections P) (t₀ : T) (e : T ≃ G) :
    GradeProjections (T × (Y × Y)) G :=
  (pinGrades e (pinBlocks_into hm t₀)).extendIso (midCutF P t₀) (midCutF_iso hP t₀)

variable (hP : P * Pᴴ = 1) (hm : CheckerboardBlockProjections P) (t₀ : T) (e : T ≃ G)

/-- The pin grade projection of `g` on the middle cut is the cut of the pin grade matrix. -/
theorem wirePinGrades_mul_cut (g : G) :
    (wirePinGrades hP hm t₀ e).proj g * (midCutF P t₀ * (midCutF P t₀)ᴴ) =
      midCutF P t₀ * pinGradeMat (fun a => passageBlock P t₀ a) e g * (midCutF P t₀)ᴴ :=
  GradeProjections.extendIso_mul_range _ _ _ g

/-- The pin grade projections commute with the middle cut. -/
theorem wirePinGrades_comm (g : G) :
    (wirePinGrades hP hm t₀ e).proj g * (midCutF P t₀ * (midCutF P t₀)ᴴ) =
      midCutF P t₀ * (midCutF P t₀)ᴴ * (wirePinGrades hP hm t₀ e).proj g :=
  GradeProjections.extendIso_comm _ _ _ g

/-- The grade zero projection fixes the wire unit. -/
theorem wirePinGrades_one : (wirePinGrades hP hm t₀ e).proj 0 * wireUnit T Y = wireUnit T Y := by
  set F := midCutF P t₀
  have hF : Fᴴ * F = 1 := midCutF_iso hP t₀
  have hu : Fᴴ * wireUnit T Y = oneColumn := midCutF_read_unit hm t₀
  change (F * pinGradeMat (fun a => passageBlock P t₀ a) e 0 * Fᴴ + if (0 : G) = 0 then 1 - F * Fᴴ else 0) *
    wireUnit T Y = wireUnit T Y
  rw [pinIte_pos rfl, Matrix.add_mul, Matrix.mul_assoc, hu, Matrix.mul_assoc F,
    pinGradeMat_one e (pinBlocks_into hm t₀),
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc F, hu, add_sub_cancel]

variable (hmate : ∀ y a₁ a₀ y', P (y, a₁) (a₀, y') = Q (y', a₀) (a₁, y)) (hR : R * Rᴴ = 1) (hR' : Rᴴ * R = 1)
  (hcab : ∀ y w t a y₀ w₀, R ((y, w), t) (a, (y₀, w₀)) = ∑ b, P (y, b) (a, y₀) * Q (w, t) (b, w₀))
include hP hm hmate hcab

/-- The wire multiplication on two compressed elements of the middle cut is the compressed
    matrix-unit multiplication. -/
theorem wireMul_kron_cut (X Z : Matrix (Y × Y) (Y × Y) ℂ) :
    wireMul R hR hR' * ((midCutF P t₀ * X * (midCutF P t₀)ᴴ) ⊗ₖ (midCutF P t₀ * Z * (midCutF P t₀)ᴴ)) =
      midCutF P t₀ * (matUnitMul Y * (X ⊗ₖ Z)) * (midCutF P t₀ ⊗ₖ midCutF P t₀)ᴴ := by
  rw [Matrix.conjTranspose_kronecker, mul_kronecker_mul, mul_kronecker_mul]
  simp only [← Matrix.mul_assoc]
  rw [midCutF_mul hP hm hmate hR hR' hcab t₀]

/-- The wire multiplication maps grades `a` and `b` on the middle cut into grade `a + b`. -/
theorem wirePinGrades_mul (a b : G) :
    (wirePinGrades hP hm t₀ e).proj (a + b) * wireMul R hR hR' *
        (((wirePinGrades hP hm t₀ e).proj a * (midCutF P t₀ * (midCutF P t₀)ᴴ)) ⊗ₖ
          ((wirePinGrades hP hm t₀ e).proj b * (midCutF P t₀ * (midCutF P t₀)ᴴ))) =
      wireMul R hR hR' *
        (((wirePinGrades hP hm t₀ e).proj a * (midCutF P t₀ * (midCutF P t₀)ᴴ)) ⊗ₖ
          ((wirePinGrades hP hm t₀ e).proj b * (midCutF P t₀ * (midCutF P t₀)ᴴ))) := by
  rw [wirePinGrades_mul_cut, wirePinGrades_mul_cut, Matrix.mul_assoc,
    wireMul_kron_cut hP hm t₀ hmate hR hR' hcab, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have h1 : (wirePinGrades hP hm t₀ e).proj (a + b) * midCutF P t₀ =
      midCutF P t₀ * pinGradeMat (fun a => passageBlock P t₀ a) e (a + b) :=
    GradeProjections.extendIso_mul_iso _ _ _ _
  rw [h1, Matrix.mul_assoc (midCutF P t₀), ← Matrix.mul_assoc (pinGradeMat _ e (a + b)),
    pinGradeMat_mul_mat e (pinBlocks_into hm t₀)]

/-- When all pin blocks have the same trace, the wire multiplication restricted to two graded
    pieces of the middle cut is a coisometry up to scaling. -/
theorem wirePinGrades_coiso (c : ℂ) (htr : ∀ a, (passageBlock P t₀ a).trace = c) (g h : G) :
    wireMul R hR hR' * ((midCutF P t₀ * (midCutF P t₀)ᴴ) ⊗ₖ (midCutF P t₀ * (midCutF P t₀)ᴴ)) *
        (((wirePinGrades hP hm t₀ e).proj g * (midCutF P t₀ * (midCutF P t₀)ᴴ)) ⊗ₖ
          ((wirePinGrades hP hm t₀ e).proj h * (midCutF P t₀ * (midCutF P t₀)ᴴ))) *
        (wireMul R hR hR' * ((midCutF P t₀ * (midCutF P t₀)ᴴ) ⊗ₖ (midCutF P t₀ * (midCutF P t₀)ᴴ)))ᴴ =
      c • ((wirePinGrades hP hm t₀ e).proj (g + h) * (midCutF P t₀ * (midCutF P t₀)ᴴ)) := by
  set F := midCutF P t₀
  have hF : Fᴴ * F = 1 := midCutF_iso hP t₀
  have hFF : (F ⊗ₖ F)ᴴ * (F ⊗ₖ F) = 1 := isoRange_kron_iso F hF
  have hE : wireMul R hR hR' * ((F * Fᴴ) ⊗ₖ (F * Fᴴ)) = F * matUnitMul Y * (F ⊗ₖ F)ᴴ := by
    have h := wireMul_kron_cut hP hm t₀ hmate hR hR' hcab (1 : Matrix (Y × Y) (Y × Y) ℂ) 1
    rw [Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one] at h
    exact h
  rw [wirePinGrades_mul_cut, wirePinGrades_mul_cut, wirePinGrades_mul_cut, hE]
  set Γ := pinGradeMat (fun a => passageBlock P t₀ a) e
  have hk : (F * Γ g * Fᴴ) ⊗ₖ (F * Γ h * Fᴴ) = (F ⊗ₖ F) * (Γ g ⊗ₖ Γ h) * (F ⊗ₖ F)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  have hadj : (F * matUnitMul Y * (F ⊗ₖ F)ᴴ)ᴴ = (F ⊗ₖ F) * (matUnitMul Y)ᴴ * Fᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hk, hadj]
  calc F * matUnitMul Y * (F ⊗ₖ F)ᴴ * ((F ⊗ₖ F) * (Γ g ⊗ₖ Γ h) * (F ⊗ₖ F)ᴴ) *
        ((F ⊗ₖ F) * (matUnitMul Y)ᴴ * Fᴴ) =
        F * (matUnitMul Y * ((F ⊗ₖ F)ᴴ * (F ⊗ₖ F)) * (Γ g ⊗ₖ Γ h) * ((F ⊗ₖ F)ᴴ * (F ⊗ₖ F)) *
          (matUnitMul Y)ᴴ) * Fᴴ := by simp only [Matrix.mul_assoc]
    _ = F * (matUnitMul Y * (Γ g ⊗ₖ Γ h) * (matUnitMul Y)ᴴ) * Fᴴ := by rw [hFF, Matrix.mul_one, Matrix.mul_one]
    _ = _ := by
        rw [pinGradeMat_coiso e (pinBlocks_into hm t₀) c htr, Matrix.mul_smul, Matrix.smul_mul]

end Wire

end SymPlGH.Evaluation.Odd.Codes
