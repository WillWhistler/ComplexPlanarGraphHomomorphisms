module

public import SymPlGH.Core.FrobeniusUnitRegularTrace
public import SymPlGH.Core.FrobeniusPointAdjoint
public import SymPlGH.Core.Matrix.MatrixColumnTensor

/-!
# Rank fractions in a special dagger Frobenius algebra with the standard form (Lemma 15.16)

In a block `M_n` with this form, `m^*(x) = n^{-1}` times
the sum over `a, b` of `E_(a b) ⊗ E_(b a) x`, so `m (R(z) ⊗ I) m^* = n^{-1}` times the sum of
`E_(a b) z E_(b a) = (rank z / n) I`; comparing with `h_R^{-1} I`, every `z^R_r` has rank `n / h_R`
in every block (Lemma 15.16).

Block-free form. For a special dagger Frobenius algebra (`SpecialDaggerFrobeniusMatrix m η 1`) whose
unit functional is the trace of the left regular representation `L`:

* `trace_conj_left`: `Tr(m (C ⊗ I) m^*) = Tr C` for every operator `C`;
* `trace_rightAction`: `Tr R_y = Tr L_y` (the Frobenius pairing intertwines `R_y^T` with `L_y`, and
  it is invertible by the cup);
* `trace_leftAction_central_mul`: if `m (R_z ⊗ I) m^* = h^{-1} I` (the one-leg identity), then for
  every central `f`, `h · Tr(L_f L_z) = Tr(L_f)`. On a simple block `M_n` with `f` its unit,
  `Tr(L_f L_z) = n · rank z` and `Tr(L_f) = n²`: this is "rank `n / h` in every block".
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Right multiplication by `a`, `x ↦ m(x ⊗ a)`. -/
def frobeniusRightAction (m : Matrix X (X × X) ℂ) (a : Matrix X Unit ℂ) : Matrix X X ℂ :=
  m * insertRightUnit a

/-- Entries of the Frobenius left action. -/
theorem frobeniusLeftAction_apply (m : Matrix X (X × X) ℂ) (a : Matrix X Unit ℂ) (i j : X) :
    frobeniusLeftAction m a i j = ∑ k, m i (k, j) * a k () := by
  simp only [frobeniusLeftAction, insertLeftUnit, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entries of the Frobenius right action. -/
theorem frobeniusRightAction_apply (m : Matrix X (X × X) ℂ) (a : Matrix X Unit ℂ) (i j : X) :
    frobeniusRightAction m a i j = ∑ k, m i (j, k) * a k () := by
  simp only [frobeniusRightAction, insertRightUnit, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- The value of the unit functional at a basis point under the standard form. -/
private theorem standard_point {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (standard : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace) (s : X) :
    ∑ q, m q (s, q) = star (η s ()) := by
  have h := standard (Matrix.single s () 1)
  simp only [Matrix.trace, Matrix.diag, frobeniusLeftAction_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply, and_true, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h.symm

/-- **`Tr(m (C ⊗ I) m^*) = Tr C`** in a special dagger Frobenius algebra with the standard form. -/
theorem trace_conj_left {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (standard : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace) (C : Matrix X X ℂ) :
    (m * (C ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ).trace = C.trace := by
  have fr : ∀ p q p' q', ∑ i, star (m i (p, q)) * m i (p', q') =
      ∑ t, m p (p', t) * star (m q' (t, q)) := by
    intro p q p' q'
    have h := congrFun (congrFun laws.frobenius (p, q)) (p', q')
    simp only [Matrix.mul_apply, multiplyFirstPair, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, Fintype.sum_prod_type, id,
      Equiv.prodAssoc_symm_apply] at h
    rw [h]
    rw [Finset.sum_eq_single p' (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single q (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp
  have ru : ∀ i a, ∑ k, m i (a, k) * η k () = if i = a then 1 else 0 := by
    intro i a
    have h := congrFun (congrFun laws.rightUnit i) a
    simp only [insertRightUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, id, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] at h
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)] at h
    simpa using h
  have st := standard_point standard
  calc
    _ = ∑ p, ∑ p', C p' p * ∑ q, ∑ i, star (m i (p, q)) * m i (p', q) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.1, x.2.2.2, x.2.2.1, x.1),
        fun z => (z.2.2.2, z.1, z.2.2.1, z.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ p, ∑ p', C p' p * ∑ t, m p (p', t) * star (∑ q, m q (t, q)) := by
      simp only [fr, star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [st, star_star, ru, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Matrix.trace, Matrix.diag]

/-- Associativity in coordinates. -/
private theorem assoc_entry {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (l a b c : X) :
    ∑ t, m l (t, c) * m t (a, b) = ∑ t, m l (a, t) * m t (b, c) := by
  have h := congrFun (congrFun laws.assoc l) (a, b, c)
  simp only [Matrix.mul_apply, multiplyFirstPair, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- **`Tr R_y = Tr L_y`** in a special dagger Frobenius algebra. -/
theorem trace_rightAction {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (y : Matrix X Unit ℂ) :
    (frobeniusRightAction m y).trace = (frobeniusLeftAction m y).trace := by
  let B : Matrix X X ℂ := Matrix.of fun i j => ∑ k, star (η k ()) * m k (i, j)
  let D := frobeniusCupMatrix m η
  have DB : D * Bᵀ = 1 := by
    have h := frobeniusCupMatrix_mul_conjugate m η laws Matrix.conjTranspose_one (Matrix.one_mul _)
      (by rw [Matrix.one_kronecker_one, Matrix.mul_one]) (by rw [Matrix.one_kronecker_one, Matrix.mul_one])
    convert h using 2
    ext i j
    simp only [B, frobeniusCupMatrix, Matrix.transpose_apply, Matrix.of_apply, Matrix.map_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have BD : B * Dᵀ = 1 := by
    have := congrArg Matrix.transpose DB
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  have DtB : Dᵀ * B = 1 := mul_eq_one_comm.mp BD
  have inter : (frobeniusRightAction m y)ᵀ * B = B * frobeniusLeftAction m y := by
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, frobeniusRightAction_apply,
      frobeniusLeftAction_apply]
    calc
      _ = ∑ l, ∑ k, star (η l ()) * y k () * ∑ t, m l (t, j) * m t (i, k) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.1, x.2.2, x.1), fun z => (z.2.2, z.1, z.2.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ l, ∑ k, star (η l ()) * y k () * ∑ t, m l (i, t) * m t (k, j) := by
        simp only [assoc_entry laws]
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.2, x.2.1, x.1), fun z => (z.2.2, z.2.1, z.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  calc
    _ = ((frobeniusRightAction m y)ᵀ * B * Dᵀ).trace := by
      rw [Matrix.mul_assoc, BD, Matrix.mul_one, Matrix.trace_transpose]
    _ = (frobeniusLeftAction m y * (Dᵀ * B)).trace := by
      rw [inter, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [DtB, Matrix.mul_one]

/-- The product `f z` of two elements, as a column. -/
def frobeniusProduct (m : Matrix X (X × X) ℂ) (f z : Matrix X Unit ℂ) : Matrix X Unit ℂ :=
  m * columnTensor f z

omit [DecidableEq X] in
private theorem frobeniusProduct_apply (m : Matrix X (X × X) ℂ) (f z : Matrix X Unit ℂ) (k : X) :
    frobeniusProduct m f z k () = ∑ a, ∑ b, m k (a, b) * f a () * z b () := by
  simp only [frobeniusProduct, Matrix.mul_apply, columnTensor_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `R_z R_f = R_{f z}`. -/
theorem rightAction_mul {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (f z : Matrix X Unit ℂ) :
    frobeniusRightAction m z * frobeniusRightAction m f =
      frobeniusRightAction m (frobeniusProduct m f z) := by
  ext i j
  simp only [Matrix.mul_apply, frobeniusRightAction_apply, frobeniusProduct_apply]
  calc
    _ = ∑ k, ∑ l, z k () * f l () * ∑ t, m i (t, k) * m t (j, l) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2, x.2.1, x.1), fun z => (z.2.2, z.2.1, z.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ k, ∑ l, z k () * f l () * ∑ t, m i (j, t) * m t (l, k) := by
      simp only [assoc_entry laws]
    _ = _ := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2, x.2.1, x.1), fun z => (z.2.2, z.2.1, z.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- `L_{f z} = L_f L_z`. -/
theorem leftAction_product {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (f z : Matrix X Unit ℂ) :
    frobeniusLeftAction m (frobeniusProduct m f z) =
      frobeniusLeftAction m f * frobeniusLeftAction m z := by
  ext i j
  simp only [Matrix.mul_apply, frobeniusLeftAction_apply, frobeniusProduct_apply]
  calc
    _ = ∑ a, ∑ b, f a () * z b () * ∑ t, m i (t, j) * m t (a, b) := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.1, x.2.2, x.1), fun z => (z.2.2, z.1, z.2.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ a, ∑ b, f a () * z b () * ∑ t, m i (a, t) * m t (b, j) := by
      simp only [assoc_entry laws]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2, x.2.1, x.1), fun z => (z.2.2, z.2.1, z.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- **Rank fractions from the one-leg identity** (Lemma 15.16). If `m (R_z ⊗ I) m^* = h^{-1} I`, then
for every central `f`, `h · Tr(L_f L_z) = Tr(L_f)`. -/
theorem trace_leftAction_central_mul {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (standard : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
    (z f : Matrix X Unit ℂ) (h : ℂ) (hh : h ≠ 0)
    (central : frobeniusLeftAction m f = frobeniusRightAction m f)
    (oneLeg : m * (frobeniusRightAction m z ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ = h⁻¹ • 1) :
    h * (frobeniusLeftAction m f * frobeniusLeftAction m z).trace = (frobeniusLeftAction m f).trace := by
  have pull := frobeniusLeftAction_pull_comultiplication f laws Matrix.conjTranspose_one (Matrix.one_mul _)
    (by rw [Matrix.one_kronecker_one, Matrix.mul_one]) (by rw [Matrix.one_kronecker_one, Matrix.mul_one])
  have key : h⁻¹ * (frobeniusLeftAction m f).trace =
      (frobeniusLeftAction m f * frobeniusLeftAction m z).trace := by
    calc
      _ = (frobeniusLeftAction m f * (m * (frobeniusRightAction m z ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ)).trace := by
        rw [oneLeg, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      _ = (m * ((frobeniusRightAction m z * frobeniusLeftAction m f) ⊗ₖ (1 : Matrix X X ℂ)) * mᴴ).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, pull, ← Matrix.mul_assoc, Matrix.mul_assoc m,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = (frobeniusRightAction m z * frobeniusLeftAction m f).trace := trace_conj_left laws standard _
      _ = _ := by
        conv_lhs => rw [central, rightAction_mul laws, trace_rightAction laws, leftAction_product laws]
  rw [← key, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]

end SymPlGH.Evaluation.Odd.Structure
