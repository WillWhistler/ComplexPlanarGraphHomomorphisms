module

public import SymPlGH.Evaluation.Odd.Record.ComplexExpect
public import SymPlGH.Evaluation.Odd.Record.ComplexReaders

/-!
# The central expectation is the projection onto the centre

Section 13 (the reference is a special dagger Frobenius algebra; the reading of the
record at a block character of the centre). For `m^*(1) = Σ_i a_i ⊗ b_i` the map
`E x = Σ_i a_i x b_i` takes values in the centre, because `m^*` is a map of bimodules (both Frobenius
laws, the second the adjoint of the first), and it fixes every central element, because
`m m^*(1) = 1` (special). Hence `E` is idempotent (`centralExpect_idem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix

variable {C : ComplexRecordData}

/-- The basis vector `e_a` of the reference. -/
abbrev basisVec (C : ComplexRecordData) (a : Fin C.rdim) : Fin C.rdim → ℂ := Pi.single a 1

/-- The copairing `m^*(1)`, at `(a, b)`. -/
abbrev copair (C : ComplexRecordData) : Fin C.rdim × Fin C.rdim → ℂ := C.comul *ᵥ C.unit

/-- **The copairing is balanced** (both Frobenius laws, the second the adjoint of the first):
`Σ_a m(e_c, e_a) ⊗ ... `, in coordinates `Σ_a m_{p,(c,a)} w_{(a,q)} = Σ_b w_{(p,b)} m_{q,(b,c)}`. -/
theorem copair_balanced (laws : C.ReferenceLaws) (c p q : Fin C.rdim) :
    ∑ a, C.mul p (c, a) * C.copair (a, q) = ∑ b, C.copair (p, b) * C.mul q (b, c) := by
  have left : ∑ a, C.mul p (c, a) * C.copair (a, q) = C.comul (p, q) c := by
    simp only [copair, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ a, C.mul p (c, a) * (C.comul (a, q) j * C.unit j)
        = ∑ j, C.unit j * ∑ t, C.mul p (c, t) * C.comul (t, q) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = ∑ j, C.unit j * ∑ t, C.comul (p, q) t * C.mul t (c, j) := by
          simp only [laws.frobenius]
      _ = ∑ t, C.comul (p, q) t * ∑ j, C.unit j * C.mul t (c, j) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = C.comul (p, q) c := by
          simp only [laws.mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
  have right : ∑ b, C.copair (p, b) * C.mul q (b, c) = C.comul (p, q) c := by
    have adj : ∀ j, ∑ b, C.comul (p, b) j * C.mul q (b, c) = ∑ t, C.mul t (j, c) * C.comul (p, q) t := by
      intro j
      have h := congrArg (starRingEnd ℂ) (laws.frobenius j c p q)
      simp only [map_sum, map_mul, ComplexRecordData.comul, Matrix.conjTranspose_apply,
        RCLike.star_def, RCLike.conj_conj] at h
      simpa only [ComplexRecordData.comul, Matrix.conjTranspose_apply, RCLike.star_def] using h
    simp only [copair, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ b, C.comul (p, b) j * C.unit j * C.mul q (b, c)
        = ∑ j, C.unit j * ∑ b, C.comul (p, b) j * C.mul q (b, c) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = ∑ j, C.unit j * ∑ t, C.mul t (j, c) * C.comul (p, q) t := by
          simp only [adj]
      _ = ∑ t, C.comul (p, q) t * ∑ j, C.unit j * C.mul t (j, c) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = C.comul (p, q) c := by
          simp only [laws.unit_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
  rw [left, right]

/-- **The central expectation takes central values** (both Frobenius laws and associativity). -/
theorem centralExpect_central (laws : C.ReferenceLaws) (x : Fin C.rdim → ℂ) :
    C.IsCentral (C.centralExpect x) := by
  have hm := laws.mul_assoc
  have bal := copair_balanced laws
  ext i b0
  simp only [ComplexRecordData.leftMul, ComplexRecordData.rightMul, Matrix.of_apply]
  have L : ∑ s, C.mul i (s, b0) * C.centralExpect x s =
      ∑ a, ∑ t, ∑ c, ∑ s, x c * C.mul t (a, c) * C.mul i (t, s) * ∑ a', C.mul a (b0, a') * C.copair (a', s) := by
    have e1 : ∑ s, C.mul i (s, b0) * C.centralExpect x s =
        ∑ a, ∑ b, ∑ t, ∑ c, C.copair (a, b) * x c * C.mul t (a, c) * ∑ s, C.mul i (s, b0) * C.mul s (t, b) := by
      simp only [centralExpect, Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun q => (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.1),
        fun q => (q.2.2.2.2, q.1, q.2.1, q.2.2.1, q.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    rw [e1]
    simp only [hm i]
    have e3 : ∑ a, ∑ b, ∑ t, ∑ c, C.copair (a, b) * x c * C.mul t (a, c) * ∑ s, C.mul i (t, s) * C.mul s (b, b0) =
        ∑ a, ∑ t, ∑ c, ∑ s, x c * C.mul t (a, c) * C.mul i (t, s) * ∑ b, C.copair (a, b) * C.mul s (b, b0) := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun q => (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.2.1),
        fun q => (q.1, q.2.2.2.2, q.2.1, q.2.2.1, q.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    rw [e3]
    simp only [← bal]
  have R : ∑ s, C.mul i (b0, s) * C.centralExpect x s =
      ∑ a, ∑ b, ∑ c, ∑ s, C.copair (a, b) * x c * C.mul i (s, b) * ∑ t, C.mul s (t, c) * C.mul t (b0, a) := by
    have e1 : ∑ s, C.mul i (b0, s) * C.centralExpect x s =
        ∑ a, ∑ b, ∑ t, ∑ c, C.copair (a, b) * x c * C.mul t (a, c) * ∑ s, C.mul i (b0, s) * C.mul s (t, b) := by
      simp only [centralExpect, Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun q => (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.1),
        fun q => (q.2.2.2.2, q.1, q.2.1, q.2.2.1, q.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    rw [e1]
    simp only [← hm i b0]
    have e3 : ∑ a, ∑ b, ∑ t, ∑ c, C.copair (a, b) * x c * C.mul t (a, c) * ∑ s, C.mul i (s, b) * C.mul s (b0, t) =
        ∑ a, ∑ b, ∑ c, ∑ s, C.copair (a, b) * x c * C.mul i (s, b) * ∑ t, C.mul s (b0, t) * C.mul t (a, c) := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun q => (q.1, q.2.1, q.2.2.2.1, q.2.2.2.2, q.2.2.1),
        fun q => (q.1, q.2.1, q.2.2.2.2, q.2.2.1, q.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    rw [e3]
    simp only [← hm]
  rw [L, R]
  simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q => (q.2.2.2.2, q.2.2.2.1, q.2.2.1, q.2.1, q.1),
    fun q => (q.2.2.2.2, q.2.2.2.1, q.2.2.1, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩ _ _
    (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- **The central expectation fixes the centre** (`m m^*(1) = 1`). -/
theorem centralExpect_of_central (laws : C.ReferenceLaws) (z : Fin C.rdim → ℂ) (hz : C.IsCentral z) :
    C.centralExpect z = z := by
  have cz : ∀ t a, ∑ c, C.mul t (a, c) * z c = ∑ c, C.mul t (c, a) * z c := fun t a =>
    (congrFun₂ hz t a).symm
  have sp : ∀ t, ∑ a, ∑ b, C.copair (a, b) * C.mul t (a, b) = C.unit t := by
    intro t
    have h := congrFun (congrArg (· *ᵥ C.unit) laws.special) t
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    rw [← h]
    simp only [copair, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun q => (q.2.2, q.1, q.2.1), fun q => (q.2.1, q.2.2, q.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  funext k
  simp only [centralExpect, cz]
  calc ∑ a, ∑ b, C.copair (a, b) * ∑ t, C.mul k (t, b) * ∑ c, C.mul t (c, a) * z c
      = ∑ c, z c * ∑ t, C.mul k (c, t) * ∑ a, ∑ b, C.copair (a, b) * C.mul t (a, b) := by
        have h := laws.mul_assoc k
        calc ∑ a, ∑ b, C.copair (a, b) * ∑ t, C.mul k (t, b) * ∑ c, C.mul t (c, a) * z c
            = ∑ a, ∑ b, ∑ c, C.copair (a, b) * z c * ∑ t, C.mul k (t, b) * C.mul t (c, a) := by
              simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
              exact Fintype.sum_equiv ⟨fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1),
                fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
                (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
          _ = ∑ a, ∑ b, ∑ c, C.copair (a, b) * z c * ∑ t, C.mul k (c, t) * C.mul t (a, b) := by
              simp only [h]
          _ = _ := by
              simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
              exact Fintype.sum_equiv ⟨fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1),
                fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
                (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = z k := by
        simp only [sp]
        have mu : ∀ c, ∑ t, C.mul k (c, t) * C.unit t = if k = c then 1 else 0 := fun c => by
          rw [← laws.mul_unit k c]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        simp only [mu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The reading `χ ∘ E`** for a product `m` and a unit `u`, as a functional:
`ζ_i = Σ_k χ_k (E e_i)_k`. -/
def expectReadingOf {r : ℕ} (m : Matrix (Fin r) (Fin r × Fin r) ℂ) (u : Fin r → ℂ) (χ : Fin r → ℂ) :
    Fin r → ℂ := fun i =>
  ∑ k, χ k * ∑ a, ∑ b, (mᴴ *ᵥ u) (a, b) * ∑ t, m k (t, b) * m t (a, i)

/-- The reading `χ ∘ E` reads `x` as `χ(E x)`. -/
theorem expectReading_read {χ : Fin C.rdim → ℂ} (hr : C.reading = expectReadingOf C.mul C.unit χ)
    (x : Fin C.rdim → ℂ) :
    ∑ i, C.reading i * x i = ∑ k, χ k * C.centralExpect x k := by
  rw [hr]
  simp only [expectReadingOf, centralExpect, copair, ComplexRecordData.comul, Finset.mul_sum, Finset.sum_mul,
    ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q => (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.1),
    fun q => (q.2.2.2.2, q.1, q.2.1, q.2.2.1, q.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
