module

public import SymPlGH.Evaluation.Odd.Record.ComplexReferenceUnits
public import SymPlGH.Evaluation.Odd.Record.ComplexRootReading
public import SymPlGH.Core.AlgebraicHermitianProjectionCoordinates

/-!
# The reader ranges of the letters as sums of matrix bimodules

Lemma 13.19 (the readers `Θ_i` are orthogonal bimodule projections on
`F(Y) = R ⊗ Y`), Sections 13 and 14 (the range of a reader is a
bimodule over the reference, which decomposes over the simple blocks).

For complex record data `C` with its laws and matrix units `e_(b,j,k)` of the reference
(`ReferenceUnits`), every reader range `Θ_i F(Y_a)` is a Hilbert bimodule: the reference acts on the
left on the factor `R` (`lam`) and on the right through the passage (`rho`), the two actions commute,
are multiplicative and carry `e_(b,j,k)` to the adjoint of `e_(b,k,j)`, and commute with `Θ_i`.
Hence (`exists_letterLines`):

* the corner `N_(b,c) = e_(b,0,0) · Θ_i F(Y_a) · e_(c,0,0)` is the range of the Hermitian projection
  `Q = Θ_i λ(e_(b,0,0)) ρ(e_(c,0,0))`; it has an orthonormal basis `ξ_μ`, `μ < mult`, with algebraic
  entries;
* the vectors `w_(μ,j,k) = λ(e_(b,j,0)) ρ(e_(c,0,k)) ξ_μ` are an orthonormal basis of
  `Θ_i F(Y_a)`, on which the reference acts as on the matrix units of `M_(n_b × n_c)`:
  `z_b Θ_i F(Y_a) z_c ≅ M_(n_b × n_c) ⊗ ℂ^mult`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarConj qbarConj_embed)
open PlanarCounting.Statement (Qbar)
open scoped Kronecker Matrix

variable {C : ComplexRecordData}

/-- The inner product with zero on the left is zero. -/
theorem cinner_zero_left {X : Type} [Fintype X] (w : X → ℂ) : cinner 0 w = 0 := by
  simp [cinner]

/-- The inner product with zero on the right is zero. -/
theorem cinner_zero_right {X : Type} [Fintype X] (v : X → ℂ) : cinner v 0 = 0 := by
  simp [cinner]

/-- The inner product is additive over sums in the left argument. -/
theorem cinner_sum_left {X ι : Type} [Fintype X] [Fintype ι] (v : ι → X → ℂ) (w : X → ℂ) :
    cinner (∑ i, v i) w = ∑ i, cinner (v i) w := by
  simp only [cinner, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- The inner product is conjugate linear in the left argument. -/
theorem cinner_smul_left {X : Type} [Fintype X] (v w : X → ℂ) (c : ℂ) :
    cinner (c • v) w = starRingEnd ℂ c * cinner v w := by
  simp only [cinner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Moving a matrix across the Hermitian product. -/
theorem cinner_mulVec {X : Type} [Fintype X] (A : Matrix X X ℂ) (v w : X → ℂ) :
    cinner v (A *ᵥ w) = cinner (Aᴴ *ᵥ v) w := by
  simp only [cinner, mulVec, dotProduct, conjTranspose_apply, map_sum, map_mul, Finset.mul_sum,
    Finset.sum_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    ring

/-- A matrix is determined by its action on all vectors. -/
theorem matrix_ext_mulVec {X : Type} [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ}
    (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B := by
  ext i j
  have e := congrFun (h (Pi.single j 1)) i
  simpa [mulVec, dotProduct, Pi.single_apply] using e

variable (U : C.ReferenceUnits)

/-- **An adjoint is determined on the matrix units.** -/
theorem conjTranspose_eq_of_units (A B : Matrix (Fin C.rdim) (Fin C.rdim) ℂ)
    (h : ∀ b j k b' j' k', cinner (U.unit b j k) (A *ᵥ U.unit b' j' k') =
      cinner (B *ᵥ U.unit b j k) (U.unit b' j' k')) : Aᴴ = B := by
  have h1 : ∀ b j k y, cinner (U.unit b j k) (A *ᵥ y) = cinner (B *ᵥ U.unit b j k) y := by
    intro b j k y
    rw [U.expand y]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, cinner_sum_right, cinner_smul_right, h]
  have h2 : ∀ x y, cinner x (A *ᵥ y) = cinner (B *ᵥ x) y := by
    intro x y
    rw [U.expand x]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, cinner_sum_left, cinner_smul_left, h1]
  ext i j
  have e := h2 (Pi.single j 1) (Pi.single i 1)
  simp [cinner, mulVec, dotProduct, Pi.single_apply] at e
  rw [conjTranspose_apply, e]
  simp

/-- The right multiplications by matrix units are adjoint: `R(e_(b,j,k))^* = R(e_(b,k,j))`. -/
theorem rightMul_unit_conjTranspose (b : Fin U.blocks) (j k : Fin (U.size b)) :
    (C.rightMul (U.unit b j k))ᴴ = C.rightMul (U.unit b k j) := by
  apply conjTranspose_eq_of_units U
  intro b₁ j₁ k₁ b₂ j₂ k₂
  rw [← prod_eq_rightMul, ← prod_eq_rightMul]
  by_cases h2 : b₂ = b
  · subst h2
    by_cases h1 : b₁ = b₂
    · subst h1
      simp only [U.unit_mul, dite_true]
      split_ifs <;> simp_all [cinner_zero_left, cinner_zero_right, U.unit_inner, @eq_comm _ j]
    · simp only [U.unit_mul, dite_true, h1, dite_false, cinner_zero_left]
      split_ifs <;> simp [U.unit_inner, h1, cinner_zero_right]
  · simp only [U.unit_mul, h2, dite_false, cinner_zero_right]
    by_cases h1 : b₁ = b
    · subst h1
      simp only [dite_true]
      split_ifs <;> simp [U.unit_inner, Ne.symm h2, cinner_zero_left]
    · simp [h1, cinner_zero_left]

variable (C) in
/-- The left action `λ(z) = L_z ⊗ I` of the reference on `F(Y_a) = R ⊗ Y_a`. -/
def lam (a : Fin C.letters) (z : Fin C.rdim → ℂ) :
    Matrix (Fin C.rdim × Fin (C.letterDim a)) (Fin C.rdim × Fin (C.letterDim a)) ℂ :=
  C.leftMul z ⊗ₖ (1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ)

variable (C) in
/-- The right action `ρ(z) = c^{-1} (I ⊗ R_z) c` of the reference on `F(Y_a)` through the passage. -/
def rho (a : Fin C.letters) (z : Fin C.rdim → ℂ) :
    Matrix (Fin C.rdim × Fin (C.letterDim a)) (Fin C.rdim × Fin (C.letterDim a)) ℂ :=
  rightActM C.mul (C.passage a)ᴴ z

/-- Entrywise formula for the left action applied to a vector. -/
theorem lam_mulVec_apply (a : Fin C.letters) (z : Fin C.rdim → ℂ)
    (v : Fin C.rdim × Fin (C.letterDim a) → ℂ) (p : Fin C.rdim × Fin (C.letterDim a)) :
    (C.lam a z *ᵥ v) p = ∑ q, C.leftMul z p.1 q * v (q, p.2) := by
  simp only [lam, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entrywise formula for the right action applied to a vector. -/
theorem rho_mulVec_apply (a : Fin C.letters) (z : Fin C.rdim → ℂ)
    (v : Fin C.rdim × Fin (C.letterDim a) → ℂ) (p : Fin C.rdim × Fin (C.letterDim a)) :
    (C.rho a z *ᵥ v) p = ∑ q, ∑ s, C.rightAct a p (q, s) * v q * z s := by
  simp only [rho, rightActM, mulVec, dotProduct, of_apply, ComplexRecordData.rightAct, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

variable (laws : C.Laws)
include laws

/-- The left action is multiplicative. -/
theorem lam_prod (a : Fin C.letters) (z w : Fin C.rdim → ℂ) :
    C.lam a (C.prod z w) = C.lam a z * C.lam a w := by
  rw [lam, lam, lam, leftMul_prod laws.to_reference_laws, ← mul_kronecker_mul, Matrix.mul_one]

/-- The left action of the unit is the identity. -/
theorem lam_unit (a : Fin C.letters) : C.lam a C.unit = 1 := by
  have h : C.leftMul C.unit = 1 := by
    ext i b
    simp only [ComplexRecordData.leftMul, of_apply, Matrix.one_apply]
    rw [← laws.unit_mul i b]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [lam, h, one_kronecker_one]

/-- The left action of the star is the adjoint. -/
theorem lam_star (a : Fin C.letters) (z : Fin C.rdim → ℂ) :
    (C.lam a z)ᴴ = C.lam a (C.star z) := by
  rw [lam, lam, conjTranspose_kronecker, conjTranspose_one,
    leftMul_star laws.to_reference_laws.specialDaggerFrobenius]

/-- The right action reverses products. -/
theorem rho_mul (a : Fin C.letters) (w w' : Fin C.rdim → ℂ) :
    C.rho a w * C.rho a w' = C.rho a (C.prod w' w) := by
  rw [rho, rho, rho, rightActM_mul' _ _ laws.mul_assoc (laws.to_reference_laws.hcm a)]
  rfl

/-- The right action of the unit is the identity. -/
theorem rho_unit (a : Fin C.letters) : C.rho a C.unit = 1 := by
  refine rightActM_unit _ _ _
    (inverse_unitLaw C.unit (C.passage a) (C.passage a)ᴴ (laws.passage_unitary_left a)
      (laws.passage_unit a))
    (fun i a' => by rw [← laws.mul_unit i a']; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- The adjoint of the right action of the matrix unit `(j, k)` is the right action of the matrix
    unit `(k, j)`. -/
theorem rho_unit_conjTranspose (U : C.ReferenceUnits) (a : Fin C.letters) (b : Fin U.blocks)
    (j k : Fin (U.size b)) : (C.rho a (U.unit b j k))ᴴ = C.rho a (U.unit b k j) := by
  have conj := fun z => rightActM_eq_conj C.mul (C.passage a) (C.passage a)ᴴ
    (laws.passage_unitary_left a) (laws.to_reference_laws.hcm a) z
  rw [rho, rho, conj, conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one]
  have h := rightMul_unit_conjTranspose U b j k
  change (rightMulM C.mul (U.unit b j k))ᴴ = rightMulM C.mul (U.unit b k j) at h
  rw [h, Matrix.mul_assoc]

/-- Left and right actions commute. -/
theorem lam_rho_comm (a : Fin C.letters) (z w : Fin C.rdim → ℂ) :
    C.lam a z * C.rho a w = C.rho a w * C.lam a z := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [lam, rho, rightActM, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, of_apply,
    Fintype.sum_prod_type, ComplexRecordData.leftMul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set X : Fin C.rdim → ℂ := fun s => ∑ b, (C.passage a)ᴴ (s, p₂) (q₂, b) * w b
  have key : ∀ x s, ∑ t, C.mul p₁ (x, t) * C.mul t (q₁, s) = ∑ t, C.mul p₁ (t, s) * C.mul t (x, q₁) :=
    fun x s => (laws.mul_assoc p₁ x q₁ s).symm
  calc ∑ t, (∑ x, C.mul p₁ (x, t) * z x) * ∑ s, C.mul t (q₁, s) * X s
        = ∑ x, ∑ s, z x * X s * ∑ t, C.mul p₁ (x, t) * C.mul t (q₁, s) := by
          simp only [Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun p => (p.2.2, p.2.1, p.1), fun p => (p.2.2, p.2.1, p.1),
            fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ x, ∑ s, z x * X s * ∑ t, C.mul p₁ (t, s) * C.mul t (x, q₁) := by simp only [key]
    _ = ∑ t, (∑ s, C.mul p₁ (t, s) * X s) * ∑ x, C.mul t (x, q₁) * z x := by
          simp only [Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun p => (p.2.2, p.1, p.2.1), fun p => (p.2.1, p.2.2, p.1),
            fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

omit laws in
/-- Entrywise formula for the right action. -/
theorem rho_apply (a : Fin C.letters) (w : Fin C.rdim → ℂ) (p q : Fin C.rdim × Fin (C.letterDim a)) :
    C.rho a w p q = ∑ s, C.rightAct a p (q, s) * w s := by
  simp only [rho, rightActM, of_apply, ComplexRecordData.rightAct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The readers commute with the left action (`reader_left`). -/
theorem reader_lam (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a))) (z : Fin C.rdim → ℂ) :
    C.reader a i * C.lam a z = C.lam a z * C.reader a i := by
  ext p ⟨b₀, y⟩
  simp only [lam, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ComplexRecordData.leftMul, of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h := fun a₀ => laws.reader_left a i p a₀ b₀ y
  calc ∑ t, C.reader a i p (t, y) * ∑ x, C.mul t (x, b₀) * z x
        = ∑ x, z x * ∑ t, C.reader a i p (t, y) * C.mul t (x, b₀) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x, z x * ∑ s, ∑ y₁, C.mul p.1 (x, s) * (if y₁ = p.2 then 1 else 0) *
          C.reader a i (s, y₁) (b₀, y) := by simp only [h]
    _ = _ := by
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The readers commute with the right action (`reader_right`). -/
theorem reader_rho (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a))) (w : Fin C.rdim → ℂ) :
    C.reader a i * C.rho a w = C.rho a w * C.reader a i := by
  ext p q
  have hs : ∀ s, ∑ r, C.reader a i p r * C.rightAct a r (q, s) =
      ∑ r, C.rightAct a p (r, s) * C.reader a i r q := by
    intro s
    have e : ∑ j, C.reader a i p j * C.rightAct a j (q, s) = ∑ j, C.rightAct a p j *
        (C.reader a i ⊗ₖ (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ)) j (q, s) :=
      congrFun₂ (laws.reader_right a i) p (q, s)
    rw [e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single s]
    · simp [kroneckerMap_apply]
    · intro s' _ hs'; simp [kroneckerMap_apply, Matrix.one_apply, hs']
    · simp
  calc ∑ r, C.reader a i p r * C.rho a w r q
        = ∑ s, (∑ r, C.reader a i p r * C.rightAct a r (q, s)) * w s := by
          simp only [rho_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, (∑ r, C.rightAct a p (r, s) * C.reader a i r q) * w s := by simp only [hs]
    _ = ∑ r, C.rho a w p r * C.reader a i r q := by
          simp only [rho_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit laws in
/-- The left action is additive over finite sums. -/
theorem lam_sum (a : Fin C.letters) {ι : Type} [Fintype ι] (z : ι → Fin C.rdim → ℂ) :
    C.lam a (∑ t, z t) = ∑ t, C.lam a (z t) := by
  ext p q
  simp only [lam, kroneckerMap_apply, ComplexRecordData.leftMul, of_apply, Matrix.sum_apply,
    Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

omit laws in
/-- The right action is additive over finite sums. -/
theorem rho_sum (a : Fin C.letters) {ι : Type} [Fintype ι] (z : ι → Fin C.rdim → ℂ) :
    C.rho a (∑ t, z t) = ∑ t, C.rho a (z t) := rightActM_sum _ _ z

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
