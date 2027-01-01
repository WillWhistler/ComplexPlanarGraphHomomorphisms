module

public import SymPlGH.Evaluation.Frames.Point

/-!
# The diagonal lemma

See Section 13, in coordinates. An actual
unitary `R` on two copies of a code which exchanges `η` with every vector
in either order and passes one basis point by the point flip satisfies
`R Δ = Δ` at finite type. No symmetry or braid identity is used.

The finite-type hypotheses are the four positive-power conditions the
proof uses: for `C*C` and its point-lemma compression, and for `W*W` and
its compression, where `C` is read from `R Ω = (C ⊗ I) Ω` and
`W = Δ* (C* ⊗ I) R Δ`.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped Matrix Kronecker ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `η* ⊗ I`, contracting the first leg with `η`. -/
def leftRead (X : Type) [DecidableEq X] : Matrix X (X × X) ℂ := fun j kl => if kl.2 = j then 1 else 0

/-- `I ⊗ η*`, contracting the second leg with `η`. -/
def rightRead (X : Type) [DecidableEq X] : Matrix X (X × X) ℂ := fun j kl => if kl.1 = j then 1 else 0

/-- The vector `Ω = Δ η`. -/
def omega (X : Type) [Fintype X] [DecidableEq X] : X × X → ℂ := copyMatrix X *ᵥ eta X

/-- The matrix `C` with `R Ω = (C ⊗ I) Ω`. -/
def omegaMatrix (R : Matrix (X × X) (X × X) ℂ) : Matrix X X ℂ := fun a i => (R *ᵥ omega X) (a, i)

/-- `(C* ⊗ I) R`. -/
def correctedPassage (R : Matrix (X × X) (X × X) ℂ) : Matrix (X × X) (X × X) ℂ :=
  ((omegaMatrix R)ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * R

/-- `W = Δ* (C* ⊗ I) R Δ`. -/
def compressedPassage (R : Matrix (X × X) (X × X) ℂ) : Matrix X X ℂ :=
  (copyMatrix X)ᴴ * correctedPassage R * copyMatrix X

/-- The vector `omega X` is the indicator of the diagonal pairs `(k, k)`. -/
theorem omega_apply (kl : X × X) : omega X kl = if kl.1 = kl.2 then 1 else 0 := by
  rw [omega, copyMatrix_mulVec_eta]

/-- The adjoint left reading sends the basis vector at `j` to the tensor of `eta X` with that basis
    vector. -/
theorem leftRead_conjTranspose_mulVec_single (j : X) :
    (leftRead X)ᴴ *ᵥ Pi.single j 1 = tensorVec (eta X) (Pi.single j 1) := by
  funext kl
  simp [leftRead, mulVec, dotProduct, tensorVec, eta, Pi.single_apply, apply_ite star]

/-- The adjoint right reading sends the basis vector at `j` to the tensor of that basis vector with
    `eta X`. -/
theorem rightRead_conjTranspose_mulVec_single (j : X) :
    (rightRead X)ᴴ *ᵥ Pi.single j 1 = tensorVec (Pi.single j 1) (eta X) := by
  funext kl
  simp [rightRead, mulVec, dotProduct, tensorVec, eta, Pi.single_apply, apply_ite star]

/-- The left reading after the copy is the identity. -/
theorem leftRead_mul_copy : leftRead X * copyMatrix X = 1 := by
  funext j i
  simp only [Matrix.mul_apply, leftRead, copyMatrix, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp [ite_and]
  · simp [ite_and, h]

/-- The right reading after the copy is the identity. -/
theorem rightRead_mul_copy : rightRead X * copyMatrix X = 1 := by
  funext j i
  simp only [Matrix.mul_apply, rightRead, copyMatrix, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp [ite_and]
  · simp [ite_and, h]

/-- The left reading of `omega` is `eta`. -/
theorem leftRead_mulVec_omega : leftRead X *ᵥ omega X = eta X := by
  funext j
  simp [leftRead, mulVec, dotProduct, omega_apply, Fintype.sum_prod_type, eta]

/-- The right reading of `omega` is `eta`. -/
theorem rightRead_mulVec_omega : rightRead X *ᵥ omega X = eta X := by
  funext j
  simp [rightRead, mulVec, dotProduct, omega_apply, Fintype.sum_prod_type, eta]

section Lemma

variable (R : Matrix (X × X) (X × X) ℂ) (p : X)

/-- The hypotheses of the diagonal lemma. -/
structure DiagonalHypotheses : Prop where
  unitaryLeft : Rᴴ * R = 1
  unitaryRight : R * Rᴴ = 1
  etaLeft : ∀ x, R *ᵥ tensorVec (eta X) x = tensorVec x (eta X)
  etaRight : ∀ x, R *ᵥ tensorVec x (eta X) = tensorVec (eta X) x
  pointFlip : ∀ x, R *ᵥ tensorVec (Pi.single p 1) x = tensorVec x (Pi.single p 1)

end Lemma

omit [DecidableEq X] in
/-- The quadratic form of a Gram matrix is the squared norm of the image. -/
theorem dot_gram {B : Matrix X X ℂ} (x : X → ℂ) :
    star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

omit [Fintype X] [DecidableEq X] in
/-- For nonempty `X` the vector `eta X` is nonzero. -/
theorem eta_ne_zero [Nonempty X] : eta X ≠ 0 := by
  intro h
  have := congrFun h (Classical.arbitrary X)
  simp [eta] at this

/-- The passage applied to `omega` is the omega matrix tensored with the identity applied to
    `omega`. -/
theorem omegaMatrix_kronecker (R : Matrix (X × X) (X × X) ℂ) :
    R *ᵥ omega X = (omegaMatrix R ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ omega X := by
  funext ai
  rcases ai with ⟨a, i⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, omega_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero]
  simp [omegaMatrix, mulVec, dotProduct, omega_apply, Fintype.sum_prod_type]

/-- For a column-stochastic `C`, the left reading after `C ⊗ₖ 1` is the left reading. -/
theorem leftRead_kronecker (C : Matrix X X ℂ) (sums : ∀ i, ∑ a, C a i = 1) :
    leftRead X * (C ⊗ₖ (1 : Matrix X X ℂ)) = leftRead X := by
  funext j kl
  rcases kl with ⟨k, l⟩
  simp only [Matrix.mul_apply, leftRead, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  by_cases h : l = j
  · subst h; simp [sums k]
  · simp [h]

/-- The right reading after `C ⊗ₖ 1` is `C` after the right reading. -/
theorem rightRead_kronecker (C : Matrix X X ℂ) :
    rightRead X * (C ⊗ₖ (1 : Matrix X X ℂ)) = C * rightRead X := by
  funext j kl
  rcases kl with ⟨k, l⟩
  simp [Matrix.mul_apply, rightRead, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- The positive powers used by the diagonal lemma. -/
structure DiagonalFiniteType (R : Matrix (X × X) (X × X) ℂ) : Prop where
  gramC : FinitePowerRays ((omegaMatrix R)ᴴ * omegaMatrix R)
  pointC : FinitePowerRays ((((omegaMatrix R)ᴴ * omegaMatrix R) ⊗ₖ ((omegaMatrix R)ᴴ * omegaMatrix R)) *
    diagonalProjection X * (((omegaMatrix R)ᴴ * omegaMatrix R) ⊗ₖ ((omegaMatrix R)ᴴ * omegaMatrix R)))
  gramW : FinitePowerRays ((compressedPassage R)ᴴ * compressedPassage R)
  pointW : FinitePowerRays ((((compressedPassage R)ᴴ * compressedPassage R) ⊗ₖ
    ((compressedPassage R)ᴴ * compressedPassage R)) * diagonalProjection X *
      (((compressedPassage R)ᴴ * compressedPassage R) ⊗ₖ ((compressedPassage R)ᴴ * compressedPassage R)))

namespace DiagonalHypotheses

variable {R : Matrix (X × X) (X × X) ℂ} {p : X} (h : DiagonalHypotheses R p)
include h

/-- For a unitary `R`, `R v = w` implies `Rᴴ w = v`. -/
theorem adjoint_mulVec {v w : X × X → ℂ} (hv : R *ᵥ v = w) : Rᴴ *ᵥ w = v := by
  rw [← hv, mulVec_mulVec, h.unitaryLeft, one_mulVec]

/-- The left reading after the passage is the right reading. -/
theorem leftRead_mul : leftRead X * R = rightRead X := by
  have key : Rᴴ * (leftRead X)ᴴ = (rightRead X)ᴴ := by
    apply ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, leftRead_conjTranspose_mulVec_single, rightRead_conjTranspose_mulVec_single]
    exact h.adjoint_mulVec (h.etaRight _)
  have := congrArg conjTranspose key
  simpa [conjTranspose_mul] using this

/-- The right reading composed with the passage `R` is the left reading. -/
theorem rightRead_mul : rightRead X * R = leftRead X := by
  have key : Rᴴ * (rightRead X)ᴴ = (leftRead X)ᴴ := by
    apply ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, leftRead_conjTranspose_mulVec_single, rightRead_conjTranspose_mulVec_single]
    exact h.adjoint_mulVec (h.etaLeft _)
  have := congrArg conjTranspose key
  simpa [conjTranspose_mul] using this

/-- At the named point `p`, the passage entry `R (a, p) (k, l)` is `1` when `k = p` and `l = a`,
    and `0` otherwise. -/
theorem point_entry (a k l : X) : R (a, p) (k, l) = if k = p ∧ l = a then 1 else 0 := by
  have flip := h.adjoint_mulVec (h.pointFlip (Pi.single a 1))
  rw [tensorVec_single, tensorVec_single] at flip
  have entry := congrFun flip (k, l)
  simp only [mulVec, dotProduct, conjTranspose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Prod.mk.injEq] at entry
  have := congrArg star entry
  rw [star_star] at this
  rw [this]
  by_cases hk : k = p <;> by_cases hl : l = a <;> simp [hk, hl]

/-- The omega matrix fixes `eta`. -/
theorem C_eta : omegaMatrix R *ᵥ eta X = eta X := by
  have : omegaMatrix R *ᵥ eta X = rightRead X *ᵥ (R *ᵥ omega X) := by
    funext a
    simp [omegaMatrix, mulVec, dotProduct, rightRead, eta, Fintype.sum_prod_type]
    symm
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [this, mulVec_mulVec, h.rightRead_mul, leftRead_mulVec_omega]

/-- The columns of the omega matrix sum to `1`. -/
theorem C_sums (i : X) : ∑ a, omegaMatrix R a i = 1 := by
  have : (leftRead X *ᵥ (R *ᵥ omega X)) i = ∑ a, omegaMatrix R a i := by
    simp [omegaMatrix, mulVec, dotProduct, leftRead, Fintype.sum_prod_type]
  rw [← this, mulVec_mulVec, h.leftRead_mul, rightRead_mulVec_omega]
  rfl

/-- The adjoint omega matrix fixes `eta`. -/
theorem Cstar_eta : (omegaMatrix R)ᴴ *ᵥ eta X = eta X := by
  funext i
  have := congrArg star (h.C_sums i)
  rw [star_sum, star_one] at this
  simpa [mulVec, dotProduct, conjTranspose_apply, eta] using this

/-- The omega matrix fixes the basis vector of the named point. -/
theorem C_point : omegaMatrix R *ᵥ Pi.single p 1 = Pi.single p 1 := by
  funext a
  rw [mulVec_single_one]
  change omegaMatrix R a p = _
  simp only [omegaMatrix, mulVec, dotProduct, h.point_entry, omega_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul]
  by_cases ha : a = p
  · subst ha; simp [ite_and]
  · simp [ite_and, ha]
    intro e; exact ha e.symm

variable (ft : DiagonalFiniteType R)
include ft

/-- The omega matrix is an isometry. -/
theorem C_unitary : (omegaMatrix R)ᴴ * omegaMatrix R = 1 := by
  have : Nonempty X := ⟨p⟩
  have psd := posSemidef_conjTranspose_mul_self (omegaMatrix R)
  have fixEta : ((omegaMatrix R)ᴴ * omegaMatrix R) *ᵥ eta X = eta X := by
    rw [← mulVec_mulVec, h.C_eta, h.Cstar_eta]
  have proj := projection_of_fixed psd ft.gramC eta_ne_zero fixEta
  have fixP : ((omegaMatrix R)ᴴ * omegaMatrix R) *ᵥ Pi.single p 1 = Pi.single p 1 :=
    gram_fix_of_contraction proj.compl.posSemidef (by rw [dot_gram, h.C_point])
  exact point_lemma_core proj fixEta p fixP ft.pointC

/-- The omega matrix is a coisometry. -/
theorem C_unitary' : omegaMatrix R * (omegaMatrix R)ᴴ = 1 :=
  mul_eq_one_comm.mp (h.C_unitary ft)

/-- The adjoint omega matrix fixes the basis vector of the named point. -/
theorem Cstar_point : (omegaMatrix R)ᴴ *ᵥ Pi.single p 1 = Pi.single p 1 := by
  calc (omegaMatrix R)ᴴ *ᵥ Pi.single p 1 = (omegaMatrix R)ᴴ *ᵥ (omegaMatrix R *ᵥ Pi.single p 1) := by
        rw [h.C_point]
    _ = Pi.single p 1 := by rw [mulVec_mulVec, h.C_unitary ft, one_mulVec]

/-- The corrected passage fixes `omega`. -/
theorem U_omega : correctedPassage R *ᵥ omega X = omega X := by
  rw [correctedPassage, ← mulVec_mulVec, omegaMatrix_kronecker, mulVec_mulVec, ← mul_kronecker_mul,
    h.C_unitary ft, Matrix.one_mul, one_kronecker_one, one_mulVec]

/-- The corrected passage fixes the basis vector of every diagonal pair `(p, p)`. -/
theorem U_point : correctedPassage R *ᵥ Pi.single (p, p) 1 = Pi.single (p, p) 1 := by
  rw [← tensorVec_single, correctedPassage, ← mulVec_mulVec, h.pointFlip, kronecker_mulVec_tensorVec,
    one_mulVec, h.Cstar_point ft]

/-- `C ⊗ₖ 1` and `Cᴴ ⊗ₖ 1` are inverse. -/
theorem kron_inverse : (omegaMatrix R ⊗ₖ (1 : Matrix X X ℂ)) * ((omegaMatrix R)ᴴ ⊗ₖ (1 : Matrix X X ℂ)) = 1 := by
  rw [← mul_kronecker_mul, h.C_unitary' ft, Matrix.one_mul, one_kronecker_one]

/-- The corrected passage is unitary. -/
theorem U_unitary : (correctedPassage R)ᴴ * correctedPassage R = 1 := by
  have adj : (correctedPassage R)ᴴ = Rᴴ * (omegaMatrix R ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [correctedPassage, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
      conjTranspose_one]
  rw [adj, correctedPassage, Matrix.mul_assoc, ← Matrix.mul_assoc (omegaMatrix R ⊗ₖ _), h.kron_inverse ft,
    Matrix.one_mul, h.unitaryLeft]

/-- The compressed passage fixes `eta`. -/
theorem W_eta : compressedPassage R *ᵥ eta X = eta X := by
  rw [compressedPassage, ← mulVec_mulVec, ← mulVec_mulVec]
  change (copyMatrix X)ᴴ *ᵥ (correctedPassage R *ᵥ omega X) = eta X
  rw [h.U_omega ft, omega, mulVec_mulVec, copyMatrix_isometry, one_mulVec]

/-- The compressed passage fixes the basis vector of the named point. -/
theorem W_point : compressedPassage R *ᵥ Pi.single p 1 = Pi.single p 1 := by
  rw [compressedPassage, ← mulVec_mulVec, ← mulVec_mulVec, copyMatrix_mulVec_single, h.U_point ft,
    copyMatrix_conjTranspose_mulVec_single]

/-- The corrected passage after the copy is an isometry. -/
theorem Y_isometry : (correctedPassage R * copyMatrix X)ᴴ * (correctedPassage R * copyMatrix X) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (correctedPassage R)ᴴ, h.U_unitary ft,
    Matrix.one_mul, copyMatrix_isometry]

omit h ft in
/-- The Gram matrix of the compressed passage is the Gram matrix of the corrected passage after the
    copy, compressed by the diagonal projection. -/
theorem W_gram : (compressedPassage R)ᴴ * compressedPassage R =
    (correctedPassage R * copyMatrix X)ᴴ * diagonalProjection X * (correctedPassage R * copyMatrix X) := by
  simp only [compressedPassage, diagonalProjection, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- The Gram matrix of the off-diagonal defect of the corrected passage is `1 - (compressedPassage
    R)ᴴ * compressedPassage R`. -/
theorem defect_gram :
    ((1 - diagonalProjection X) * (correctedPassage R * copyMatrix X))ᴴ *
      ((1 - diagonalProjection X) * (correctedPassage R * copyMatrix X)) =
        1 - (compressedPassage R)ᴴ * compressedPassage R := by
  have hD := (diagonalProjection_isOrthProjection (X := X)).compl
  rw [conjTranspose_mul, hD.hermitian, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - diagonalProjection X),
    hD.idempotent, W_gram (R := R), Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, h.Y_isometry ft,
    Matrix.mul_assoc]

/-- The compressed passage is unitary. -/
theorem W_unitary : (compressedPassage R)ᴴ * compressedPassage R = 1 := by
  have : Nonempty X := ⟨p⟩
  have contraction : (1 - (compressedPassage R)ᴴ * compressedPassage R).PosSemidef := by
    rw [← h.defect_gram ft]
    exact posSemidef_conjTranspose_mul_self _
  have fixEta : ((compressedPassage R)ᴴ * compressedPassage R) *ᵥ eta X = eta X :=
    gram_fix_of_contraction contraction (by rw [dot_gram, h.W_eta ft])
  have fixP : ((compressedPassage R)ᴴ * compressedPassage R) *ᵥ Pi.single p 1 = Pi.single p 1 :=
    gram_fix_of_contraction contraction (by rw [dot_gram, h.W_point ft])
  have proj := projection_of_fixed (posSemidef_conjTranspose_mul_self _) ft.gramW eta_ne_zero fixEta
  exact point_lemma_core proj fixEta p fixP ft.pointW

/-- The copy matrix intertwines the compressed passage with the corrected passage. -/
theorem Y_eq : correctedPassage R * copyMatrix X = copyMatrix X * compressedPassage R := by
  have zero : (1 - diagonalProjection X) * (correctedPassage R * copyMatrix X) = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    rw [h.defect_gram ft, h.W_unitary ft, sub_self]
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at zero
  rw [zero, diagonalProjection, compressedPassage]
  simp only [Matrix.mul_assoc]

/-- The passage after the copy factors through the omega matrix and the compressed passage. -/
theorem R_copy : R * copyMatrix X =
    (omegaMatrix R ⊗ₖ (1 : Matrix X X ℂ)) * copyMatrix X * compressedPassage R := by
  have : R = (omegaMatrix R ⊗ₖ (1 : Matrix X X ℂ)) * correctedPassage R := by
    rw [correctedPassage, ← Matrix.mul_assoc, h.kron_inverse ft, Matrix.one_mul]
  conv_lhs => rw [this]
  rw [Matrix.mul_assoc, h.Y_eq ft, Matrix.mul_assoc]

/-- The diagonal lemma: the compressed passage is the identity. -/
theorem W_one : compressedPassage R = 1 := by
  have := congrArg (leftRead X * ·) (h.R_copy ft)
  rw [← Matrix.mul_assoc, h.leftRead_mul, rightRead_mul_copy, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    leftRead_kronecker _ h.C_sums, leftRead_mul_copy, Matrix.one_mul] at this
  exact this.symm

/-- The omega matrix is the identity. -/
theorem C_one : omegaMatrix R = 1 := by
  have := congrArg (rightRead X * ·) (h.R_copy ft)
  rw [← Matrix.mul_assoc, h.rightRead_mul, leftRead_mul_copy, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    rightRead_kronecker, Matrix.mul_assoc (omegaMatrix R), rightRead_mul_copy, Matrix.mul_one,
    h.W_one ft, Matrix.mul_one] at this
  exact this.symm

/-- **Diagonal lemma** (Lemma 13.15): `R Δ = Δ`. -/
theorem copy_invariant_core : R * copyMatrix X = copyMatrix X := by
  rw [h.R_copy ft, h.C_one ft, h.W_one ft, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

end DiagonalHypotheses

end SymPlGH.Evaluation.Frames
