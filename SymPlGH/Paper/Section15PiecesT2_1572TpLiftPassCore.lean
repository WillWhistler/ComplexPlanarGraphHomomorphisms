module

public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftCore

/-!
# Operators passed by a lift: the matrix identities

For a passage `c_Z : 𝒩 ⊗ Z → Z ⊗ 𝒩` and passages `ρ_A`, `ρ_B` of the strand `Z` through strings `A`, `B`, an operator
`Y` from `𝒩 ⊗ B` to `𝒩 ⊗ A` is **passed by the lift `Z^♮`** when `R_{Z,A} (1_Z ⊗_𝒩 Y) = (Y ⊗ 1_Z) R_{Z,B}`
(`LiftPasses`, the form of (15.arcpass)).

* `LiftPasses.mul`, `LiftPasses.adjoint`: composites and adjoints;
* `LiftPasses.head`, `LiftPasses.cons`: an operator placed in front of a string, or carried past one more wire;
* `LiftPasses.oneKron`: an operator of the strands alone, `1_𝒩 ⊗ f`, passed by the strand;
* `LiftPasses.reindex`: relabelling the strings.

Paper: Lemma 15.76, (15.arcpass); Lemma 15.75, the proof, *the transport through one piece*.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Passes

variable {k : ℕ} {Zl T T' T'' : Type} [Fintype Zl] [DecidableEq Zl] [Fintype T] [DecidableEq T] [Fintype T']
  [DecidableEq T'] [Fintype T''] [DecidableEq T'']

/-- **An operator passed by a lift**: `R_{Z,A} (1_Z ⊗_𝒩 Y) = (Y ⊗ 1_Z) R_{Z,B}`, for the passage `c_Z` of `𝒩` through
the strand `Z` and the passages `ρ_A`, `ρ_B` of the strand through the strings. -/
def LiftPasses (cZ : Matrix (Zl × Fin k) (Fin k × Zl) ℂ) (ρA : Matrix (T' × Zl) (Zl × T') ℂ)
    (ρB : Matrix (T × Zl) (Zl × T) ℂ) (Y : Matrix (Fin k × T') (Fin k × T) ℂ) : Prop :=
  liftStrandPass (k := k) ρA * passOver cZ Y = (Y ⊗ₖ (1 : Matrix Zl Zl ℂ)) * liftStrandPass (k := k) ρB

variable {cZ : Matrix (Zl × Fin k) (Fin k × Zl) ℂ}

theorem LiftPasses.mul (hc : cZ * cZᴴ = 1) {ρA : Matrix (T'' × Zl) (Zl × T'') ℂ} {ρB : Matrix (T' × Zl) (Zl × T') ℂ}
    {ρC : Matrix (T × Zl) (Zl × T) ℂ} {f : Matrix (Fin k × T'') (Fin k × T') ℂ} {g : Matrix (Fin k × T') (Fin k × T) ℂ}
    (hf : LiftPasses cZ ρA ρB f) (hg : LiftPasses cZ ρB ρC g) : LiftPasses cZ ρA ρC (f * g) := by
  unfold LiftPasses at *
  rw [← passOver_mul hc, ← Matrix.mul_assoc, hf, Matrix.mul_assoc, hg, ← Matrix.mul_assoc, kron_one_mul']

theorem LiftPasses.adjoint {ρA : Matrix (T' × Zl) (Zl × T') ℂ} {ρB : Matrix (T × Zl) (Zl × T) ℂ}
    (hA : ρAᴴ * ρA = 1 ∧ ρA * ρAᴴ = 1) (hB : ρBᴴ * ρB = 1 ∧ ρB * ρBᴴ = 1) {Y : Matrix (Fin k × T') (Fin k × T) ℂ}
    (h : LiftPasses cZ ρA ρB Y) : LiftPasses cZ ρB ρA Yᴴ := by
  unfold LiftPasses at *
  have uA := liftStrandPass_unitary (k := k) ρA hA.1 hA.2
  have uB := liftStrandPass_unitary (k := k) ρB hB.1 hB.2
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, passOver_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one] at h'
  calc liftStrandPass (k := k) ρB * passOver cZ Yᴴ
      = liftStrandPass (k := k) ρB * (passOver cZ Yᴴ * (liftStrandPass (k := k) ρA)ᴴ) * liftStrandPass (k := k) ρA := by
        rw [Matrix.mul_assoc (liftStrandPass (k := k) ρB), Matrix.mul_assoc (passOver cZ Yᴴ), uA.1, Matrix.mul_one]
    _ = (Yᴴ ⊗ₖ (1 : Matrix Zl Zl ℂ)) * liftStrandPass (k := k) ρA := by
        rw [h', ← Matrix.mul_assoc (liftStrandPass (k := k) ρB), uB.2, Matrix.one_mul]

theorem LiftPasses.head {TR : Type} [Fintype TR] [DecidableEq TR] {ρA : Matrix (T' × Zl) (Zl × T') ℂ}
    {ρB : Matrix (T × Zl) (Zl × T) ℂ} (ρR : Matrix (TR × Zl) (Zl × TR) ℂ) {f : Matrix (Fin k × T') (Fin k × T) ℂ}
    (h : LiftPasses cZ ρA ρB f) :
    LiftPasses cZ (successiveCarrierPassage ρA ρR) (successiveCarrierPassage ρB ρR)
      ((f ⊗ₖ (1 : Matrix TR TR ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) :=
  lift_head_step h

theorem LiftPasses.cons {D : Type} [Fintype D] [DecidableEq D] {c : Matrix (D × Fin k) (Fin k × D) ℂ}
    (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) (hZ : cZᴴ * cZ = 1 ∧ cZ * cZᴴ = 1) {ρD : Matrix (D × Zl) (Zl × D) ℂ}
    (hHom : passComp c cZ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρD) = (ρD ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
      passComp cZ c)
    {ρA : Matrix (T' × Zl) (Zl × T') ℂ} {ρB : Matrix (T × Zl) (Zl × T) ℂ} {Y : Matrix (Fin k × T') (Fin k × T) ℂ}
    (h : LiftPasses cZ ρA ρB Y) :
    LiftPasses cZ (successiveCarrierPassage ρD ρA) (successiveCarrierPassage ρD ρB)
      ((passOver c Y).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) :=
  lift_cons_step hc hZ hHom h

/-- **An operator of the strands alone is passed by the lift when it is passed by the strand.** -/
theorem LiftPasses.oneKron (hc : cZᴴ * cZ = 1) {ρA : Matrix (T' × Zl) (Zl × T') ℂ}
    {ρB : Matrix (T × Zl) (Zl × T) ℂ} {f : Matrix T' T ℂ}
    (hf : ρA * ((1 : Matrix Zl Zl ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Zl Zl ℂ)) * ρB) :
    LiftPasses cZ ρA ρB ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) := by
  unfold LiftPasses
  rw [passOver_one_kron hc]
  ext ⟨⟨i, a⟩, z⟩ ⟨⟨i', z'⟩, b⟩
  have e := congrFun (congrFun hf (a, z)) (z', b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] at e
  simp only [liftStrandPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e ⊢
  by_cases hi : i = i' <;> simp [hi, e, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem LiftPasses.reindex {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
    {ρA : Matrix (T' × Zl) (Zl × T') ℂ} {ρB : Matrix (T × Zl) (Zl × T) ℂ} {Y : Matrix (Fin k × T') (Fin k × T) ℂ}
    (h : LiftPasses cZ ρA ρB Y) (e' : U' ≃ T') (e : U ≃ T) :
    LiftPasses cZ (ρA.submatrix (Prod.map e' id) (Prod.map id e')) (ρB.submatrix (Prod.map e id) (Prod.map id e))
      (Y.submatrix (Prod.map id e') (Prod.map id e)) := by
  unfold LiftPasses at *
  rw [liftStrandPass_submatrix, liftStrandPass_submatrix, passOver_submatrix]
  have hk : (Y.submatrix (Prod.map id e') (Prod.map id e)) ⊗ₖ (1 : Matrix Zl Zl ℂ) =
      (Y ⊗ₖ (1 : Matrix Zl Zl ℂ)).submatrix (Prod.map (Prod.map id e') id) (Prod.map (Prod.map id e) id) := by
    ext ⟨⟨i, y⟩, u⟩ ⟨⟨i', y'⟩, u'⟩
    rfl
  rw [hk]
  refine (Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.refl (Fin k × Zl)) e') _).trans ?_
  rw [h]
  exact (Matrix.submatrix_mul_equiv _ _ _
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (Fin k)) e) (Equiv.refl Zl)) _).symm

end Passes

end SymPlGH.Paper.Section15Steps
