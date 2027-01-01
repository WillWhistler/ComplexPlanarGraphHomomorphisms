module

public import SymPlGH.Evaluation.Ordinary.ClassCodePasses
public import SymPlGH.Evaluation.Ordinary.WordCrossing

/-!
# The adjoint of a map the code passes

The restricted passage `c : K ⊗ V → V ⊗ K` is an actual
unitary, and the palette is closed under adjoints (Lemma 17.6). The crossing of the pair over a word is
unitary and natural for the code projection, so the adjoint of a map the code passes is passed by
the code (`CodePasses.adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- Naturality of the crossing for `P_K` in matrix form. -/
theorem cpairM_naturalLeft {W : Word Unit}
    (nat : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) PK W) :
    cpairM D PK W * (PK ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ)) =
      ((1 : Matrix (cI D PK W) (cI D PK W) ℂ) ⊗ₖ PK) * cpairM D PK W := by
  ext ⟨z, x'⟩ ⟨x₀, z₀⟩
  calc (cpairM D PK W * (PK ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ))) (z, x') (x₀, z₀)
      = ∑ k : Fin n × Fin n, cpair D PK W (z, x') (k, z₀) * PK k x₀ := by
        conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single z₀]
        · simp [cpairM, Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, hb]
        · simp
    _ = ∑ k : Fin n × Fin n, PK x' k * cpair D PK W (z, k) (x₀, z₀) := nat z x' x₀ z₀
    _ = _ := by
        symm
        conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single z]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp [cpairM, Matrix.kroneckerMap_apply]
        · intro b _ hb
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Matrix.kroneckerMap_apply, Ne.symm hb]
        · simp

/-- **The adjoint of a map the code passes is passed by the code.** -/
theorem CodePasses.adjoint {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (unitary : ∀ ℓ ℓ' : Unit, (codeCross D PK ℓ ℓ')ᴴ * codeCross D PK ℓ ℓ' = 1)
    (herm : PKᴴ = PK)
    (natX : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) PK X)
    (natY : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) PK Y)
    (hg : CodePasses D PK g) : CodePasses D PK gᴴ := by
  rw [codePasses_iff] at hg ⊢
  have isoY : (cpairM D PK Y)ᴴ * cpairM D PK Y = 1 :=
    crossing_isometry (codeAlphabet D PK) (codeCross D PK) unitary pair Y
  have coX : cpairM D PK X * (cpairM D PK X)ᴴ = 1 :=
    crossing_coisometry (codeAlphabet D PK) (codeCross D PK) unitary pair X
  have nX := cpairM_naturalLeft natX
  have nY := cpairM_naturalLeft natY
  have hadj := congrArg Matrix.conjTranspose hg
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    herm, Matrix.mul_assoc] at hadj
  have c1 : (PK ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ)) *
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ gᴴ) =
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ gᴴ) *
        (PK ⊗ₖ (1 : Matrix (cI D PK Y) (cI D PK Y) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have c2 : ((1 : Matrix (cI D PK X) (cI D PK X) ℂ) ⊗ₖ PK) *
      (gᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) =
      (gᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        ((1 : Matrix (cI D PK Y) (cI D PK Y) ℂ) ⊗ₖ PK) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  calc cpairM D PK X * ((PK ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ)) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ gᴴ))
      = cpairM D PK X * (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ gᴴ) *
          ((PK ⊗ₖ (1 : Matrix (cI D PK Y) (cI D PK Y) ℂ)) * (cpairM D PK Y)ᴴ) * cpairM D PK Y) := by
        rw [c1, Matrix.mul_assoc _ _ (cpairM D PK Y), Matrix.mul_assoc _ (cpairM D PK Y)ᴴ, isoY,
          Matrix.mul_one]
    _ = cpairM D PK X * ((PK ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ)) *
          ((cpairM D PK X)ᴴ * (gᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) * cpairM D PK Y) := by
        rw [hadj]
    _ = ((1 : Matrix (cI D PK X) (cI D PK X) ℂ) ⊗ₖ PK) * ((cpairM D PK X * (cpairM D PK X)ᴴ) *
          ((gᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * cpairM D PK Y)) := by
        rw [← Matrix.mul_assoc (cpairM D PK X), ← Matrix.mul_assoc (cpairM D PK X), nX]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [coX, Matrix.one_mul, ← Matrix.mul_assoc, c2, Matrix.mul_assoc, ← nY]
