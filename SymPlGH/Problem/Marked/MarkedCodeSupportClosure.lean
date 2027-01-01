module

public import SymPlGH.Problem.Marked.MarkedUniformOperators
public import SymPlGH.Problem.Marked.MarkedRectangularConjugation
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic

/-!
# Placement under supported code composition

A supported read carries its actual marked operator and a nonzero
scale. Serial and parallel placement give the same supported
matrix operations at the original cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

local notation "Colour" => Fin l ⊕ Fin r
local notation "Assign" => fun k : ℕ => Fin k → Colour

/-- The matrix is placed between the indicated physical inclusion
on the output and the adjoint inclusion on the input. -/
structure SupportedNeutralOperator (embed : P.field.K →+* ℂ)
    {A B : Type} [Fintype A] [Fintype B]
    (J : Matrix (Assign a) A ℂ) (K : Matrix (Assign b) B ℂ) (T : Matrix B A ℂ) where
  placed : UniformNeutralMarkedOperator R side a b
  scale : ℂ
  nonzero : scale ≠ 0
  read : placed.table.map embed = scale • (K * T * Jᴴ)

namespace SupportedNeutralOperator

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {embed : P.field.K →+* ℂ}

/-- Serial placement cancels the common isometric inclusion. -/
def series [DecidableEq B] {J : Matrix (Assign a) A ℂ} {K : Matrix (Assign b) B ℂ}
    {L : Matrix (Assign c) C ℂ}
    {T : Matrix B A ℂ} {U : Matrix C B ℂ}
    (G : SupportedNeutralOperator (R := R) (side := side) embed J K T)
    (H : SupportedNeutralOperator (R := R) (side := side) embed K L U)
    (isometric : Kᴴ * K = 1) : SupportedNeutralOperator (R := R) (side := side) embed J L (U * T) where
  placed := G.placed.series H.placed
  scale := H.scale * G.scale
  nonzero := mul_ne_zero H.nonzero G.nonzero
  read := by
    rw [MarkedRectangularOperator.table_series, Matrix.map_mul, G.read, H.read,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc
      _ = L * U * (Kᴴ * K) * T * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = L * (U * T) * Jᴴ := by rw [isometric, Matrix.mul_one, Matrix.mul_assoc L]

/-- The two inclusions retain their ordered addresses in a parallel cut. -/
def appendInclusion (J : Matrix (Assign a) A ℂ) (K : Matrix (Assign b) B ℂ) :
    Matrix (Assign (a + b)) (A × B) ℂ :=
  (J ⊗ₖ K).submatrix (Fin.appendEquiv a b).symm (Equiv.refl _)

theorem mapped_parallel_table
    (G : UniformNeutralMarkedOperator R side a b) (H : UniformNeutralMarkedOperator R side c d)
    (embed : P.field.K →+* ℂ) :
    (G.parallel H).table.map embed =
      (G.table.map embed ⊗ₖ H.table.map embed).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm := by
  ext y x
  obtain ⟨⟨y₁,y₂⟩, rfl⟩ := (Fin.appendEquiv b d).surjective y
  obtain ⟨⟨x₁,x₂⟩, rfl⟩ := (Fin.appendEquiv a c).surjective x
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change embed ((G.parallel H).table (Fin.append y₁ y₂) (Fin.append x₁ x₂)) = _
  rw [UniformNeutralMarkedOperator.table_parallel, map_mul]
  rfl

/-- The parallel source support is the tensor product of its two
original supported cuts, in their concatenated order. -/
def parallel {J : Matrix (Assign a) A ℂ} {K : Matrix (Assign b) B ℂ}
    {L : Matrix (Assign c) C ℂ} {M : Matrix (Assign d) D ℂ}
    {T : Matrix B A ℂ} {U : Matrix D C ℂ}
    (G : SupportedNeutralOperator (R := R) (side := side) embed J K T)
    (H : SupportedNeutralOperator (R := R) (side := side) embed L M U) :
    SupportedNeutralOperator (R := R) (side := side) embed (appendInclusion J L) (appendInclusion K M) (T ⊗ₖ U) where
  placed := G.placed.parallel H.placed
  scale := G.scale * H.scale
  nonzero := mul_ne_zero G.nonzero H.nonzero
  read := by
    rw [mapped_parallel_table, G.read, H.read, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Matrix.submatrix_smul]
    let row := (Fin.appendEquiv (α := Colour) b d).symm
    let col := (Fin.appendEquiv (α := Colour) a c).symm
    apply congrArg (fun N : Matrix (Assign (b + d)) (Assign (a + c)) ℂ => (G.scale * H.scale) • N)
    change (((K * T * Jᴴ) ⊗ₖ (M * U * Lᴴ))).submatrix row col =
      (K ⊗ₖ M).submatrix row (Equiv.refl (B × D)) *
        (T ⊗ₖ U).submatrix (Equiv.refl (B × D)) (Equiv.refl (A × C)) *
        ((J ⊗ₖ L).submatrix col (Equiv.refl (A × C)))ᴴ
    simp only [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
      Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

/-- Reindex the logical source and target bases of the same
physical operator. -/
def reindex {J : Matrix (Assign a) A ℂ} {K : Matrix (Assign b) B ℂ}
    {T : Matrix B A ℂ} (G : SupportedNeutralOperator (R := R) (side := side) embed J K T)
    (input : C ≃ A) (output : D ≃ B) :
    SupportedNeutralOperator (R := R) (side := side) embed
      (J.submatrix (Equiv.refl _) input) (K.submatrix (Equiv.refl _) output)
      (T.submatrix output input) where
  placed := G.placed
  scale := G.scale
  nonzero := G.nonzero
  read := by
    rw [G.read]
    simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rfl

/-- Transport a supported code along an equality of arities. -/
def castArity {J : Matrix (Assign a) A ℂ} {K : Matrix (Assign b) B ℂ} {T : Matrix B A ℂ}
    (G : SupportedNeutralOperator (R := R) (side := side) embed J K T) (ha : c = a) (hb : d = b) :
    SupportedNeutralOperator (R := R) (side := side) embed
      (J.submatrix (fun x => x ∘ Fin.cast ha.symm) id) (K.submatrix (fun y => y ∘ Fin.cast hb.symm) id) T := by
  subst c d
  exact G

/-- Reflection and field conjugation of the actual diagram give
the adjoint supported matrix when the mirror reads conjugation. -/
def adjoint {J : Matrix (Assign a) A ℂ} {K : Matrix (Assign b) B ℂ}
    {T : Matrix B A ℂ} (G : SupportedNeutralOperator (R := R) (side := side) embed J K T)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (edge : ∀ x y, P.block x y ^ (M.period - 1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (complexConj : ∀ x, embed (conj x) = star (embed x)) :
    SupportedNeutralOperator (R := R) (side := side) embed K J Tᴴ where
  placed := G.placed.adjoint M
  scale := star G.scale
  nonzero := star_ne_zero.mpr G.nonzero
  read := by
    rw [MarkedRectangularOperator.table_adjoint _ M conj edge left right]
    have compare : ((G.placed.table.map conj)ᵀ).map embed = (G.placed.table.map embed)ᴴ := by
      ext y x
      exact complexConj (G.placed.table x y)
    rw [compare, G.read, Matrix.conjTranspose_smul]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end SupportedNeutralOperator

end SymPlGH.TwoSorted
