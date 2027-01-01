module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePlainZero

/-!
# CellUnitFirstForward

From the column of the second position map to the passed action (Lemma 15.17): with a coisometric
marginal v and f the scaled adjoint of the normalized marginal, the column identity and the naturality square of
f give Σ_k S_Z(k, z) ⊗ (κ L_k) = Σ_j f(j, z) Σ_y (Σ_w (E v)(w, y) P w)(S_J(y, j) ⊗ 1) (`unitFirst_forward`); on
the second shore a unitary conjugation moves a source sum past U (`unitFirst_source`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record
open Matrix SymPlGH.CopyPartition
open ComplexRecordData (codeBlock)
open scoped Kronecker

/-- The forward form of the reading with the unit in the first factor. -/
theorem unitFirst_forward {W H Z J A B : Type} [Fintype W] [Fintype H] [DecidableEq H]
    [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (E : Matrix W H ℂ) (v : Matrix H J ℂ) (F : Matrix H Z ℂ)
    (P : W → Matrix (A × B) (A × B) ℂ) (L : Z → Matrix B B ℂ)
    (SZ : Matrix (A × Z) (Z × A) ℂ) (SJ : Matrix (A × J) (J × A) ℂ)
    (f : Matrix J Z ℂ) (lam a κ : ℂ)
    (hv : v * vᴴ = 1) (hf : ∀ j z, f j z = lam * star ((vᴴ * F)ᴴ z j))
    (hκ : κ = lam * a)
    (hcol : ∀ k, ∑ y, F y k • ∑ w, E w y • P w = (1 : Matrix A A ℂ) ⊗ₖ (a • L k))
    (hnat : MatrixPassNatural SZ SJ f) (z : Z) :
    ∑ k, codeBlock SZ k z ⊗ₖ (κ • L k) = ∑ j, f j z •
      ∑ y, (∑ w, (E * v) w y • P w) * (codeBlock SJ y j ⊗ₖ (1 : Matrix B B ℂ)) := by
  have hvF : v * (vᴴ * F) = F := by rw [← Matrix.mul_assoc, hv, Matrix.one_mul]
  have hmid (k : Z) : (1 : Matrix A A ℂ) ⊗ₖ (κ • L k) =
      ∑ j, f j k • ∑ w, (E * v) w j • P w := by
    simp only [hf]
    rw [mid_of_push E v F P lam hvF k, hcol, hκ, Matrix.kronecker_smul, Matrix.kronecker_smul, smul_smul]
  exact plain_of_factor SZ SJ (fun l => ∑ k, codeBlock SZ k l ⊗ₖ (κ • L k))
    (fun k => (1 : Matrix A A ℂ) ⊗ₖ (κ • L k))
    (fun y => ∑ w, (E * v) w y • P w) f
    (fun l => by simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]) hmid
    (fun h l => ((matrixPassNatural_iff_block _ _ _).1 hnat h l).symm) z

end SymPlGH.Evaluation.Odd.Record
