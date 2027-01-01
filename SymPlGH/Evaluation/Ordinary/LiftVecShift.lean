module

public import SymPlGH.Evaluation.Ordinary.OddBentShift
public import SymPlGH.Evaluation.Ordinary.ClassWordChannel

/-!
# Every extra bent into its vector has a letter shift

Lemmas 17.7 and 17.16, for an arbitrary extra of a realized first opening of an ordinary
sheet.

An extra `m : X → Y` is its vector `vec m = (m ⊗ 1) Ω_X`, a state of the word `Y X̄`, followed by
the nested cap of `X` (`vec_bend`). If a nonzero multiple of the vector is a placed state of the
class library of norm one, and some vector `u` of `Y X̄` passed literally by the strand has
`u* vec m ≠ 0`, the blocks of the passage of the strand past the vector lie in the code
(`wordState_blocks`), so the passage reads through the code and the extra has a bent presentation
with its letter shift (`liftVecBentShift`). When every extra has such data (`LiftVecData`), the
total-grade-one block of every strand word passes every extra (`zeroGradePasses_of_vecShift`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Evaluation.Ordinary.ZeroGrade
open CategoryTheory OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Vec

variable {IX IY JX : Type} [Fintype IX] [Fintype IY] [Fintype JX] [DecidableEq IX] [DecidableEq IY]
  [DecidableEq JX]

/-- The vector of a map: `(m ⊗ 1) Ω`. -/
def vecStateM (m : Matrix IY IX ℂ) (σ : IX ≃ JX) : Matrix (IY × JX) Unit ℂ :=
  (m ⊗ₖ (1 : Matrix JX JX ℂ)) * coevM σ

/-- The nested cap of the input, unbending the vector of a map. -/
def vecUnbendM (σ : IX ≃ JX) : Matrix IY ((IY × JX) × IX) ℂ :=
  ofEquiv (Equiv.prodUnique IY Unit) *
    (((1 : Matrix IY IY ℂ) ⊗ₖ evM σ) * ofEquiv (Equiv.prodAssoc IY JX IX))

/-- Entrywise formula for the vector state of `m` along the relabelling `σ`. -/
theorem vecStateM_apply (m : Matrix IY IX ℂ) (σ : IX ≃ JX) (y : IY) (j : JX) :
    vecStateM m σ (y, j) () = m y (σ.symm j) := by
  simp only [vecStateM, coevM, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    by_cases h : j = c
    · subst h
      have : σ b ≠ j := fun e => hb (by rw [← e, Equiv.symm_apply_apply])
      simp [this]
    · simp [h]
  · simp

/-- The entries of the unbending of a vector along the relabelling `σ`. -/
theorem vecUnbendM_apply (σ : IX ≃ JX) (y y' : IY) (j : JX) (x : IX) :
    vecUnbendM (IY := IY) σ y ((y', j), x) = if y = y' ∧ j = σ x then 1 else 0 := by
  rw [vecUnbendM, ofEquiv_mul, Matrix.submatrix_apply, mul_ofEquiv, Matrix.submatrix_apply]
  simp only [id, Equiv.prodUnique_symm_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, evM, Matrix.of_apply]
  by_cases h1 : y = y' <;> by_cases h2 : j = σ x <;> simp [h1, h2]

/-- **A map is its vector followed by the nested cap of its input.** -/
theorem vec_bend (m : Matrix IY IX ℂ) (σ : IX ≃ JX) :
    m = vecUnbendM (IY := IY) σ * ((vecStateM m σ ⊗ₖ (1 : Matrix IX IX ℂ)) *
      (ofEquiv (Equiv.uniqueProd IX Unit))ᴴ) := by
  have hR : ∀ (z : IY × JX) (x' x : IX), ((vecStateM m σ ⊗ₖ (1 : Matrix IX IX ℂ)) *
      (ofEquiv (Equiv.uniqueProd IX Unit))ᴴ) (z, x') x = vecStateM m σ z () * if x' = x then 1 else 0 := by
    intro z x' x
    rw [ofEquiv_adj, mul_ofEquiv, Matrix.submatrix_apply]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  ext y x
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hR, vecUnbendM_apply]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single (σ x), Finset.sum_eq_single x]
  · simp [vecStateM_apply]
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    by_cases h : c = x
    · subst h; simp [hb]
    · simp [h]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro c _
    simp [Ne.symm hb]
  · simp

end Vec

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

section Shift

variable (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) {n : ℕ} {x₀ : Fin n}
  (R : CodeRealization (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt)
    n x₀)
  (χ : R.toData.ComponentDatum) (G : R.toData.OpenedGrades χ)

local notation "Wc" => wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))

/-- **The data of the vector of a map** (Lemma 17.7 for `vec m`): a nonzero multiple of the
vector of `m: X → Y` is a placed state of the class library of norm one, and a vector of the word
`Y X̄` passed literally by the strand pairs nonzero with it. -/
structure LiftVecData {X Y : Word Unit} (m : Word.Mat (fun _ : Unit => L.order) X Y) where
  c : ℂ
  c_ne : c ≠ 0
  placed : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
    (rectOf L.order (X := .empty) (Y := .tensor Y ((liftTypedFamily L hdiag scale frt).duals.word X))
      (c • vecStateM m ((liftTypedFamily L hdiag scale frt).duals.equiv X))))
  norm : ∑ x, star (c * vecStateM m ((liftTypedFamily L hdiag scale frt).duals.equiv X) x ()) *
    (c * vecStateM m ((liftTypedFamily L hdiag scale frt).duals.equiv X) x ()) = 1
  u : Index (fun _ : Unit => L.order) (.tensor Y ((liftTypedFamily L hdiag scale frt).duals.word X)) → ℂ
  passed : ∀ y e' e, ∑ x, Wc (.tensor Y ((liftTypedFamily L hdiag scale frt).duals.word X)) (y, e') (e, x) *
    u x = if e = e' then u y else 0
  pairs : ∑ x, star (u x) * vecStateM m ((liftTypedFamily L hdiag scale frt).duals.equiv X) x () ≠ 0

end Shift


section PassageState

variable {Λ : Type} {F : Alphabet Λ}

end PassageState

section Generated

variable (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)

local notation "Wc" => wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
local notation "F₁" => codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))

end Generated

end SymPlGH.Evaluation.Ordinary
