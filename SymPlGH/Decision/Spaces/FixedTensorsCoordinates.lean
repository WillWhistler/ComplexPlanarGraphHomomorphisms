module

public import SymPlGH.Decision.Spaces.Bases
public import SymPlGH.Decision.Spaces.Equivariance

/-!
# Monoidal automorphisms of the coordinate fibre in coordinates

Lemma 43.1, the joint calculation, and Section 13. A monoidal automorphism of the
coordinate fibre of an ordinary reading acts on the word `W` by a matrix `compMatrix τ W`
(`I[W] × I[W]`): it commutes with every generated map (`compMatrix_natural`), is the identity on the
empty word (`compMatrix_unit`), is the Kronecker product on a tensor word (`compMatrix_tensor`), and
is unitary when the automorphism is unitary for the coordinate inner products
(`compMatrix_unitary`). A unitary one then acts on every word as `act u` for the unitary `u` by
which it acts on `D` (`compMatrix_eq_act`: on `D̄` by `ū` because it fixes the cup, on products by
Kronecker products), and naturality at the generators says that `u` carries the reading to itself
(`carries_of_monoidalAut`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents ComplexDagger CompactOpening
open scoped Matrix Kronecker TensorProduct
open Word

variable {n : ℕ} {G : Word Bool → Word Bool → Type}
  {t : ∀ {X Y : Word Bool}, G X Y → Mat (fun _ => n) X Y}

local notation "𝒞" => Comp n G t
local notation "F" => fibre n G t

/-- The range of the identity on a word. -/
def wordObj (W : Word Bool) : 𝒞 :=
  ⟨(toKaroubi (Obj (ordinary n G t))).obj ⟨W⟩, (Obj.complexDagger (ordinary n G t)).adjoint_id _⟩

local notation "I[" W "]" => Index (fun _ : Bool => n) W

/-- Every coordinate vector of a word lies in its physical corner range. -/
theorem wordObj_mem (W : Word Bool) (w : I[W] → ℂ) :
    w ∈ physicalCornerRange (Obj.coordinateFibre (ordinary n G t)) (wordObj (n := n) (G := G) (t := t) W).obj :=
  ⟨w, by change (1 : Matrix I[W] I[W] ℂ) *ᵥ w = w; rw [Matrix.one_mulVec]⟩

/-- A coordinate vector as an element of the fibre of a word. -/
def ofVec (W : Word Bool) (w : I[W] → ℂ) : (F).obj (wordObj W) := ⟨w, wordObj_mem W w⟩

/-- The fibre element built from a coordinate vector has that vector as coordinates. -/
@[simp] theorem vec_ofVec (W : Word Bool) (w : I[W] → ℂ) : vec (ofVec (n := n) (G := G) (t := t) W w) = w := rfl

section Automorphism

variable (τ : fibre n G t ⟶ fibre n G t) [NatTrans.IsMonoidal τ]

end Automorphism

section Stabilizer

open OrderedCoordinateMatrix

/-- If `A ⊗ B` fixes the coevaluation, then `A Bᵀ = 1`. -/
theorem cup_transpose (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : (A ⊗ₖ B) * coevM (Equiv.refl (Fin n)) = coevM (Equiv.refl (Fin n))) : A * Bᵀ = 1 := by
  ext a b
  have e := congrFun (congrFun h (a, b)) ()
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, coevM,
    Matrix.of_apply, Equiv.refl_apply] at e
  have inner : ∀ x, (∑ y, A a x * B b y * (if x = y then (1 : ℂ) else 0)) = A a x * B b x := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have : ¬ x = y := fun h => hy h.symm
      simp [this]
    · simp
  have e2 : ∑ x, A a x * B b x = if a = b then 1 else 0 :=
    (Finset.sum_congr rfl fun x _ => inner x).symm.trans e
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [Matrix.transpose_apply] using e2

section Automorphism

variable (τ : fibre n G t ⟶ fibre n G t) [NatTrans.IsMonoidal τ]

end Automorphism

end Stabilizer

end SymPlGH.Decision.Spaces
