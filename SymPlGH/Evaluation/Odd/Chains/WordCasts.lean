module

public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Evaluation.Odd.Chains.ReadWords

/-!
# Equal words and their readings

Words that are equal but not equal by definition (two words built by recursion on the same list, letter by letter equal
by definition) are compared through `eqToHom`:

* `BimCat.mat_eqToHom_symm`, `BimCat.mat_eqToHom_adj_mul`, `BimCat.eqToHom_tensor`: the matrix of the comparison of
  equal bimodules is unitary, and the comparison of balanced products is the product of the comparisons;
* `ReadWords.eqToHom_hom`, `ReadWords.eqToHom_mem`: the comparison of equal words is the comparison of their
  readings, and it is actual for every actual class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure

universe u v

section Bim

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The matrix of the transport along the reversed equality is the conjugate transpose. -/
theorem BimCat.mat_eqToHom_symm {X X' : BimCat F} (h : X = X') :
    BimCat.mat (eqToHom h.symm) = (BimCat.mat (eqToHom h))ᴴ := by
  subst h
  simp

/-- The matrix of a transport along an equality of bimodules is a coisometry. -/
theorem BimCat.mat_eqToHom_mul_adj {X X' : BimCat F} (h : X = X') :
    BimCat.mat (eqToHom h) * (BimCat.mat (eqToHom h))ᴴ = 1 := by
  subst h
  simp

/-- **The comparison of balanced products of equal bimodules is the product of the comparisons.** -/
theorem BimCat.eqToHom_tensor {X X' Y Y' : BimCat F} (h₁ : X = X') (h₂ : Y = Y') :
    eqToHom (congrArg₂ (fun A B : BimCat F => A ⊗ B) h₁ h₂) = eqToHom h₁ ⊗ₘ eqToHom h₂ := by
  subst h₁
  subst h₂
  simp

/-- The balanced product of identities is the identity, on the matrices. -/
theorem BimCat.mat_tensorHom_id (X Y : BimCat F) :
    BimCat.mat (BimCat.tensorHom (𝟙 X) (𝟙 Y)) = BimCat.mat (𝟙 (X ⊗ Y)) :=
  congrArg BimCat.mat (MonoidalCategory.id_tensorHom_id X Y)

end Bim

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L : Type} {B : L → C}

/-- **The comparison of equal words is the comparison of their readings.** -/
theorem ReadWords.eqToHom_hom {u w : ReadWords.Words B} (h : u = w) :
    (eqToHom h).hom = eqToHom (congrArg (SymPlGH.Decision.Spaces.Words.real B) h) := by
  subst h
  rfl

/-- **The comparison of equal words is actual.** -/
theorem ReadWords.eqToHom_mem (act : ActualClass (ReadWords.dagger B d)) {u w : ReadWords.Words B} (h : u = w) :
    eqToHom h ∈ act.actual := by
  subst h
  exact act.id_mem u

end Words

end SymPlGH.Evaluation.Odd.Chains
