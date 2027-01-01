module

public import SymPlGH.Literature.CompactOpeningStructuralPointed

/-!
# Invertible labels of one grade differ at most by the neutral fermion

See Lemmas 17.16 and 17.27. When the neutral invertible labels are the unit alone or the unit and one
fermion (`NeutralKernel`), two invertible labels of the same grade agree or differ by a given neutral fermion `f`
(`labelGrade_eq_fermion`): their quotient is neutral, and a neutral label other than the unit is the fermion of the
kernel, which is `f`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [BraidedCategory C]
  {Γ : Type w} [Group Γ]

namespace StructuralGrading

variable (G : StructuralGrading C Γ)

/-- **Two invertible labels of the same grade agree or differ by the neutral fermion** (Lemma 17.16). -/
theorem labelGrade_eq_fermion {T : G.Balanced} {unit : ScalarSimple (𝟙_ C)} (hK : G.NeutralKernel T unit)
    {f : InvertibleLabel C} (hf : G.NeutralFermion T unit f) {a b : InvertibleLabel C}
    (h : G.labelGrade unit a = G.labelGrade unit b) : a = b ∨ a = f * b := by
  have h1 : G.labelGrade unit (a * b⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases hK with triv | ⟨f', -, hker⟩
  · exact Or.inl (mul_inv_eq_one.mp (triv _ h1))
  · have hff : f = f' := (hker f hf.grade_one).resolve_left hf.ne_one
    rcases hker _ h1 with e | e
    · exact Or.inl (mul_inv_eq_one.mp e)
    · right
      rw [hff, ← e]
      exact (inv_mul_cancel_right a b).symm

end StructuralGrading

end SymPlGH.CompactOpening
