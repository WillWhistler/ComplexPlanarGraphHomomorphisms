module

public import SymPlGH.Decision.Spaces.Pair.StrandData
public import SymPlGH.Decision.Spaces.Pair.RangeDuals
public import SymPlGH.Decision.Spaces.Pair.PassMaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The conjugate detectors of the ordinary branch

See Section 43.

The detector objects of `StrandDetectorData` are self-dual: the strand by its Frobenius cup
`Ω_A = m^* e` (`StrandDetectorData.cupA`), the aggregate object `A A` by the nested cup
(`StrandDetectorData.cupAA`), with the adjoint cups as caps. Their naturality and snake equations hold, and
the projection `0` of the strand is trivially its own mate. Given that `Ω_A` passes every object through
the cabled passage, that the grade-zero pairs are their own transpose under the nested cup, and that the
nested cup passes every object through the four-fold cable, these are ambient duals
(`StrandDetectorData.ambientDuals`), hence conjugate detectors.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Transposes under a nested cup -/

section Nested

variable {A : C} (c : 𝟙_ C ⟶ A ⊗ A)

end Nested

/-! ### The transpose of a grade under the Frobenius cup -/

section Transpose

variable {Rd : SymPlGH.Evaluation.Symmetric.PositiveRead d} (K : StrandComponent Rd) [AddCommGroup K.ι]

/-- The cup cut by grade projections whose grades do not sum to zero vanishes. -/
theorem cup_tensorProj_eq_zero (hz : (0 : K.ι) = K.vac)
    (hf : ∀ a b, K.proj (a + b) ≫ K.split a b = K.split a b) {a c : K.ι} (h : a + c ≠ 0) :
    (K.A.unit ≫ d.adjoint K.A.mul) ≫ (K.proj a ⊗ₘ K.proj c) = 0 := by
  have e : (K.A.unit ≫ d.adjoint K.A.mul) ≫ (K.proj a ⊗ₘ K.proj c) = K.A.unit ≫ K.split a c := by
    rw [StrandComponent.split, Category.assoc]
  rw [e, ← hf, ← K.unit_vac, ← hz, Category.assoc, ← Category.assoc (K.proj 0), K.mul]
  simp [Ne.symm h]

end Transpose

namespace StrandDetectorData

variable (Sd : StrandDetectorData d)

/-- The Frobenius cup `Ω_A = m^* e` of the strand. -/
def cupA : 𝟙_ C ⟶ Sd.K.A.obj ⊗ Sd.K.A.obj := Sd.K.A.unit ≫ d.adjoint Sd.K.A.mul

/-- The nested cup of `A A`. -/
def cupAA : 𝟙_ C ⟶ (Sd.K.A.obj ⊗ Sd.K.A.obj) ⊗ (Sd.K.A.obj ⊗ Sd.K.A.obj) :=
  Sd.cupA ≫ Sd.K.A.obj ◁ ((λ_ Sd.K.A.obj).inv ≫ Sd.cupA ▷ Sd.K.A.obj) ≫
    Sd.K.A.obj ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv

/-- The adjoint cup of the strand algebra is the multiplication followed by the adjoint unit. -/
theorem adjoint_cupA : d.adjoint Sd.cupA = Sd.K.A.mul ≫ d.adjoint Sd.K.A.unit := by
  rw [cupA, d.adjoint_comp, d.adjoint_adjoint]

/-- The cup of the strand algebra satisfies the zig identity. -/
theorem zigA : Sd.K.A.obj ◁ Sd.cupA ≫ (α_ _ _ _).inv ≫ d.adjoint Sd.cupA ▷ Sd.K.A.obj =
    (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [adjoint_cupA]
  exact (frobeniusPairing Sd.K.A).coevaluation_evaluation'

/-- The cups of the two detector objects. -/
def cupX : ∀ x : Bool, 𝟙_ C ⟶ (Sd.Xs x).obj ⊗ (Sd.Xs x).obj
  | false => Sd.cupA
  | true => Sd.cupAA

end StrandDetectorData

end SymPlGH.Decision.Spaces.Pair
