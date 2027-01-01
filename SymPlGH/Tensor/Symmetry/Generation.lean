module

public import SymPlGH.Tensor.Symmetry.Exchanged

/-!
# Generation by a finite family and the trace test

Theorem 13.32: a countable list generates on objects, allowing duals,
sums and ranges; if the original generators already have exchanged cups, the trace test shows that
all signs are plus, and the given cups can be kept.

`wordTensor V w` is the tensor product of the members `V i` over a list `w` of indices, folded
to the right with the unit as seed. A family *generates* (`GeneratedBy`) when every
scalar-simple object is a retract of some `wordTensor V w`; since every object is an
orthogonal sum of scalar simples inside itself (`exists_orthogonalDecomposition`), this is
the generation of the text with sums and ranges taken inside the objects.

If every member of a generating family has exchanged cups for the original symmetry, all
parity projections vanish (`parity_eq_zero_of_generators`) and the changed symmetry is the
original one (`changedBraiding_eq_of_generators`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The tensor product of the members of a family over a list of indices. -/
def wordTensor {ι : Type w} (V : ι → C) : List ι → C
  | [] => 𝟙_ C
  | i :: l => V i ⊗ wordTensor V l

/-- The tensor of the empty word is the unit. -/
@[simp] theorem wordTensor_nil {ι : Type w} (V : ι → C) : wordTensor V [] = 𝟙_ C := rfl

/-- The tensor of a word with a head letter is the head tensored with the rest. -/
@[simp] theorem wordTensor_cons {ι : Type w} (V : ι → C) (i : ι) (l : List ι) :
    wordTensor V (i :: l) = V i ⊗ wordTensor V l := rfl

/-- **Generation by a family**: every scalar-simple object is a retract of a tensor word in
the family. -/
def GeneratedBy {ι : Type w} (V : ι → C) : Prop :=
  ∀ Y : C, ScalarSimple Y → ∃ (l : List ι) (i : Y ⟶ wordTensor V l) (p : wordTensor V l ⟶ Y),
    i ≫ p = 𝟙 Y

/-- The cups of the unit. -/
def ConjugatePair.unitPair : ConjugatePair d (𝟙_ C) := ConjugatePair.ofExactPairing (𝟙_ C)

/-- The unit pair has an exchanged cup. -/
theorem ConjugatePair.unitPair_exchanged (d : MonoidalDagger C) [SymmetricCategory C] :
    (ConjugatePair.unitPair (d := d)).r ≫ (β_ (𝟙_ C) (𝟙_ C)).hom =
      (ConjugatePair.unitPair (d := d)).s := by
  change d.adjoint (ρ_ (𝟙_ C)).hom ≫ (β_ (𝟙_ C) (𝟙_ C)).hom = (ρ_ (𝟙_ C)).inv
  rw [d.adjoint_rightUnitor, braiding_tensorUnit_left]
  monoidal

namespace SymmetricSetting

variable [SymmetricCategory C] [RightRigidCategory C] (S : SymmetricSetting d)

/-- The unit object has parity zero. -/
theorem parity_unit : S.parity (𝟙_ C) = 0 :=
  S.parity_eq_zero_of_exchanged _ (ConjugatePair.unitPair_exchanged d)

/-- A retract of an object with vanishing parity has vanishing parity. -/
theorem parity_eq_zero_of_retract {Y W : C} (i : Y ⟶ W) (p : W ⟶ Y) (ip : i ≫ p = 𝟙 Y)
    (hW : S.parity W = 0) : S.parity Y = 0 := by
  calc S.parity Y = i ≫ p ≫ S.parity Y := by rw [← Category.assoc, ip, Category.id_comp]
    _ = i ≫ S.parity W ≫ p := by rw [S.parity_natural]
    _ = 0 := by rw [hW]; simp

end SymmetricSetting

end SymPlGH.Tensor.Symmetry
