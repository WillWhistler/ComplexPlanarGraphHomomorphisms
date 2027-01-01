module

public import SymPlGH.Evaluation.Odd.Structure.PassMirror
public import SymPlGH.Evaluation.Odd.Fine.CutCrossings

/-!
# The inputs of the mirror of a passage from a detector (Lemma 15.16)

Lemma 15.16.

For a detector, naturality for a cap of two letters is the cable form of the input `hnat` of
`Structure.passMirror_eval` (`DetectorPassage.passMirror_hnat`), and a product passing as the cable of its two inputs
with a unit passing literally give the input `hflip` for the form `m ≫ u†` (`DetectorPassage.passMirror_hflip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace DetectorPassage

variable {X : DetectorPassage d}

/-- **A detector natural for a cap of two letters passes it as the cable of its passages.** -/
theorem passMirror_hnat {T T' : C} {εQ : T ⊗ T' ⟶ 𝟙_ C} (h : X.Natural εQ) :
    (α_ X.obj T T').inv ≫ (X.pass T ▷ T') ≫ (α_ T X.obj T').hom ≫ (T ◁ X.pass T') ≫ (α_ T T' X.obj).inv ≫
      (εQ ▷ X.obj) = (X.obj ◁ εQ) ≫ (ρ_ X.obj).hom ≫ 𝟙 X.obj ≫ (λ_ X.obj).inv := by
  unfold Natural at h
  rw [X.unit, X.tensor] at h
  simpa only [Category.assoc, Category.id_comp] using h.symm

/-- **A product passing as the cable of its inputs and a unit passing literally**: the cable of the passages of the
detector through `T` followed by the form `m ≫ u†` is the form beside `T`. -/
theorem passMirror_hflip {T : C} {m : X.obj ⊗ X.obj ⟶ X.obj} {u : 𝟙_ C ⟶ X.obj} (hm : X.MulFlip m T)
    (hu : X.UnitFlip u T) :
    (α_ X.obj X.obj T).hom ≫ (X.obj ◁ X.pass T) ≫ (α_ X.obj T X.obj).inv ≫ (X.pass T ▷ X.obj) ≫
        (α_ T X.obj X.obj).hom ≫ (T ◁ (m ≫ d.adjoint u)) =
      (((𝟙 X.obj ⊗ₘ 𝟙 X.obj) ≫ (m ≫ d.adjoint u)) ▷ T) ≫ (λ_ T).hom ≫ (ρ_ T).inv := by
  have aL : d.adjoint (λ_ T).inv = (λ_ T).hom := by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have aR : d.adjoint (ρ_ T).inv = (ρ_ T).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have k := congrArg d.adjoint hu
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, aL, aR, Category.assoc] at k
  have hu' : X.pass T ≫ (T ◁ d.adjoint u) = (d.adjoint u ▷ T) ≫ (λ_ T).hom ≫ (ρ_ T).inv := by
    calc X.pass T ≫ (T ◁ d.adjoint u) = X.pass T ≫ ((T ◁ d.adjoint u) ≫ (ρ_ T).hom) ≫ (ρ_ T).inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (d.adjoint u ▷ T) ≫ (λ_ T).hom ≫ (ρ_ T).inv := by
          rw [← k]
          simp only [Category.assoc]
          rw [← Category.assoc (X.pass T) (d.adjoint (X.pass T)), X.unitary', Category.id_comp]
  have hm' : (m ▷ T) ≫ X.pass T = DetectorPassage.cablePass X X T ≫ (T ◁ m) := hm
  unfold DetectorPassage.cablePass at hm'
  simp only [Category.assoc] at hm'
  calc (α_ X.obj X.obj T).hom ≫ (X.obj ◁ X.pass T) ≫ (α_ X.obj T X.obj).inv ≫ (X.pass T ▷ X.obj) ≫
        (α_ T X.obj X.obj).hom ≫ (T ◁ (m ≫ d.adjoint u))
      = ((α_ X.obj X.obj T).hom ≫ X.obj ◁ X.pass T ≫ (α_ X.obj T X.obj).inv ≫ X.pass T ▷ X.obj ≫
          (α_ T X.obj X.obj).hom ≫ T ◁ m) ≫ (T ◁ d.adjoint u) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((m ▷ T) ≫ X.pass T) ≫ (T ◁ d.adjoint u) := by rw [hm']
    _ = (m ▷ T) ≫ (d.adjoint u ▷ T) ≫ (λ_ T).hom ≫ (ρ_ T).inv := by rw [Category.assoc, hu']
    _ = (((𝟙 X.obj ⊗ₘ 𝟙 X.obj) ≫ (m ≫ d.adjoint u)) ▷ T) ≫ (λ_ T).hom ≫ (ρ_ T).inv := by
        rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
          MonoidalCategory.comp_whiskerRight, Category.assoc]

end DetectorPassage

end SymPlGH.Decision.Spaces.Pair
