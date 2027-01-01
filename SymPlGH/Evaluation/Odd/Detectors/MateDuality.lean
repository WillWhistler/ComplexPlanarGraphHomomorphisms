module

public import SymPlGH.Evaluation.Odd.Detectors.PaddedDensity
public import SymPlGH.Evaluation.Odd.Detectors.PaddingData

/-!
# The genuine mate of a passage and the passage of the cup (Lemma 15.16 of (a)–(b))

Lemma 15.16 (unbent by the genuine mate), Section 15 (the genuine mates).

For a duality `η : 1 → Zᵛ ⊗ Z`, `ε : Z ⊗ Zᵛ → 1` of a carrier `Z` and a unitary passage `r` of `X`
through `Z`, the genuine mate is the bend of `r^*` (`mateMap`). The cup passes the cable of the
mate and `r` literally (`mate_cup_natural`), by the snake of `Z` and the unitarity of `r`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {X Z Zd : C}

/-- **The genuine mate** of a passage `r` of `X` through `Z`: the bend of `r^*` by the duality. -/
def mateMap (η : 𝟙_ C ⟶ Zd ⊗ Z) (ε : Z ⊗ Zd ⟶ 𝟙_ C) (r : Passage d X Z) : X ⊗ Zd ⟶ Zd ⊗ X :=
  (λ_ _).inv ≫ (η ▷ (X ⊗ Zd)) ≫ (α_ _ _ _).hom ≫ Zd ◁ (α_ _ _ _).inv ≫
    Zd ◁ (d.adjoint r.map ▷ Zd) ≫ Zd ◁ (α_ _ _ _).hom ≫ Zd ◁ X ◁ ε ≫ Zd ◁ (ρ_ X).hom

/-- **The cup passes the cable of the genuine mate and the passage literally.** -/
theorem mate_cup_natural (η : 𝟙_ C ⟶ Zd ⊗ Z) (ε : Z ⊗ Zd ⟶ 𝟙_ C)
    (zig : Z ◁ η ≫ (α_ Z Zd Z).inv ≫ ε ▷ Z = (ρ_ Z).hom ≫ (λ_ Z).inv) (r : Passage d X Z)
    (rd : Passage d X Zd) (hrd : rd.map = mateMap η ε r) :
    PassNatural (Passage.throughUnit X) (rd.cable r) η := by
  show X ◁ η ≫ ((α_ X Zd Z).inv ≫ rd.map ▷ Z ≫ (α_ Zd X Z).hom ≫ Zd ◁ r.map ≫ (α_ Zd Z X).inv) =
    ((ρ_ X).hom ≫ (λ_ X).inv) ≫ η ▷ X
  rw [hrd]
  unfold mateMap
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (X ◁ η) ≫ η ▷ (X ⊗ (Zd ⊗ Z))) ⊗≫
        Zd ◁ (d.adjoint r.map ▷ (Zd ⊗ Z)) ⊗≫ Zd ◁ X ◁ (ε ▷ Z) ⊗≫ Zd ◁ r.map ⊗≫
        𝟙 ((Zd ⊗ Z) ⊗ X) := by monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (X ⊗ 𝟙_ C) ⊗≫ Zd ◁ ((Z ⊗ X) ◁ η ≫ d.adjoint r.map ▷ (Zd ⊗ Z)) ⊗≫
        Zd ◁ X ◁ (ε ▷ Z) ⊗≫ Zd ◁ r.map ⊗≫ 𝟙 ((Zd ⊗ Z) ⊗ X) := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η ▷ (X ⊗ 𝟙_ C) ⊗≫ Zd ◁ (d.adjoint r.map ▷ 𝟙_ C) ⊗≫
        Zd ◁ X ◁ (Z ◁ η ≫ (α_ Z Zd Z).inv ≫ ε ▷ Z) ⊗≫ Zd ◁ r.map ⊗≫ 𝟙 ((Zd ⊗ Z) ⊗ X) := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η ▷ X ⊗≫ Zd ◁ (d.adjoint r.map ≫ r.map) ⊗≫ 𝟙 ((Zd ⊗ Z) ⊗ X) := by
        rw [zig]; monoidal
    _ = _ := by rw [r.unitary_right]; monoidal

/-! ### The standard duality of a coordinate space -/

open SymPlGH.Evaluation.Frames in
/-- The cup `∑ eᵢ ⊗ eᵢ` of a coordinate space with itself. -/
def coordCup (Z : Coord) : 𝟙_ Coord ⟶ Z ⊗ Z :=
  Coord.ofMat (Matrix.of fun (p : Z.ι × Z.ι) (_ : PUnit) => if p.1 = p.2 then (1 : ℂ) else 0)

open SymPlGH.Evaluation.Frames in
/-- The cap `∑ eᵢ^* ⊗ eᵢ^*`. -/
def coordCap (Z : Coord) : Z ⊗ Z ⟶ 𝟙_ Coord :=
  Coord.ofMat (Matrix.of fun (_ : PUnit) (p : Z.ι × Z.ι) => if p.1 = p.2 then (1 : ℂ) else 0)

open SymPlGH.Evaluation.Frames in
/-- The coordinate cup and cap of an object satisfy the zig snake identity. -/
theorem coord_zig (Z : Coord) :
    Z ◁ coordCup Z ≫ (α_ Z Z Z).inv ≫ coordCap Z ▷ Z = (ρ_ Z).hom ≫ (λ_ Z).inv := by
  classical
  ext ⟨u, j⟩ ⟨i, v⟩
  cases u; cases v
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight,
    Coord.mat_associator_inv, Coord.mat_rightUnitor_hom, Coord.mat_leftUnitor_inv, coordCup,
    coordCap, Coord.mat_ofMat, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Coord.permMatrix, Matrix.of_apply, Matrix.one_apply]
  change (∑ x : Z.ι × (Z.ι × Z.ι), _) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp [Equiv.prodAssoc, Equiv.punitProd, Equiv.prodPUnit, Finset.sum_ite_eq,
    Prod.ext_iff, ite_and, eq_comm]
  rw [Finset.sum_comm]
  change _ = ∑ y : Z.ι × Z.ι, _
  rw [Fintype.sum_prod_type]
  by_cases h : j = i
  · subst h; simp
  · simp [h]; exact fun e => h e.symm

/-! ### Lemma 15.16 unbent between two ordinary passages -/

/-! ### The padded dualities of a padding -/

namespace PaddingData

variable {X : C} (Pd : PaddingData d X)

/-- The genuine mate of the ordinary passage through `M A H` for the standard duality. -/
def ordinaryMate {A : C} (r : Passage d X A) : Pd.Xo ⊗ Pd.padObj A ⟶ Pd.padObj A ⊗ Pd.Xo :=
  mateMap (coordCup _) (coordCap _) (Pd.ordinaryPassage r)

/-- **The padded dualities** (Lemma 15.16: the ordinary duality of `Z_T`, unbent
by the genuine mate): the standard duality of each padded carrier, with the genuine mate of the
ordinary padded passage, given that the genuine mates are unitary. -/
def paddedDuality {ι : Type} (obj : ι → C) (r : ∀ i, Passage d X (obj i))
    (mate_left : ∀ i, Pd.ordinaryMate (r i) ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Pd.ordinaryMate (r i)) = 𝟙 _)
    (mate_right : ∀ i, SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Pd.ordinaryMate (r i)) ≫ Pd.ordinaryMate (r i) = 𝟙 _) :
    (Pd.toPaddedReading obj r).PaddedDuality where
  Zd i := Pd.padObj (obj i)
  rod i := ⟨Pd.ordinaryMate (r i), mate_left i, mate_right i⟩
  cup _ := coordCup _
  cap _ := coordCap _
  zig _ := coord_zig _
  cup_passes i := mate_cup_natural (coordCup _) (coordCap _) (coord_zig _) (Pd.ordinaryPassage (r i))
    ⟨Pd.ordinaryMate (r i), mate_left i, mate_right i⟩ rfl

end PaddingData

end SymPlGH.Evaluation.Odd.Detectors
