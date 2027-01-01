module

public import SymPlGH.Decision.Loops.Cut.Pair
public import SymPlGH.Decision.Spaces.Pair.BimFunctorComp
public import SymPlGH.Decision.Spaces.Pair.OddCorner

/-!
# The corner of `T_c` inside the corner of the natural category (Section 44 and Theorem 44.4)

Section 44 and Theorem 44.4 (in the actual corner at `o` the full target `T = o T_c o` is used). A
unit projection `o` of the component `T_c` is a unit projection of the natural category, and a range of
`T_c` absorbed by `o` is a range of the natural category absorbed by `o` (`tcRange`). This gives a strictly monoidal,
faithful functor `Φ` from the corner of `T_c` at `o` into the corner of the natural category at `o`
(`cornerMove`), preserving adjoints, and its extension `KΦ` to the self-adjoint ranges of the two corners
(`rangeMove`). A realization of the natural corner restricts along `Φ` to a realization of the corner of `T_c`
(`BimFunctor.comp`), and the ranges of the two realizations agree on the moved ranges by definition
(`ranges_obj_move`, `ranges_map_move`): the letters of the corner of `T_c` are read alike in both.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d}
  {gens : Set (NaturalCat Xs)}
  (o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)) [ho : Fact (UnitProj (tcDagger Xs gens) o)]

/-- The underlying map of the unit projection is a unit projection of the natural category. -/
theorem unitProj_hom : UnitProj (naturalDagger Xs) o.hom :=
  ⟨congrArg (fun f : 𝟙_ (NaturalComponent Xs gens) ⟶ _ => f.hom) ho.out.idem,
    congrArg (fun f : 𝟙_ (NaturalComponent Xs gens) ⟶ _ => f.hom) ho.out.sa⟩

/-- The fact `UnitProj (naturalDagger Xs) o.hom`. -/
instance factUnitProj_hom : Fact (UnitProj (naturalDagger Xs) o.hom) := ⟨unitProj_hom o⟩

/-- A range absorbed by the projection stays absorbed in the natural category. -/
theorem absorbs_tcRange {Y : TargetRanges (tcDagger Xs gens)} (h : Absorbs (tcDagger Xs gens) o Y) :
    Absorbs (naturalDagger Xs) o.hom (tcRange Y) :=
  ⟨congrArg (fun f : 𝟙_ (NaturalComponent Xs gens) ⊗ Y.obj.X ⟶ Y.obj.X => f.hom) h.1,
    congrArg (fun f : Y.obj.X ⊗ 𝟙_ (NaturalComponent Xs gens) ⟶ Y.obj.X => f.hom) h.2⟩

/-- A range of `T_c` absorbed by `o` as a range of the natural category absorbed by `o`. -/
def cornerMoveObj (Y : Corner (tcDagger Xs gens) o) : Corner (naturalDagger Xs) o.hom :=
  ⟨tcRange Y.obj, absorbs_tcRange o Y.property⟩

/-- **The corner of `T_c` in the corner of the natural category.** -/
def cornerMove : Corner (tcDagger Xs gens) o ⥤ Corner (naturalDagger Xs) o.hom where
  obj := cornerMoveObj o
  map f := ObjectProperty.homMk (tcRangeMap f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The corner move on objects is the moved object. -/
@[simp] theorem cornerMove_obj (Y : Corner (tcDagger Xs gens) o) :
    (cornerMove o).obj Y = cornerMoveObj o Y := rfl

/-- `cornerMove o` is an additive functor. -/
instance cornerMove_additive : (cornerMove o).Additive where
  map_add := rfl

/-- `cornerMove o` is a `ℂ`-linear functor. -/
instance cornerMove_linear : (cornerMove o).Linear ℂ where
  map_smul _ _ := rfl

/-- The corner move is faithful. -/
theorem cornerMove_injective {X Y : Corner (tcDagger Xs gens) o} {f g : X ⟶ Y}
    (h : (cornerMove o).map f = (cornerMove o).map g) : f = g := by
  apply Corner.hom_ext'
  apply ObjectProperty.hom_ext
  exact congrArg (fun k : (cornerMove o).obj X ⟶ (cornerMove o).obj Y => k.hom.hom.f) h

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : SymPlGH.Evaluation.Odd.Chains.RefFrobenius K}

/-- **The realization of the corner of `T_c` along `Φ`** (Section 44): a realization of the corner of the natural
category at `o`, read on the moved objects and maps. `Φ` is strictly monoidal and preserves adjoints, so every law
is that of the realization of the natural corner. -/
def _root_.SymPlGH.Decision.Spaces.Pair.BimFunctor.alongMove
    (Gb : BimFunctor (Corner.dagger (d := naturalDagger Xs) (o := o.hom)) F) :
    BimFunctor (Corner.dagger (d := tcDagger Xs gens) (o := o)) F where
  obj X := Gb.obj ((cornerMove o).obj X)
  map :=
    { toFun := fun f => Gb.map ((cornerMove o).map f)
      map_add' := fun f g => map_add Gb.map ((cornerMove o).map f) ((cornerMove o).map g)
      map_smul' := fun c f => map_smul Gb.map c ((cornerMove o).map f) }
  injective h := cornerMove_injective o (Gb.injective h)
  map_id X := Gb.map_id ((cornerMove o).obj X)
  map_comp f g := Gb.map_comp ((cornerMove o).map f) ((cornerMove o).map g)
  map_adjoint f := Gb.map_adjoint ((cornerMove o).map f)
  μ X Y := Gb.μ ((cornerMove o).obj X) ((cornerMove o).obj Y)
  μ_unitary X Y := Gb.μ_unitary ((cornerMove o).obj X) ((cornerMove o).obj Y)
  ε := Gb.ε
  ε_unitary := Gb.ε_unitary
  map_tensor f g := Gb.map_tensor ((cornerMove o).map f) ((cornerMove o).map g)
  map_associator X Y Z :=
    Gb.map_associator ((cornerMove o).obj X) ((cornerMove o).obj Y) ((cornerMove o).obj Z)
  map_leftUnitor X := Gb.map_leftUnitor ((cornerMove o).obj X)
  map_rightUnitor X := Gb.map_rightUnitor ((cornerMove o).obj X)

/-! ### The self-adjoint ranges of the two corners -/

/-- **A range of the corner of `T_c` as a range of the corner of the natural category** (`KΦ`). -/
def rangeMove (P : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) :
    TargetRanges (Corner.dagger (d := naturalDagger Xs) (o := o.hom)) :=
  ⟨⟨(cornerMove o).obj P.obj.X, (cornerMove o).map P.obj.p, by rw [← Functor.map_comp, P.obj.idem]⟩,
    congrArg (cornerMove o).map P.property⟩

/-- A map of ranges of the corner of `T_c`, moved. -/
def rangeMoveMap {P Q : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (f : P ⟶ Q) :
    rangeMove o P ⟶ rangeMove o Q :=
  ObjectProperty.homMk ⟨(cornerMove o).map f.hom.f, by
    show (cornerMove o).map P.obj.p ≫ (cornerMove o).map f.hom.f ≫ (cornerMove o).map Q.obj.p = _
    rw [← Functor.map_comp, ← Functor.map_comp, f.hom.comm]⟩

end SymPlGH.Decision.Loops.Cut
