module

public import SymPlGH.Decision.Spaces.Pair.SymRanges
public import SymPlGH.Decision.Spaces.Pair.Realization
public import SymPlGH.Decision.Loops.Cut.Ranges
public import SymPlGH.Decision.Compile.Bal.OddCol.NatWord

/-!
# The symmetric ranges of a unit projection among all self-adjoint ranges

Section 44 and Theorem 44.4, at the sum of the corners: the graded data of
the sum of the corners live in the symmetric ranges of the sum `e` of the corner units, while the bridges and the
carriers of the original problem do not. Every self-adjoint range is a symmetric range of the identity of the unit
(`symRange_one`), so the symmetric ranges of `e` and their ranges sit, with the same idempotents and arrows, among
those of the identity (`widen`, `widenMap`); the inclusion is strict monoidal and keeps adjoints (`widen_*`), and
read on the words of letters it is a word functor (`widenWF`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Loops.Cut

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The identity of the unit is a unit projection. -/
instance factUnitProj_one : Fact (UnitProj d (𝟙 (𝟙_ C))) := ⟨⟨Category.id_comp _, d.adjoint_id _⟩⟩

/-- **Every self-adjoint range is a symmetric range of the identity of the unit.** -/
theorem symRange_one (X : TargetRanges d) : SymRange d (𝟙 (𝟙_ C)) X := by
  change lact (unitK d (𝟙 (𝟙_ C))) X = ract (unitK d (𝟙 (𝟙_ C))) X
  rw [show unitK d (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ (TargetRanges d)) from und_injective rfl, lact_id', ract_id']

variable {e : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d e)]

/-- A symmetric range of `e` as a symmetric range of the identity. -/
abbrev wideObj (X : SymRanges d e) : SymRanges d (𝟙 (𝟙_ C)) := ⟨X.obj, symRange_one X.obj⟩

/-- A map of symmetric ranges of `e` as a map of symmetric ranges of the identity. -/
abbrev wideObjMap {X X' : SymRanges d e} (f : X ⟶ X') : wideObj X ⟶ wideObj X' := ObjectProperty.homMk f.hom

/-- Widening preserves composition. -/
theorem wideObjMap_comp {X X' X'' : SymRanges d e} (f : X ⟶ X') (g : X' ⟶ X'') :
    wideObjMap (f ≫ g) = wideObjMap f ≫ wideObjMap g := rfl

/-- Widening commutes with adjoints. -/
theorem wideObjMap_adjoint {X X' : SymRanges d e} (f : X ⟶ X') :
    wideObjMap ((symDagger d e).adjoint f) = (symDagger d (𝟙 (𝟙_ C))).adjoint (wideObjMap f) := rfl

/-- **A range of the symmetric ranges of `e` among those of the identity**: the same idempotent. -/
def widen (Y : TargetRanges (symDagger d e)) : TargetRanges (symDagger d (𝟙 (𝟙_ C))) :=
  ⟨⟨wideObj Y.obj.X, wideObjMap Y.obj.p, by rw [← wideObjMap_comp, Y.obj.idem]⟩,
    show (symDagger d (𝟙 (𝟙_ C))).adjoint (wideObjMap Y.obj.p) = wideObjMap Y.obj.p by
      rw [← wideObjMap_adjoint]
      exact congrArg wideObjMap (show (symDagger d e).adjoint Y.obj.p = Y.obj.p from Y.property)⟩

/-- **A map of ranges, widened**: the same arrow. -/
def widenMap {Y Y' : TargetRanges (symDagger d e)} (f : Y ⟶ Y') : widen Y ⟶ widen Y' :=
  ObjectProperty.homMk ⟨wideObjMap f.hom.f, by
    change wideObjMap Y.obj.p ≫ wideObjMap f.hom.f ≫ wideObjMap Y'.obj.p = _
    rw [← wideObjMap_comp, ← wideObjMap_comp, f.hom.comm]⟩

/-- Widening preserves identities. -/
theorem widenMap_id (Y : TargetRanges (symDagger d e)) : widenMap (𝟙 Y) = 𝟙 _ := rfl

/-- Widening maps of target ranges preserves composition. -/
theorem widenMap_comp {Y Y' Y'' : TargetRanges (symDagger d e)} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    widenMap (f ≫ g) = widenMap f ≫ widenMap g := rfl

/-- Widening preserves tensor products of maps. -/
theorem widenMap_tensor {Y₁ Y₂ Y₃ Y₄ : TargetRanges (symDagger d e)} (f : Y₁ ⟶ Y₂) (g : Y₃ ⟶ Y₄) :
    widenMap (f ⊗ₘ g) = widenMap f ⊗ₘ widenMap g := rfl

/-- Widening maps of ranges commutes with adjoints. -/
theorem widenMap_adjoint {Y Y' : TargetRanges (symDagger d e)} (f : Y ⟶ Y') :
    widenMap ((DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint f) =
      (DaggerKaroubi.monoidalDagger (symDagger d (𝟙 (𝟙_ C)))).adjoint (widenMap f) := rfl

/-- Widening sends associators to associators. -/
theorem widenMap_associator (Y₁ Y₂ Y₃ : TargetRanges (symDagger d e)) :
    widenMap (α_ Y₁ Y₂ Y₃).hom = (α_ (widen Y₁) (widen Y₂) (widen Y₃)).hom := rfl

/-- Widening sends left unitors to left unitors. -/
theorem widenMap_leftUnitor (Y : TargetRanges (symDagger d e)) : widenMap (λ_ Y).hom = (λ_ (widen Y)).hom := rfl

/-- Widening sends right unitors to right unitors. -/
theorem widenMap_rightUnitor (Y : TargetRanges (symDagger d e)) : widenMap (ρ_ Y).hom = (ρ_ (widen Y)).hom := rfl

/-- Widening is injective on maps. -/
theorem widenMap_injective {Y Y' : TargetRanges (symDagger d e)} {f g : Y ⟶ Y'} (h : widenMap f = widenMap g) :
    f = g :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (ObjectProperty.hom_ext _
    (congrArg (fun k : widen Y ⟶ widen Y' => k.hom.f.hom) h)))

/-! ### The widened words -/

variable {L : Type} (V : L → TargetRanges (symDagger d e))

/-- **The reading of a widened word is the widened reading.** -/
theorem real_widen : ∀ X : Word L, real (fun l => widen (V l)) X = widen (real V X)
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    show real (fun l => widen (V l)) X ⊗ real (fun l => widen (V l)) Y = widen (real V X) ⊗ widen (real V Y)
    rw [real_widen X, real_widen Y]

/-- The map of a widened word. -/
def widenW {X Y : Word L} (f : real V X ⟶ real V Y) :
    real (fun l => widen (V l)) X ⟶ real (fun l => widen (V l)) Y :=
  eqToHom (real_widen V X) ≫ widenMap f ≫ eqToHom (real_widen V Y).symm

/-- **The widening read on the words of letters**, a word functor. -/
def widenWF : WordFunctor (DaggerKaroubi.monoidalDagger (symDagger d e))
    (DaggerKaroubi.monoidalDagger (symDagger d (𝟙 (𝟙_ C)))) V (fun l => widen (V l)) where
  map {X Y} :=
    { toFun := widenW V
      map_add' := fun f g => by
        change eqToHom _ ≫ widenMap (f + g) ≫ eqToHom _ =
          eqToHom _ ≫ widenMap f ≫ eqToHom _ + eqToHom _ ≫ widenMap g ≫ eqToHom _
        rw [show widenMap (f + g) = widenMap f + widenMap g from rfl, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c f => by
        change eqToHom _ ≫ widenMap (c • f) ≫ eqToHom _ = c • (eqToHom _ ≫ widenMap f ≫ eqToHom _)
        rw [show widenMap (c • f) = c • widenMap f from rfl, Linear.smul_comp, Linear.comp_smul] }
  injective {X Y} f g h := by
    apply widenMap_injective
    have h₁ : widenW V f = widenW V g := h
    unfold widenW at h₁
    have h₂ := congrArg (fun k => eqToHom (real_widen V X).symm ≫ k ≫ eqToHom (real_widen V Y)) h₁
    simpa using h₂
  map_id X := by
    change eqToHom _ ≫ widenMap (𝟙 (real V X)) ≫ eqToHom _ = 𝟙 _
    rw [widenMap_id]
    simp
  map_comp f g := by
    change eqToHom _ ≫ widenMap (f ≫ g) ≫ eqToHom _ =
      (eqToHom _ ≫ widenMap f ≫ eqToHom _) ≫ (eqToHom _ ≫ widenMap g ≫ eqToHom _)
    rw [widenMap_comp]
    simp
  map_adjoint f := by
    change widenW V _ = (DaggerKaroubi.monoidalDagger (symDagger d (𝟙 (𝟙_ C)))).adjoint (widenW V f)
    rw [widenW, widenMap_adjoint, widenW, adjoint_conj]
  map_tensor {X Y X' Y'} f g := by
    change widenW V (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) = widenW V f ⊗ₘ widenW V g
    rw [widenW, widenW, widenW, widenMap_tensor, tensor_conj]
    rfl
  map_associator X Y Z := by
    change widenW V (X := (X.tensor Y).tensor Z) (Y := X.tensor (Y.tensor Z)) (α_ _ _ _).hom = _
    rw [widenW, widenMap_associator, associator_conj (real_widen V X) (real_widen V Y) (real_widen V Z)]
    rfl
  map_leftUnitor X := by
    change widenW V (X := .tensor .empty X) (Y := X) (λ_ _).hom = _
    rw [widenW, widenMap_leftUnitor, leftUnitor_conj (real_widen V X)]
    rfl
  map_rightUnitor X := by
    change widenW V (X := .tensor X .empty) (Y := X) (ρ_ _).hom = _
    rw [widenW, widenMap_rightUnitor, rightUnitor_conj (real_widen V X)]
    rfl

end SymPlGH.Decision.Compile.Bal.OddCol
