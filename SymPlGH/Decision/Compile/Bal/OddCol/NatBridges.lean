module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatLetters
public import SymPlGH.Decision.Compile.Bal.OddCol.BridgeReal
public import SymPlGH.Decision.Spaces.Graded.TransportNamed

/-!
# The bridges of all simple units as realized bridges of the balanced word category

See Section 44. Bridges of the
unit of the ranges of the natural category are bridges of its ranges symmetric for the identity, on the identity
ranges (`natUB`); bridges whose objects are named are carried along a word functor (`Bridges.mapNames`); carried along
the word functor of the realized ranges, every isometry `a_i` is a realized map (`NatB.tm`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v u' v' u₃ v₃

/-! ### Maps of word functors at identifications of words -/

section Tools

variable {K₁ : Type u} [Category.{v} K₁] [MonoidalCategory K₁] [Preadditive K₁] [Linear ℂ K₁]
  [MonoidalPreadditive K₁] [MonoidalLinear ℂ K₁] {d₁ : MonoidalDagger K₁}
  {K₂ : Type u'} [Category.{v'} K₂] [MonoidalCategory K₂] [Preadditive K₂] [Linear ℂ K₂]
  [MonoidalPreadditive K₂] [MonoidalLinear ℂ K₂] {d₂ : MonoidalDagger K₂} {L : Type} {V : L → K₁} {W : L → K₂}

end Tools

section Realized

variable {K' : Type u} [Category.{v} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K'] {dK : MonoidalDagger K'}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Gk : BimFunctor dK F} {Λ : ℕ → K'} {A : ℕ → BimCat F} {vs : ∀ n, Gk.obj (Λ n) ≅ A n}
  {hv : UnitaryIsos (A₀ := fun n => Gk.obj (Λ n)) vs}

/-- **The images of the word functor are realized maps.** -/
theorem NatB.natΦ_map {X Y : Word ℕ} (f : real Λ X ⟶ real Λ Y) : NatB Gk Λ vs hv ((natΦ Gk Λ vs hv).map f) := by
  have h := NatB.comp (NatB.eqToHom (Gk := Gk) (Λ := Λ) (vs := vs) (hv := hv) (real_cLet (A := A) X))
    (NatB.comp (NatB.of_map f) (NatB.eqToHom (Gk := Gk) (Λ := Λ) (vs := vs) (hv := hv) (real_cLet (A := A) Y).symm))
  simpa using h

/-- **The maps carried along the word functor between named objects are realized maps.** -/
theorem NatB.tm {X Y : K'} {X' Y' : BalObj A} (a : NPair Λ (cLet _root_.id A) X X')
    (b : NPair Λ (cLet _root_.id A) Y Y') (f : X ⟶ Y) : NatB Gk Λ vs hv (Graded.tm (natΦ Gk Λ vs hv) a b f) :=
  NatB.comp (NatB.eqToHom _) (NatB.comp (NatB.natΦ_map _) (NatB.eqToHom _))

end Realized

/-! ### Bridges on the identity ranges -/

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)

/-- Maps of ranges of the natural category are equal when their arrows are. -/
theorem natRanges_hom_ext {P Q : natRanges Od} {f g : P ⟶ Q} (h : f.hom.f.hom = g.hom.f.hom) : f = g :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (ObjectProperty.hom_ext _ h))

/-- The unit-map functor on natural target ranges preserves identities. -/
theorem natUnitMap_id (X : TargetRanges (naturalDagger Od.Xs)) : natUnitMap Od (𝟙 X) = 𝟙 _ := rfl

/-- The unit-map functor on natural target ranges preserves zero maps. -/
theorem natUnitMap_zero {X Y : TargetRanges (naturalDagger Od.Xs)} : natUnitMap Od (0 : X ⟶ Y) = 0 := rfl

/-- The natural map of a sum is the sum of the natural maps. -/
theorem natUnitMap_add {X Y : TargetRanges (naturalDagger Od.Xs)} (f g : X ⟶ Y) :
    natUnitMap Od (f + g) = natUnitMap Od f + natUnitMap Od g := rfl

/-- The natural map of a finite sum is the sum of the natural maps. -/
theorem natUnitMap_sum {X Y : TargetRanges (naturalDagger Od.Xs)} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    natUnitMap Od (∑ i ∈ s, f i) = ∑ i ∈ s, natUnitMap Od (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, natUnitMap_add, ih]

variable (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
  (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))

/-- The isometry of a bridge on the identity ranges: the same arrow. -/
def natUBa (i : UB.I) : 𝟙_ (natRanges Od) ⟶ natUnit Od (UB.Db i) ⊗ natUnit Od (UB.Db' i) :=
  fullMap (A := 𝟙_ (natRanges Od)) (B := natUnit Od (UB.Db i) ⊗ natUnit Od (UB.Db' i)) rfl
    (MonoidalCategory.id_tensorHom_id _ _) (ObjectProperty.homMk (UB.a i))

/-- The natural bridge map times its adjoint is the natural map of the bridge times its adjoint. -/
theorem natUBa_proj (i : UB.I) :
    natUBa Od UB i ≫ (natRangesDagger Od).adjoint (natUBa Od UB i) =
      natUnitMap Od (UB.a i ≫ (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint (UB.a i)) :=
  natRanges_hom_ext Od rfl

/-- **The bridges of the unit of the ranges of the natural category, on the identity ranges.** -/
def natUB {κ Λ : Type} (R' : κ → natRanges Od) (D' : Λ → natRanges Od) : Bridges (natRangesDagger Od) R' D' where
  I := UB.I
  fin := UB.fin
  o := UB.o
  o_o := UB.o_o
  Db i := natUnit Od (UB.Db i)
  Db' i := natUnit Od (UB.Db' i)
  a := natUBa Od UB
  e_orth i j hij := by
    simp only [natUBa_proj]
    have h := congrArg (natUnitMap Od) (UB.e_orth i j hij)
    rw [natUnitMap_comp, natUnitMap_zero] at h
    exact h
  e_sum := by
    simp only [natUBa_proj]
    have h := congrArg (natUnitMap Od) UB.e_sum
    rw [natUnitMap_sum, natUnitMap_id] at h
    exact h
  Db_left i := by
    rw [natUBa_proj]
    apply natRanges_hom_ext
    have e : ((λ_ (natUnit Od (UB.Db i))).inv ≫
        natUnitMap Od (UB.a i ≫ (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint (UB.a i)) ▷
          natUnit Od (UB.Db i) ≫ (λ_ (natUnit Od (UB.Db i))).hom).hom.f.hom =
        (𝟙 _ ≫ (λ_ (UB.Db i)).inv) ≫
          ((UB.a i ≫ (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint (UB.a i)) ⊗ₘ 𝟙 (UB.Db i)) ≫
            ((𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (UB.Db i)).hom) := rfl
    refine e.trans ?_
    simp only [Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight]
    exact UB.Db_left i
  Db'_right i := by
    rw [natUBa_proj]
    apply natRanges_hom_ext
    have e : ((ρ_ (natUnit Od (UB.Db' i))).inv ≫ natUnit Od (UB.Db' i) ◁
        natUnitMap Od (UB.a i ≫ (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint (UB.a i)) ≫
          (ρ_ (natUnit Od (UB.Db' i))).hom).hom.f.hom =
        (𝟙 _ ≫ (ρ_ (UB.Db' i)).inv) ≫
          (𝟙 (UB.Db' i) ⊗ₘ (UB.a i ≫ (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint (UB.a i))) ≫
            ((𝟙 _ ⊗ₘ 𝟙 _) ≫ (ρ_ (UB.Db' i)).hom) := rfl
    refine e.trans ?_
    simp only [Category.id_comp, MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id]
    exact UB.Db'_right i

end Unit

/-! ### Composites of word functors -/

section Comp

variable {K₁ : Type u} [Category.{v} K₁] [MonoidalCategory K₁] [Preadditive K₁] [Linear ℂ K₁]
  [MonoidalPreadditive K₁] [MonoidalLinear ℂ K₁] {d₁ : MonoidalDagger K₁}
  {K₂ : Type u'} [Category.{v'} K₂] [MonoidalCategory K₂] [Preadditive K₂] [Linear ℂ K₂]
  [MonoidalPreadditive K₂] [MonoidalLinear ℂ K₂] {d₂ : MonoidalDagger K₂}
  {K₃ : Type u₃} [Category.{v₃} K₃] [MonoidalCategory K₃] [Preadditive K₃] [Linear ℂ K₃]
  [MonoidalPreadditive K₃] [MonoidalLinear ℂ K₃] {d₃ : MonoidalDagger K₃}
  {L : Type} {V : L → K₁} {W : L → K₂} {U : L → K₃}

/-- **The composite of two word functors.** -/
def _root_.SymPlGH.Decision.Spaces.Pair.WordFunctor.comp (Φ₁ : WordFunctor d₁ d₂ V W)
    (Φ₂ : WordFunctor d₂ d₃ W U) : WordFunctor d₁ d₃ V U where
  map := Φ₂.map.comp Φ₁.map
  injective h := Φ₁.injective (Φ₂.injective h)
  map_id X := by
    change Φ₂.map (Φ₁.map (𝟙 _)) = _
    rw [Φ₁.map_id, Φ₂.map_id]
  map_comp f g := by
    change Φ₂.map (Φ₁.map (f ≫ g)) = Φ₂.map (Φ₁.map f) ≫ Φ₂.map (Φ₁.map g)
    rw [Φ₁.map_comp, Φ₂.map_comp]
  map_adjoint f := by
    change Φ₂.map (Φ₁.map (d₁.adjoint f)) = d₃.adjoint (Φ₂.map (Φ₁.map f))
    rw [Φ₁.map_adjoint, Φ₂.map_adjoint]
  map_tensor {X Y X' Y'} f g := by
    change Φ₂.map (Φ₁.map (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g)) =
      Φ₂.map (Φ₁.map f) ⊗ₘ Φ₂.map (Φ₁.map g)
    rw [Φ₁.map_tensor, Φ₂.map_tensor]
  map_associator X Y Z := by
    change Φ₂.map (Φ₁.map (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (α_ _ _ _).hom) = _
    rw [Φ₁.map_associator, Φ₂.map_associator]
  map_leftUnitor X := by
    change Φ₂.map (Φ₁.map (X := .tensor .empty X) (Y := X) (λ_ _).hom) = _
    rw [Φ₁.map_leftUnitor, Φ₂.map_leftUnitor]
  map_rightUnitor X := by
    change Φ₂.map (Φ₁.map (X := .tensor X .empty) (Y := X) (ρ_ _).hom) = _
    rw [Φ₁.map_rightUnitor, Φ₂.map_rightUnitor]

/-- The composite of two word functors acts on maps by applying the first and then the second. -/
theorem _root_.SymPlGH.Decision.Spaces.Pair.WordFunctor.comp_map (Φ₁ : WordFunctor d₁ d₂ V W)
    (Φ₂ : WordFunctor d₂ d₃ W U) {X Y : Word L} (f : real V X ⟶ real V Y) :
    (Φ₁.comp Φ₂).map f = Φ₂.map (Φ₁.map f) := rfl

end Comp

/-! ### Bridges carried along a word functor -/

section Carry

variable {K₁ : Type u} [Category.{v} K₁] [MonoidalCategory K₁] [Preadditive K₁] [Linear ℂ K₁]
  [MonoidalPreadditive K₁] [MonoidalLinear ℂ K₁] {d₁ : MonoidalDagger K₁}
  {K₂ : Type u'} [Category.{v'} K₂] [MonoidalCategory K₂] [Preadditive K₂] [Linear ℂ K₂]
  [MonoidalPreadditive K₂] [MonoidalLinear ℂ K₂] {d₂ : MonoidalDagger K₂}
  {Nm : Type} {V : Nm → K₁} {W : Nm → K₂}
  (Ψ : WordFunctor d₁ d₂ V W) {κo Λo : Type} {Ro : κo → K₁} {Do : Λo → K₁} (br : Bridges d₁ Ro Do)
  (Dn Dn' : br.I → Nm) (hD : ∀ i, br.Db i = V (Dn i)) (hD' : ∀ i, br.Db' i = V (Dn' i))

/-- The name of a bridge `D_i`. -/
@[reducible] def bridgeName (i : br.I) : NPair V W (br.Db i) (W (Dn i)) := ⟨.letter (Dn i), hD i, rfl⟩

/-- The name of a bridge `D'_i`. -/
@[reducible] def bridgeName' (i : br.I) : NPair V W (br.Db' i) (W (Dn' i)) := ⟨.letter (Dn' i), hD' i, rfl⟩

/-- **Bridges whose objects are named, carried along the word functor**: the same indices, the bridges carried to
their names, the isometries carried. -/
def Bridges.mapNames {κo' Λo' : Type} (Ro' : κo' → K₂) (Do' : Λo' → K₂) : Bridges d₂ Ro' Do' where
  I := br.I
  fin := br.fin
  o := br.o
  o_o := br.o_o
  Db i := W (Dn i)
  Db' i := W (Dn' i)
  a i := tm Ψ (NPair.unit V W) ((bridgeName br Dn hD i).tensor (bridgeName' br Dn' hD' i)) (br.a i)
  e_orth i j hij := by
    have hp : ∀ k, tm Ψ (NPair.unit V W) ((bridgeName br Dn hD k).tensor (bridgeName' br Dn' hD' k)) (br.a k) ≫
        d₂.adjoint (tm Ψ (NPair.unit V W) ((bridgeName br Dn hD k).tensor (bridgeName' br Dn' hD' k)) (br.a k)) =
        tm Ψ (NPair.unit V W) (NPair.unit V W) (br.a k ≫ d₁.adjoint (br.a k)) := fun k => by
      rw [← tm_adjoint, ← tm_comp]
    rw [hp, hp, ← tm_comp, br.e_orth i j hij, tm_zero]
  e_sum := by
    have hp : ∀ k, tm Ψ (NPair.unit V W) ((bridgeName br Dn hD k).tensor (bridgeName' br Dn' hD' k)) (br.a k) ≫
        d₂.adjoint (tm Ψ (NPair.unit V W) ((bridgeName br Dn hD k).tensor (bridgeName' br Dn' hD' k)) (br.a k)) =
        tm Ψ (NPair.unit V W) (NPair.unit V W) (br.a k ≫ d₁.adjoint (br.a k)) := fun k => by
      rw [← tm_adjoint, ← tm_comp]
    simp only [hp]
    rw [← tm_sum, br.e_sum, tm_id]
  Db_left i := by
    rw [← tm_adjoint, ← tm_comp, ← tm_leftUnitor_inv (bridgeName br Dn hD i),
      ← tm_whiskerRight _ _ (bridgeName br Dn hD i), ← tm_leftUnitor (bridgeName br Dn hD i), ← tm_comp,
      ← tm_comp, br.Db_left i, tm_id]
  Db'_right i := by
    rw [← tm_adjoint, ← tm_comp, ← tm_rightUnitor_inv (bridgeName' br Dn' hD' i),
      ← tm_whiskerLeft (bridgeName' br Dn' hD' i), ← tm_rightUnitor (bridgeName' br Dn' hD' i), ← tm_comp,
      ← tm_comp, br.Db'_right i, tm_id]

end Carry

end SymPlGH.Decision.Compile.Bal.OddCol
