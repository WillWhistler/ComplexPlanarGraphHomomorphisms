module

public import SymPlGH.Decision.Spaces.Pair.NaturalDetectorRanges
public import SymPlGH.Decision.Spaces.Pair.TargetSums
public import SymPlGH.Decision.Spaces.Pair.BimFunctor
public import SymPlGH.Decision.Spaces.Fibres.Ranges

/-!
# The range of a detector cut by a projection

See Sections 44 and 43 (ranges). Let `X` be a detector of a `ℂ`-linear monoidal dagger category `C`
and `p` a self-adjoint idempotent on its object which commutes with its passages
(`p ▷ T ≫ r_T = r_T ≫ T ◁ p`) and satisfies the naturality equation. The self-adjoint ranges `(Y, q)` of `C` whose
projection satisfies the naturality equation for `X` form a full monoidal subcategory `NatRanges X` of the ranges,
closed under orthogonal sums (`natRange_sums`) and containing the range of `p`. In it the range of
`p` is a detector (`natRangeDetector`): its passage through `(Y, q)` is the passage of `X` cut by
`p ⊗ q`, unitary on the ranges because `p` and `q` commute with it. The arrows satisfying the naturality equation for
this detector are those commuting with the cut passage (`natRangeDetector_natural_of_cut`); every arrow whose
underlying arrow satisfies the naturality equation for `X` is one (`natRangeDetector_natural_of`).

The detector ranges of the detector are its object with the identity projection
(`natRangeDetectorRanges`), from the double passage of `X` on `p ⊗ p`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.IdempotentCompletion SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

local notation "P" => DaggerKaroubi d.toComplexDagger

namespace DetectorPassage

variable {X : DetectorPassage d}

/-- Natural maps are closed under finite sums. -/
theorem natural_sum {T T' : C} {ι : Type*} (s : Finset ι) {f : ι → (T ⟶ T')}
    (h : ∀ i ∈ s, X.Natural (f i)) : X.Natural (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact natural_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact natural_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end DetectorPassage

variable (X : DetectorPassage d)

/-- The self-adjoint ranges whose projection satisfies the naturality equation for the detector `X`. -/
def natRange : ObjectProperty P := fun Y => X.Natural Y.obj.p

/-- The property `natRange X` contains the unit and is closed under the tensor product. -/
instance natRange_isMonoidal : (natRange X).IsMonoidal where
  prop_unit := DetectorPassage.natural_id (𝟙_ C)
  prop_tensor Y Y' hY hY' := DetectorPassage.natural_tensorHom (X := X) (f := Y.obj.p) (g := Y'.obj.p)
    hY hY'

/-- **The ranges natural for a detector**: a full monoidal subcategory of the self-adjoint ranges. -/
abbrev NatRanges := (natRange X).FullSubcategory

/-- The adjoint of the ranges natural for a detector. -/
def natRangeDagger : MonoidalDagger (NatRanges X) :=
  (DaggerKaroubi.monoidalDagger d).fullSubcategory (natRange X)

variable {X}

/-- The underlying arrow of an arrow of natural ranges. -/
abbrev natRangeUnd {Y Y' : NatRanges X} (g : Y ⟶ Y') : Y.obj.obj.X ⟶ Y'.obj.obj.X := g.hom.hom.f

/-- Taking underlying maps of natural range maps is injective. -/
theorem natRangeUnd_injective {Y Y' : NatRanges X} :
    Function.Injective (natRangeUnd (X := X) (Y := Y) (Y' := Y')) := fun _ _ h =>
  (natRange X).ι.map_injective ((projectionProperty d.toComplexDagger).ι.map_injective
    (Karoubi.hom_ext _ _ h))

/-! ### The faithful positive functionals, finite dimension and orthogonal sums -/

/-- The faithful positive functionals of the ranges natural for a detector. -/
def natRangeRowState (rows : ∀ Y : C, d.toComplexDagger.RowState Y) (Y : NatRanges X) :
    (natRangeDagger X).toComplexDagger.RowState Y where
  functional := (rangeRowState Y.obj (rows Y.obj.obj.X)).functional ∘ₗ
    { toFun := fun f : Y ⟶ Y => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  hermitian a := (rangeRowState Y.obj (rows Y.obj.obj.X)).hermitian a.hom
  positive Z f := (rangeRowState Y.obj (rows Y.obj.obj.X)).positive Z.obj f.hom
  faithful Z f hf := (natRange X).ι.map_injective
    ((rangeRowState Y.obj (rows Y.obj.obj.X)).faithful Z.obj f.hom hf)

/-- When the hom spaces of the ambient category are finite-dimensional, so are those of the natural
    ranges. -/
theorem natRange_finiteDimensional (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y'))
    (Y Y' : NatRanges X) : FiniteDimensional ℂ (Y ⟶ Y') :=
  haveI := range_finiteDimensional d.toComplexDagger fin Y.obj Y'.obj
  FiniteDimensional.of_injective
    ({ toFun := fun f : Y ⟶ Y' => f.hom
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (Y ⟶ Y') →ₗ[ℂ] (Y.obj ⟶ Y'.obj))
    (natRange X).ι.map_injective

/-! ### The range detector -/

section Detector

variable (p : X.obj ⟶ X.obj) (hp : p ≫ p = p) (hps : d.adjoint p = p)
  (hpc : ∀ T : C, p ▷ T ≫ X.pass T = X.pass T ≫ T ◁ p) (hpn : X.Natural p)

include hpc in
/-- A natural map is balanced against the passage of the detector. -/
theorem natRange_balance {T T' : C} {e : T ⟶ T'} (he : X.Natural e) :
    (p ⊗ₘ e) ≫ X.pass T' = X.pass T ≫ (e ⊗ₘ p) := by
  rw [tensorHom_def, Category.assoc, he, ← Category.assoc, hpc, Category.assoc, whisker_exchange,
    tensorHom_def]

/-- **The range of the projection**, an object of the ranges natural for the detector. -/
def natRangeObj : NatRanges X := ⟨rangeObj p hp hps, hpn⟩

/-- The passage of the range of `p` through a natural range: the passage of `X` cut by the two
projections. -/
def natRangePassK (Y : NatRanges X) :
    (rangeObj p hp hps).obj ⊗ Y.obj.obj ⟶ Y.obj.obj ⊗ (rangeObj p hp hps).obj :=
  cornerHom (X := (rangeObj p hp hps).obj ⊗ Y.obj.obj) (Y := Y.obj.obj ⊗ (rangeObj p hp hps).obj)
    (X.pass Y.obj.obj.X) (natRange_balance p hpc Y.property)

include hp hps hpc in
/-- The cut passage is a partial isometry whose range projection is the cut range. -/
theorem natRange_pass_unitary (Y : NatRanges X) :
    d.adjoint ((p ⊗ₘ Y.obj.obj.p) ≫ X.pass Y.obj.obj.X) ≫ (p ⊗ₘ Y.obj.obj.p) ≫ X.pass Y.obj.obj.X =
      Y.obj.obj.p ⊗ₘ p := by
  have hY : d.adjoint Y.obj.obj.p = Y.obj.obj.p := Y.obj.property
  have hP0 : d.adjoint (p ⊗ₘ Y.obj.obj.p) = p ⊗ₘ Y.obj.obj.p := by
    rw [DaggerKaroubi.adjoint_tensor, hps, hY]
  have idem : (p ⊗ₘ Y.obj.obj.p) ≫ (p ⊗ₘ Y.obj.obj.p) = p ⊗ₘ Y.obj.obj.p := by
    rw [tensorHom_comp_tensorHom, hp, Y.obj.obj.idem]
  rw [d.adjoint_comp, hP0, Category.assoc, ← Category.assoc (p ⊗ₘ Y.obj.obj.p), idem,
    natRange_balance p hpc Y.property, ← Category.assoc, X.unitary, Category.id_comp]

include hp hps hpc in
/-- The cut passage is a partial isometry whose initial projection is the cut range. -/
theorem natRange_pass_unitary' (Y : NatRanges X) :
    ((p ⊗ₘ Y.obj.obj.p) ≫ X.pass Y.obj.obj.X) ≫ d.adjoint ((p ⊗ₘ Y.obj.obj.p) ≫ X.pass Y.obj.obj.X) =
      p ⊗ₘ Y.obj.obj.p := by
  have hY : d.adjoint Y.obj.obj.p = Y.obj.obj.p := Y.obj.property
  have hP0 : d.adjoint (p ⊗ₘ Y.obj.obj.p) = p ⊗ₘ Y.obj.obj.p := by
    rw [DaggerKaroubi.adjoint_tensor, hps, hY]
  have idem : (p ⊗ₘ Y.obj.obj.p) ≫ (p ⊗ₘ Y.obj.obj.p) = p ⊗ₘ Y.obj.obj.p := by
    rw [tensorHom_comp_tensorHom, hp, Y.obj.obj.idem]
  rw [d.adjoint_comp, hP0, Category.assoc, ← Category.assoc (X.pass Y.obj.obj.X), X.unitary',
    Category.id_comp, idem]

/-- **The range of `p` is a detector of the ranges natural for `X`** (for Lemma 14.9): its passage
through a natural range `(Y, q)` is the passage of `X` cut by `p ⊗ q`. -/
def natRangeDetector : DetectorPassage (natRangeDagger X) where
  obj := natRangeObj p hp hps hpn
  pass Y := ObjectProperty.homMk (ObjectProperty.homMk (natRangePassK p hp hps hpc Y))
  tensor Y Y' := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    change natRangePassK p hp hps hpc (Y ⊗ Y') = (IdempotentCompletion.associator _ _ _).inv ≫
      (natRangePassK p hp hps hpc Y ⊗ₘ 𝟙 Y'.obj.obj) ≫ (IdempotentCompletion.associator _ _ _).hom ≫
      (𝟙 Y.obj.obj ⊗ₘ natRangePassK p hp hps hpc Y') ≫ (IdempotentCompletion.associator _ _ _).inv
    rw [← cornerHom_id, ← cornerHom_id, natRangePassK, natRangePassK, natRangePassK]
    erw [tensor_cornerHom, tensor_cornerHom]
    rw [IdempotentCompletion.associator, IdempotentCompletion.associator, cornerIso, cornerIso]
    erw [cornerHom_comp, cornerHom_comp, cornerHom_comp, cornerHom_comp]
    · apply cornerHom_congr
      exact congrArg (((rangeObj p hp hps).obj ⊗ (Y ⊗ Y').obj.obj).p ≫ ·)
        ((X.tensor Y.obj.obj.X Y'.obj.obj.X).trans (by rw [← tensorHom_id, ← id_tensorHom]; rfl))
    all_goals first
      | exact associator_inv_naturality _ _ _
      | exact associator_naturality _ _ _
  unit := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    change natRangePassK p hp hps hpc (𝟙_ (NatRanges X)) = (IdempotentCompletion.rightUnitor _).hom ≫
      (IdempotentCompletion.leftUnitor _).inv
    rw [natRangePassK, IdempotentCompletion.rightUnitor, IdempotentCompletion.leftUnitor, cornerIso,
      cornerIso]
    erw [cornerHom_comp]
    · apply cornerHom_congr
      exact congrArg (((rangeObj p hp hps).obj ⊗ (𝟙_ (NatRanges X)).obj.obj).p ≫ ·) X.unit
    all_goals first
      | exact (show ((rangeObj p hp hps).obj.p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X.obj).hom = (ρ_ X.obj).hom ≫ p by
          rw [tensorHom_id]; exact rightUnitor_naturality p)
      | exact (show p ≫ (λ_ X.obj).inv = (λ_ X.obj).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ p) by
          rw [id_tensorHom]; exact leftUnitor_inv_naturality p)
  unitary Y := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    exact natRange_pass_unitary p hp hps hpc Y
  unitary' Y := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    exact natRange_pass_unitary' p hp hps hpc Y

include hp in
/-- **An arrow of natural ranges commuting with the passage of `X` cut by `p` satisfies the naturality equation for
the range detector.** -/
theorem natRangeDetector_natural_of_cut {Y Y' : NatRanges X} (g : Y ⟶ Y')
    (h : (p ⊗ₘ natRangeUnd g) ≫ X.pass Y'.obj.obj.X =
      (p ▷ Y.obj.obj.X) ≫ X.pass Y.obj.obj.X ≫ (natRangeUnd g ▷ X.obj)) :
    (natRangeDetector p hp hps hpc hpn).Natural g := by
  unfold DetectorPassage.Natural
  apply natRangeUnd_injective
  change (p ⊗ₘ g.hom.hom.f) ≫ ((p ⊗ₘ Y'.obj.obj.p) ≫ X.pass Y'.obj.obj.X) =
    ((p ⊗ₘ Y.obj.obj.p) ≫ X.pass Y.obj.obj.X) ≫ (g.hom.hom.f ⊗ₘ p)
  have hg : g.hom.hom.f ≫ Y'.obj.obj.p = g.hom.hom.f := Karoubi.comp_p g.hom.hom
  have hg' : Y.obj.obj.p ≫ g.hom.hom.f = g.hom.hom.f := Karoubi.p_comp g.hom.hom
  rw [← Category.assoc, tensorHom_comp_tensorHom, hp, hg, natRange_balance p hpc Y.property, Category.assoc,
    tensorHom_comp_tensorHom, hg', hp, h, ← Category.assoc, hpc, Category.assoc, whisker_exchange, tensorHom_def]

include hp in
/-- **An arrow of natural ranges satisfies the naturality equation for the range detector** when its underlying arrow
does for `X`. -/
theorem natRangeDetector_natural_of {Y Y' : NatRanges X} (g : Y ⟶ Y') (h : X.Natural (natRangeUnd g)) :
    (natRangeDetector p hp hps hpc hpn).Natural g :=
  natRangeDetector_natural_of_cut p hp hps hpc hpn g (by rw [tensorHom_def, Category.assoc, h])

/-! ### Orthogonal sums -/

include hp hps hpc hpn in
/-- **Orthogonal sums of the natural ranges** whose inclusions satisfy the naturality equation for the range detector,
from orthogonal sums of `C` whose inclusions satisfy the naturality equation for `X`. -/
theorem natRange_sums
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (Y : C) (O : OrthDecomp d Y n A), ∀ j, X.Natural (O.ι j))
    (n : ℕ) (B : Fin n → NatRanges X) :
    ∃ (Y : NatRanges X) (O : OrthDecomp (natRangeDagger X) Y n B),
      ∀ j, (natRangeDetector p hp hps hpc hpn).Natural (O.ι j) := by
  obtain ⟨Y, O, hO⟩ := sums n (fun j => (B j).obj.obj.X)
  have hproj : X.Natural (blockProj (B := fun j => (B j).obj) O) :=
    DetectorPassage.natural_sum _ fun j _ => DetectorPassage.natural_comp
      (DetectorPassage.natural_adjoint (hO j))
      (DetectorPassage.natural_comp (B j).property (hO j))
  let D := rangeDecomp (B := fun j => (B j).obj) O
  refine ⟨⟨sumObj (B := fun j => (B j).obj) O, hproj⟩,
    { ι := fun j => ObjectProperty.homMk (D.ι j)
      iso := fun j => (natRange X).ι.map_injective (D.iso j)
      orth := fun j k h => (natRange X).ι.map_injective (D.orth j k h)
      total := (natRange X).ι.map_injective ?_ }, fun j => ?_⟩
  · rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    exact D.total
  · refine natRangeDetector_natural_of p hp hps hpc hpn _ ?_
    change X.Natural ((B j).obj.obj.p ≫ O.ι j)
    exact DetectorPassage.natural_comp (B j).property (hO j)

/-! ### The detector ranges -/

include hp in
/-- The range detector passage is natural when the passage is. -/
theorem natRangeDetector_pass_natural (hpass : ∀ T : C, X.Natural (X.pass T)) (T : NatRanges X) :
    (natRangeDetector p hp hps hpc hpn).Natural ((natRangeDetector p hp hps hpc hpn).pass T) :=
  natRangeDetector_natural_of p hp hps hpc hpn _ (DetectorPassage.natural_comp
    (DetectorPassage.natural_tensorHom hpn T.property) (hpass T.obj.obj.X))

include hp in
/-- The range detector passage through itself is an involution when the cut passage is. -/
theorem natRangeDetector_symm (hsymm : (p ⊗ₘ p) ≫ X.pass X.obj ≫ X.pass X.obj = p ⊗ₘ p) :
    (natRangeDetector p hp hps hpc hpn).pass (natRangeDetector p hp hps hpc hpn).obj ≫
      (natRangeDetector p hp hps hpc hpn).pass (natRangeDetector p hp hps hpc hpn).obj = 𝟙 _ := by
  apply natRangeUnd_injective
  change ((p ⊗ₘ p) ≫ X.pass X.obj) ≫ ((p ⊗ₘ p) ≫ X.pass X.obj) = p ⊗ₘ p
  rw [Category.assoc, ← Category.assoc (X.pass X.obj), ← natRange_balance p hpc hpn,
    ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, hp, Category.assoc]
  exact hsymm

variable (gens : Set (NaturalCat fun _ : Unit => natRangeDetector p hp hps hpc hpn))

include hp in
/-- **The detector ranges of the range detector** (for Theorem 43.9): the range of `p`
with the identity projection, when the passages of `X` satisfy the naturality equation for `X` and the double
passage of `X` is trivial on `p ⊗ p`. -/
def natRangeDetectorRanges (hmem : TcProp (fun _ : Unit => natRangeDetector p hp hps hpc hpn) gens
      ⟨(natRangeDetector p hp hps hpc hpn).obj⟩)
    (hpass : ∀ T : C, X.Natural (X.pass T))
    (hsymm : (p ⊗ₘ p) ≫ X.pass X.obj ≫ X.pass X.obj = p ⊗ₘ p) :
    DetectorRanges (fun _ : Unit => natRangeDetector p hp hps hpc hpn) gens where
  pass_natural _ _ T := natRangeDetector_pass_natural p hp hps hpc hpn hpass T
  mem _ := hmem
  proj _ := 𝟙 _
  proj_natural _ _ := DetectorPassage.natural_id _
  idem _ := Category.id_comp _
  sa _ := (natRangeDagger X).adjoint_id _
  proj_pass _ T := by rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id]
  symm _ _ := by
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    exact natRangeDetector_symm p hp hps hpc hpn hsymm

/-- Under the generating and passage conditions, the projection of the detector range is the
    identity. -/
theorem natRangeDetectorRanges_proj (hmem : TcProp (fun _ : Unit => natRangeDetector p hp hps hpc hpn)
      gens ⟨(natRangeDetector p hp hps hpc hpn).obj⟩)
    (hpass : ∀ T : C, X.Natural (X.pass T))
    (hsymm : (p ⊗ₘ p) ≫ X.pass X.obj ≫ X.pass X.obj = p ⊗ₘ p) (x : Unit) :
    (natRangeDetectorRanges p hp hps hpc hpn gens hmem hpass hsymm).proj x = 𝟙 _ := rfl

end Detector

end SymPlGH.Decision.Spaces.Pair
