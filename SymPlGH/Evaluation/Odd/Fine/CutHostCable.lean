module

public import SymPlGH.Evaluation.Odd.Fine.CutCrossingRanges
public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDuals

/-!
# The passage of the host of a cut through every object (Lemma 15.16)

Lemma 15.16 and Lemma 15.17 (the native passages of the vacuum through
the pieces of the host).

From the crossings of a cut up to the closed arrows (`CutCrossingsCore`):

* `DetectorPassage.Flips X Y f T`: a map `f` from the object of `X` to that of `Y` commuting with the
  passages through `T`, `(f ▷ T) c^Y_T = c^X_T (T ◁ f)`; closed under composition, cables and
  associators (`Flips.comp`, `Flips.cable`, `Flips.associator_hom`, `Flips.associator_inv`). A product
  passing `T` (`DetectorPassage.MulFlip`) is such a map from the cable of `X` with itself to `X`, and a
  projection keeping the passage (`DetectorPassage.EndoFlip`) one from `X` to `X`.
* `CutCrossingsCore.twistPassage`: the twist `τ` passes the products and units of both strands, so the host is
  a special dagger Frobenius algebra (`CutCrossingsCore.hostFrobeniusLaws`).
* `CutCrossingsCore.hostDetector`: the passage of the host `D_R ⊗ D_L` through every object, the cable of the
  two strands (`D_L` passing first); `hostCable`, its passage through the host.
* In the passed slot the host passage is natural for the host product, unit, grades and vacuum projection
  and for its own passages (`hostDetector_natural`, `strand_natural_*`); in the passing slot it flips the
  host unit (`hostUnit_unitFlip`), keeps the vacuum projection (`vacProj_flips`) and passes the host
  product (`hostMul_mulFlip`): the twist is a map of detectors by the braid relation of the two strands
  (`twist_flips`, and on the cable of two hosts `twist_flipsCable`), and the product of the host is composed
  of the twist, associators and the two strand products.
* `CutCrossingsCore.hostAlgebra`: the host as a Frobenius algebra, with the copairing identities
  `hostMul_adjoint_left` and `hostMul_adjoint_right`.
* The laws of `hostCable` as a passage of the host through itself: unitary (`hostCable_unitary`,
  `hostCable_unitary'`), natural for the grades on the passed slot (`hostCable_passed_proj`) and for the
  vacuum projection on the passing slot (`hostCable_passing_vac`), the unit flip
  (`hostCable_passing_unit`), the products on either slot (`hostCable_passing_mul`,
  `hostCable_passed_mul`) and the braid relation (`hostCable_braid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace DetectorPassage

/-- **A map of detectors in the passing slot**: `f` followed by the passage of `Y` through `T` is the
passage of `X` through `T` followed by `f`. -/
def Flips (X Y : DetectorPassage d) (f : X.obj ⟶ Y.obj) (T : C) : Prop :=
  (f ▷ T) ≫ Y.pass T = X.pass T ≫ (T ◁ f)

/-- The identity flips through every object. -/
theorem Flips.id (X : DetectorPassage d) (T : C) : Flips X X (𝟙 X.obj) T := by
  unfold Flips
  rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- Flips compose. -/
theorem Flips.comp {X Y Z : DetectorPassage d} {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj} {T : C}
    (hf : Flips X Y f T) (hg : Flips Y Z g T) : Flips X Z (f ≫ g) T := by
  unfold Flips at *
  rw [comp_whiskerRight, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]

/-- **The cable of two maps of detectors** is a map of the cables. -/
theorem Flips.cable {X₁ X₂ Y₁ Y₂ : DetectorPassage d} {f₁ : X₁.obj ⟶ Y₁.obj} {f₂ : X₂.obj ⟶ Y₂.obj}
    {T : C} (h₁ : Flips X₁ Y₁ f₁ T) (h₂ : Flips X₂ Y₂ f₂ T) :
    Flips (DetectorPassage.cable X₁ X₂) (DetectorPassage.cable Y₁ Y₂) (f₁ ⊗ₘ f₂) T := by
  unfold Flips at *
  change ((f₁ ⊗ₘ f₂) ▷ T) ≫ cablePass Y₁ Y₂ T = cablePass X₁ X₂ T ≫ (T ◁ (f₁ ⊗ₘ f₂))
  unfold cablePass
  rw [MonoidalCategory.tensorHom_def]
  calc ((f₁ ▷ X₂.obj ≫ Y₁.obj ◁ f₂) ▷ T) ≫ (α_ _ _ _).hom ≫ Y₁.obj ◁ Y₂.pass T ≫ (α_ _ _ _).inv ≫
        Y₁.pass T ▷ Y₂.obj ≫ (α_ _ _ _).hom
      = 𝟙 _ ⊗≫ (f₁ ▷ (X₂.obj ⊗ T)) ⊗≫ (Y₁.obj ◁ ((f₂ ▷ T) ≫ Y₂.pass T)) ⊗≫
          (Y₁.pass T ▷ Y₂.obj) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((f₁ ▷ (X₂.obj ⊗ T)) ≫ (Y₁.obj ◁ X₂.pass T)) ⊗≫ (Y₁.obj ◁ T ◁ f₂) ⊗≫
          (Y₁.pass T ▷ Y₂.obj) ⊗≫ 𝟙 _ := by
        rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ ((X₁.obj ◁ X₂.pass T) ≫ (f₁ ▷ (T ⊗ X₂.obj))) ⊗≫ (Y₁.obj ◁ T ◁ f₂) ⊗≫
          (Y₁.pass T ▷ Y₂.obj) ⊗≫ 𝟙 _ := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X₁.obj ◁ X₂.pass T) ⊗≫ ((f₁ ▷ T) ▷ X₂.obj) ⊗≫
          (((Y₁.obj ⊗ T) ◁ f₂) ≫ (Y₁.pass T ▷ Y₂.obj)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X₁.obj ◁ X₂.pass T) ⊗≫ ((f₁ ▷ T) ▷ X₂.obj) ⊗≫
          ((Y₁.pass T ▷ X₂.obj) ≫ ((T ⊗ Y₁.obj) ◁ f₂)) ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X₁.obj ◁ X₂.pass T) ⊗≫ (((f₁ ▷ T) ≫ Y₁.pass T) ▷ X₂.obj) ⊗≫
          ((T ⊗ Y₁.obj) ◁ f₂) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X₁.obj ◁ X₂.pass T) ⊗≫ ((X₁.pass T ≫ (T ◁ f₁)) ▷ X₂.obj) ⊗≫
          ((T ⊗ Y₁.obj) ◁ f₂) ⊗≫ 𝟙 _ := by
        rw [h₁]
    _ = ((α_ _ _ _).hom ≫ X₁.obj ◁ X₂.pass T ≫ (α_ _ _ _).inv ≫ X₁.pass T ▷ X₂.obj ≫
          (α_ _ _ _).hom) ≫ (T ◁ (f₁ ▷ X₂.obj ≫ Y₁.obj ◁ f₂)) := by
        monoidal

/-- The associator is a map of the nested cables. -/
theorem Flips.associator_hom (X₁ X₂ X₃ : DetectorPassage d) (T : C) :
    Flips (DetectorPassage.cable (DetectorPassage.cable X₁ X₂) X₃)
      (DetectorPassage.cable X₁ (DetectorPassage.cable X₂ X₃)) (α_ X₁.obj X₂.obj X₃.obj).hom T := by
  unfold Flips
  dsimp only [DetectorPassage.cable, cablePass]
  monoidal

/-- The inverse associator is a map of the nested cables. -/
theorem Flips.associator_inv (X₁ X₂ X₃ : DetectorPassage d) (T : C) :
    Flips (DetectorPassage.cable X₁ (DetectorPassage.cable X₂ X₃))
      (DetectorPassage.cable (DetectorPassage.cable X₁ X₂) X₃) (α_ X₁.obj X₂.obj X₃.obj).inv T := by
  unfold Flips
  dsimp only [DetectorPassage.cable, cablePass]
  monoidal

end DetectorPassage

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces.Pair.DetectorPassage (natural_comp natural_id natural_associator
  natural_whiskerLeft natural_whiskerRight natural_associator_inv natural_leftUnitor_inv
  natural_tensorHom)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

include Cr in
/-- **The twist passes the products and units of both strands** (Lemma 15.16): `τ` is the passage of
`D_L` through `D_R` and its adjoint the passage back, natural for the products and units. -/
theorem twistPassage : TwistPassage K.KR.A K.KL.A K.τ where
  unitary := K.τ_unitary
  unitary' := by
    have h : Cr.pass false K.KR.A.obj ≫ D.adjoint (Cr.pass false K.KR.A.obj) = 𝟙 _ :=
      Cr.unitary' false (K.strand true).A.obj
    rwa [show Cr.pass false K.KR.A.obj = K.τ from Cr.twist] at h
  natR := by
    have h : K.KL.A.obj ◁ K.KR.A.mul ≫ Cr.pass false K.KR.A.obj =
        Cr.pass false (K.KR.A.obj ⊗ K.KR.A.obj) ≫ K.KR.A.mul ▷ K.KL.A.obj := Cr.natMul false true
    rw [Cr.tensor false, show Cr.pass false K.KR.A.obj = K.τ from Cr.twist] at h
    exact h
  natL' := by
    have h : K.KR.A.obj ◁ K.KL.A.mul ≫ Cr.pass true K.KL.A.obj =
        Cr.pass true (K.KL.A.obj ⊗ K.KL.A.obj) ≫ K.KL.A.mul ▷ K.KR.A.obj := Cr.natMul true false
    rw [Cr.tensor true, show Cr.pass true K.KL.A.obj = D.adjoint K.τ from Cr.twistBack] at h
    exact h
  unitR := by
    have h : K.KL.A.obj ◁ K.KR.A.unit ≫ Cr.pass false K.KR.A.obj =
        Cr.pass false (𝟙_ C) ≫ K.KR.A.unit ▷ K.KL.A.obj := Cr.natUnit false true
    rw [Cr.unit false, show Cr.pass false K.KR.A.obj = K.τ from Cr.twist] at h
    exact h
  unitL' := by
    have h : K.KR.A.obj ◁ K.KL.A.unit ≫ Cr.pass true K.KL.A.obj =
        Cr.pass true (𝟙_ C) ≫ K.KL.A.unit ▷ K.KR.A.obj := Cr.natUnit true false
    rw [Cr.unit true, show Cr.pass true K.KL.A.obj = D.adjoint K.τ from Cr.twistBack] at h
    exact h

include Cr in
/-- **The host of a cut is a special dagger Frobenius algebra** (Lemma 15.16). -/
theorem hostFrobeniusLaws : K.host.FrobeniusLaws := K.hostFrobeniusLaws Cr.twistPassage

/-! #### The passed slot -/

/-- Both strands are natural for the twist. -/
theorem strand_natural_τ (p : Bool) : (Cr.Xs p).Natural K.τ := by
  have h : (Cr.Xs p).Natural (Cr.pass false K.KR.A.obj) := Cr.braid p false (K.strand true).A.obj
  rwa [show Cr.pass false K.KR.A.obj = K.τ from Cr.twist] at h

/-- Both strands are natural for the host multiplication. -/
theorem strand_natural_hostMul (p : Bool) : (Cr.Xs p).Natural K.hostMul := by
  have hR : (Cr.Xs p).Natural K.KR.A.mul := Cr.natMul p true
  have hL : (Cr.Xs p).Natural K.KL.A.mul := Cr.natMul p false
  unfold CutStrands.hostMul SymPlGH.Evaluation.Odd.Fine.twist
  exact natural_comp (natural_comp (natural_associator _ _ _)
    (natural_comp (natural_tensorHom (natural_id _) (natural_comp (natural_associator_inv _ _ _)
      (natural_comp (natural_tensorHom (Cr.strand_natural_τ p) (natural_id _))
        (natural_associator _ _ _)))) (natural_associator_inv _ _ _)))
    (natural_tensorHom hR hL)

/-- Both strands are natural for the grade projections of the host. -/
theorem strand_natural_hostProj (p : Bool) (g : K.KR.ι × K.KL.ι) :
    (Cr.Xs p).Natural (K.hostProj g) := by
  unfold CutStrands.hostProj
  exact natural_tensorHom (Cr.natProj p true g.1) (Cr.natProj p false g.2)

/-- Both strands are natural for the vacuum projection. -/
theorem strand_natural_vacProj (p : Bool) :
    (Cr.Xs p).Natural (K.KR.proj K.KR.vac ⊗ₘ K.KL.proj K.KL.vac) :=
  natural_tensorHom (Cr.natProj p true K.KR.vac) (Cr.natProj p false K.KL.vac)

/-- Both strands are natural for the host unit. -/
theorem strand_natural_hostUnit (p : Bool) : (Cr.Xs p).Natural K.host.unit :=
  natural_comp (natural_leftUnitor_inv _) (natural_tensorHom (Cr.natUnit p true) (Cr.natUnit p false))

/-- Both strands are natural for their cable passage. -/
theorem strand_natural_cablePass (p : Bool) (T : C) :
    (Cr.Xs p).Natural (DetectorPassage.cablePass (Cr.Xs true) (Cr.Xs false) T) := by
  unfold DetectorPassage.cablePass
  exact natural_comp (natural_associator _ _ _) (natural_comp
    (natural_whiskerLeft _ (Cr.braid p false T)) (natural_comp (natural_associator_inv _ _ _)
      (natural_comp (natural_whiskerRight (Cr.braid p true T) _) (natural_associator _ _ _))))

/-- **The passage of the host through every object**: the cable of the two strands, `D_L` passing
first. -/
abbrev hostDetector : DetectorPassage D := DetectorPassage.cable (Cr.Xs true) (Cr.Xs false)

/-- **The host cable**: the passage of the host through the host. -/
abbrev hostCable : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  DetectorPassage.cablePass (Cr.Xs true) (Cr.Xs false) K.hostObj

/-- The host detector is natural for every map for which both strands are natural. -/
theorem hostDetector_natural {T T' : C} {f : T ⟶ T'} (h : ∀ p, (Cr.Xs p).Natural f) :
    Cr.hostDetector.Natural f :=
  DetectorPassage.cable_natural (h true) (h false)

/-! #### The passing slot -/

/-- The host unit passes every object literally. -/
theorem hostUnit_unitFlip (T : C) : Cr.hostDetector.UnitFlip K.host.unit T :=
  DetectorPassage.UnitFlip.cable (Cr.flipUnit true T) (Cr.flipUnit false T)

/-- The vacuum projection of the host keeps its passage through every object. -/
theorem vacProj_flips (T : C) : DetectorPassage.Flips Cr.hostDetector Cr.hostDetector
    (K.KR.proj K.KR.vac ⊗ₘ K.KL.proj K.KL.vac) T := by
  have hR : DetectorPassage.Flips (Cr.Xs true) (Cr.Xs true) (K.KR.proj K.KR.vac) T :=
    Cr.flipVac true T
  have hL : DetectorPassage.Flips (Cr.Xs false) (Cr.Xs false) (K.KL.proj K.KL.vac) T :=
    Cr.flipVac false T
  exact DetectorPassage.Flips.cable hR hL

/-- **The twist is a map of detectors** (the braid relation of the two strands, Lemma 15.16): passing
`D_L ⊗ D_R` through `T` and then twisting is twisting and then passing `D_R ⊗ D_L`. -/
theorem twist_flips (T : C) : DetectorPassage.Flips
    (DetectorPassage.cable (Cr.Xs false) (Cr.Xs true)) Cr.hostDetector K.τ T := by
  have h0 := Cr.braid false true T
  unfold DetectorPassage.Natural at h0
  dsimp only [CutDetectors.X] at h0
  rw [Cr.tensor false, Cr.tensor false] at h0
  simp only [Category.assoc] at h0
  -- the braid relation with the objects of the strands: `RS = D_R`, `LS = D_L`
  have hS : (Cr.pass false (K.strand true).A.obj ▷ T) ≫
      ((α_ (K.strand true).A.obj (K.strand false).A.obj T).hom ≫
        (K.strand true).A.obj ◁ Cr.pass false T ≫
        (α_ (K.strand true).A.obj T (K.strand false).A.obj).inv ≫
        Cr.pass true T ▷ (K.strand false).A.obj ≫
        (α_ T (K.strand true).A.obj (K.strand false).A.obj).hom) =
      ((α_ (K.strand false).A.obj (K.strand true).A.obj T).hom ≫
        (K.strand false).A.obj ◁ Cr.pass true T ≫
        (α_ (K.strand false).A.obj T (K.strand true).A.obj).inv ≫
        Cr.pass false T ▷ (K.strand true).A.obj ≫
        (α_ T (K.strand false).A.obj (K.strand true).A.obj).hom) ≫
      (T ◁ Cr.pass false (K.strand true).A.obj) := by
    calc (Cr.pass false (K.strand true).A.obj ▷ T) ≫
          ((α_ (K.strand true).A.obj (K.strand false).A.obj T).hom ≫
            (K.strand true).A.obj ◁ Cr.pass false T ≫
            (α_ (K.strand true).A.obj T (K.strand false).A.obj).inv ≫
            Cr.pass true T ▷ (K.strand false).A.obj ≫
            (α_ T (K.strand true).A.obj (K.strand false).A.obj).hom)
        = (α_ (K.strand false).A.obj (K.strand true).A.obj T).hom ≫
            ((α_ (K.strand false).A.obj (K.strand true).A.obj T).inv ≫
            Cr.pass false (K.strand true).A.obj ▷ T ≫
            (α_ (K.strand true).A.obj (K.strand false).A.obj T).hom ≫
            (K.strand true).A.obj ◁ Cr.pass false T ≫
            (α_ (K.strand true).A.obj T (K.strand false).A.obj).inv ≫
            Cr.pass true T ▷ (K.strand false).A.obj) ≫
            (α_ T (K.strand true).A.obj (K.strand false).A.obj).hom := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (α_ (K.strand false).A.obj (K.strand true).A.obj T).hom ≫
            ((K.strand false).A.obj ◁ Cr.pass true T ≫
            (α_ (K.strand false).A.obj T (K.strand true).A.obj).inv ≫
            Cr.pass false T ▷ (K.strand true).A.obj ≫
            (α_ T (K.strand false).A.obj (K.strand true).A.obj).hom ≫
            T ◁ Cr.pass false (K.strand true).A.obj ≫
            (α_ T (K.strand true).A.obj (K.strand false).A.obj).inv) ≫
            (α_ T (K.strand true).A.obj (K.strand false).A.obj).hom := by
          rw [h0]
      _ = _ := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have e := Cr.twist
  unfold DetectorPassage.Flips
  exact (congrArg (fun x => (x ▷ T) ≫ Cr.hostDetector.pass T) e).symm.trans
    (hS.trans (congrArg
      (fun x => (DetectorPassage.cable (Cr.Xs false) (Cr.Xs true)).pass T ≫ (T ◁ x)) e))

/-- **The twist of two hosts is a map of detectors** from the cable of the two hosts to the cable of the two pairs
of strands (the braid relation of the two strands, `twist_flips`). -/
theorem twist_flipsCable (T : C) : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
    (DetectorPassage.cable (DetectorPassage.cable (Cr.Xs true) (Cr.Xs true))
      (DetectorPassage.cable (Cr.Xs false) (Cr.Xs false)))
    (SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ) T := by
  unfold SymPlGH.Evaluation.Odd.Fine.twist
  exact (DetectorPassage.Flips.associator_hom _ _ _ T).comp
    (((DetectorPassage.Flips.id _ T).cable ((DetectorPassage.Flips.associator_inv _ _ _ T).comp
      (((Cr.twist_flips T).cable (DetectorPassage.Flips.id _ T)).comp
        (DetectorPassage.Flips.associator_hom _ _ _ T)))).comp
      (DetectorPassage.Flips.associator_inv _ _ _ T))

/-- **The host product passes every object** (Lemma 15.16): the product of the host is the twist
followed by the two strand products, each a map of detectors. -/
theorem hostMul_mulFlip (T : C) : Cr.hostDetector.MulFlip K.hostMul T := by
  have hR : DetectorPassage.Flips (DetectorPassage.cable (Cr.Xs true) (Cr.Xs true)) (Cr.Xs true)
      K.KR.A.mul T := Cr.flipMul true T
  have hL : DetectorPassage.Flips (DetectorPassage.cable (Cr.Xs false) (Cr.Xs false))
      (Cr.Xs false) K.KL.A.mul T := Cr.flipMul false T
  have h := (Cr.twist_flipsCable T).comp (DetectorPassage.Flips.cable hR hL)
  unfold CutStrands.hostMul
  exact h

/-! #### The laws of the host and of the host cable on `K.hostObj` -/

include Cr in
/-- The host multiplication is associative. -/
theorem hostMul_assoc : (K.hostMul ▷ K.hostObj) ≫ K.hostMul =
    (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ K.hostMul) ≫ K.hostMul :=
  Cr.hostFrobeniusLaws.assoc

include Cr in
/-- The host unit is a left unit. -/
theorem hostUnit_mul : (λ_ K.hostObj).inv ≫
    (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ▷ K.hostObj) ≫ K.hostMul = 𝟙 K.hostObj :=
  Cr.hostFrobeniusLaws.unit_mul

include Cr in
/-- The host unit is a right unit. -/
theorem hostMul_unit : (ρ_ K.hostObj).inv ≫
    (K.hostObj ◁ ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit))) ≫ K.hostMul = 𝟙 K.hostObj :=
  Cr.hostFrobeniusLaws.mul_unit

/-- The host as a special dagger Frobenius algebra. -/
def hostAlgebra : FrobeniusAlgebra D where
  obj := K.hostObj
  mul := K.hostMul
  unit := (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)
  mul_assoc := Cr.hostFrobeniusLaws.assoc
  unit_mul := Cr.hostFrobeniusLaws.unit_mul
  mul_unit := Cr.hostFrobeniusLaws.mul_unit
  special := Cr.hostFrobeniusLaws.special
  frobenius := Cr.hostFrobeniusLaws.frobenius

include Cr in
/-- The host multiplication is associative, in the other bracketing. -/
theorem hostMul_assoc' : (K.hostObj ◁ K.hostMul) ≫ K.hostMul =
    (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) ≫ K.hostMul := by
  rw [Cr.hostMul_assoc, Iso.inv_hom_id_assoc]

include Cr in
/-- The coproduct of the host is the cup followed by the product on the right. -/
theorem hostMul_adjoint_left : (λ_ K.hostObj).inv ≫
    ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ▷ K.hostObj) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ K.hostMul) = D.adjoint K.hostMul :=
  SymPlGH.Evaluation.Odd.Chains.copUnit_left Cr.hostAlgebra

include Cr in
/-- The coproduct of the host is the cup followed by the product on the left. -/
theorem hostMul_adjoint_right : (ρ_ K.hostObj).inv ≫
    (K.hostObj ◁ (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul)) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) = D.adjoint K.hostMul :=
  SymPlGH.Evaluation.Odd.Chains.copUnit_right Cr.hostAlgebra

/-- The host cable is a coisometry. -/
theorem hostCable_unitary : D.adjoint Cr.hostCable ≫ Cr.hostCable = 𝟙 _ :=
  Cr.hostDetector.unitary K.hostObj

/-- The host cable is an isometry. -/
theorem hostCable_unitary' : Cr.hostCable ≫ D.adjoint Cr.hostCable = 𝟙 _ :=
  Cr.hostDetector.unitary' K.hostObj

/-- The grades of the passed host are natural for the host cable. -/
theorem hostCable_passed_proj (g : K.KR.ι × K.KL.ι) :
    (K.hostObj ◁ K.hostProj g) ≫ Cr.hostCable = Cr.hostCable ≫ (K.hostProj g ▷ K.hostObj) :=
  Cr.hostDetector_natural fun p => Cr.strand_natural_hostProj p g

/-- The vacuum projection of the passing host keeps the host cable. -/
theorem hostCable_passing_vac :
    ((K.KR.proj K.KR.vac ⊗ₘ K.KL.proj K.KL.vac) ▷ K.hostObj) ≫ Cr.hostCable =
      Cr.hostCable ≫ (K.hostObj ◁ (K.KR.proj K.KR.vac ⊗ₘ K.KL.proj K.KL.vac)) :=
  Cr.vacProj_flips K.hostObj

/-- The host unit passes the host literally. -/
theorem hostCable_passing_unit : (λ_ K.hostObj).inv ≫
    (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ▷ K.hostObj) ≫ Cr.hostCable =
      (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit))) :=
  Cr.hostUnit_unitFlip K.hostObj

/-- The passing host product passes the host as the cable of its two factors. -/
theorem hostCable_passing_mul : (K.hostMul ▷ K.hostObj) ≫ Cr.hostCable =
    (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ K.hostMul) := by
  have h : (K.hostMul ▷ K.hostObj) ≫ Cr.hostCable =
      ((α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom) ≫ (K.hostObj ◁ K.hostMul) :=
    Cr.hostMul_mulFlip K.hostObj
  rw [h]
  simp only [Category.assoc]

/-- The passed host product is natural for the host cable. -/
theorem hostCable_passed_mul : (K.hostObj ◁ K.hostMul) ≫ Cr.hostCable =
    (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) := by
  have h0 : Cr.hostDetector.Natural K.hostMul :=
    Cr.hostDetector_natural fun p => Cr.strand_natural_hostMul p
  unfold DetectorPassage.Natural at h0
  rw [Cr.hostDetector.tensor K.hostObj K.hostObj] at h0
  have h : (K.hostObj ◁ K.hostMul) ≫ Cr.hostCable =
      ((α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv) ≫ (K.hostMul ▷ K.hostObj) := h0
  rw [h]
  simp only [Category.assoc]

/-- **The braid relation of the host cable** (Lemma 15.16). -/
theorem hostCable_braid : (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
    (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
    (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom =
    (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) := by
  have h0 : Cr.hostDetector.Natural (Cr.hostDetector.pass K.hostObj) :=
    Cr.hostDetector_natural fun p => Cr.strand_natural_cablePass p K.hostObj
  unfold DetectorPassage.Natural at h0
  rw [Cr.hostDetector.tensor K.hostObj Cr.hostDetector.obj,
    Cr.hostDetector.tensor Cr.hostDetector.obj K.hostObj] at h0
  have h : K.hostObj ◁ Cr.hostCable ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
      Cr.hostCable ▷ K.hostObj ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
      K.hostObj ◁ Cr.hostCable ≫ (α_ K.hostObj K.hostObj K.hostObj).inv =
      ((α_ K.hostObj K.hostObj K.hostObj).inv ≫ Cr.hostCable ▷ K.hostObj ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ K.hostObj ◁ Cr.hostCable ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv) ≫ Cr.hostCable ▷ K.hostObj := h0
  simp only [Category.assoc] at h
  calc (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ Cr.hostCable) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom
      = (α_ K.hostObj K.hostObj K.hostObj).hom ≫ ((α_ K.hostObj K.hostObj K.hostObj).inv ≫
          Cr.hostCable ▷ K.hostObj ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
          K.hostObj ◁ Cr.hostCable ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
          Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable ≫
          (α_ K.hostObj K.hostObj K.hostObj).inv ≫ Cr.hostCable ▷ K.hostObj ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom ≫ K.hostObj ◁ Cr.hostCable ≫
          (α_ K.hostObj K.hostObj K.hostObj).inv) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom := by
        rw [h]
    _ = _ := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CutCrossingsCore

end SymPlGH.Evaluation.Odd.Fine
