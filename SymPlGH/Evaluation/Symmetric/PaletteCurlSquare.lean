module

public import SymPlGH.Evaluation.Symmetric.PaletteCurl
public import SymPlGH.Evaluation.Symmetric.RangeCurlRead
public import SymPlGH.Tensor.Symmetry.CurlAdjoint
public import SymPlGH.Decision.Spaces.Fibres.RangesBraided
public import SymPlGH.Evaluation.Symmetric.ComponentInputs

@[expose] public section

attribute [local simp] Function.swap

/-!
# The square of the curl on grade one

See Section 17. The curl of a word with its
native cup and the adjoint cap reads as the partial trace of its crossing; on the strand letter
it is `secondTrace R` for the crossing `R` of the strand with itself (`TypedFamily.read_objCurl_letter`).
When that partial trace is unitary (`TypedFamily.LetterCurlUnitary`; for a strand of one coordinate
`R` is a phase, `TypedFamily.letterCurlUnitary_of_dim_one`), balance makes the curl of
every word unitary (`TypedFamily.objCurl_unitary`), compression by the projections makes the curl
of every range unitary (`TypedFamily.rangeCurl_unitary`), and the images in a unit component and
its palette stay unitary (`componentCurl_unitary`, `OpenedGrades.paletteCurl_unitary`). On a
palette object of grade one the double crossing is the identity, so the curl is self-adjoint,
and a self-adjoint unitary squares to the identity (`OpenedGrades.paletteCurl_sq`).
-/

noncomputable section

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger OrderedCoordinateMatrix Word
open scoped Matrix Kronecker

/-- The native cup of a pairing of coordinates has Gram matrix the identity. -/
theorem cupGram_coevM {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] (σ : I ≃ J) :
    cupGram (coevM σ) = 1 := by
  ext m b
  rw [cupGram_apply, Matrix.one_apply, Fintype.sum_eq_single (σ m)]
  · simp [coevM, σ.injective.eq_iff, eq_comm]
  · intro d hd
    simp [coevM, Ne.symm hd]

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁)

/-- The dagger curl of a word with its native cup and the adjoint cap. -/
def TypedFamily.objCurl (X : Obj F₁) : X ⟶ X :=
  letI := Φ.rigidObj
  letI := Φ.braidedObj
  rightTensorCurl (η_ X Xᘁ) ((Obj.monoidalDagger F₁).adjoint (η_ X Xᘁ)) (β_ X X).hom

/-- **The curl of the strand letter is unitary**: the partial trace over the second factor of the
crossing of the strand with itself is a unitary matrix. -/
def TypedFamily.LetterCurlUnitary : Prop :=
  (secondTrace (I := Fin (F₁.dim ())) (J := Fin (F₁.dim ())) (Φ.passage.c (.letter ()) (.letter ())))ᴴ *
    secondTrace (I := Fin (F₁.dim ())) (J := Fin (F₁.dim ())) (Φ.passage.c (.letter ()) (.letter ())) = 1

/-- **The curl of the strand letter is the partial trace of its crossing.** -/
theorem TypedFamily.read_objCurl_letter :
    Obj.read (Φ.objCurl ⟨.letter ()⟩) =
      secondTrace (I := Fin (F₁.dim ())) (J := Fin (F₁.dim ())) (Φ.passage.c (.letter ()) (.letter ())) := by
  let _ := Φ.rigidObj
  let _ := Φ.braidedObj
  unfold TypedFamily.objCurl
  rw [Obj.read_rightTensorCurl]
  change secondTrace (Φ.passage.c (.letter ()) (.letter ()) *
    ((1 : Matrix (Fin (F₁.dim ())) (Fin (F₁.dim ())) ℂ) ⊗ₖ
      cupGram (coevM (Φ.duals.equiv (.letter ()))))) = _
  rw [cupGram_coevM, Matrix.one_kronecker_one, Matrix.mul_one]

/-- The braiding of the words is unitary. -/
theorem TypedFamily.obj_braiding_unitary (X Y : Obj F₁) :
    letI := Φ.braidedObj
    (Obj.monoidalDagger F₁).adjoint (β_ X Y).hom = (β_ X Y).inv :=
  rfl

/-- **The curl of every word is unitary** when the curl of the strand letter is. -/
theorem TypedFamily.objCurl_unitary (letter : Φ.LetterCurlUnitary) :
    ∀ w : Word Unit, Φ.objCurl ⟨w⟩ ≫ (Obj.monoidalDagger F₁).adjoint (Φ.objCurl ⟨w⟩) = 𝟙 _
  | .empty => by
    let _ := Φ.rigidObj
    let _ := Φ.braidedObj
    have loop : Φ.objCurl ⟨.empty⟩ = 𝟙 _ :=
      (Tensor.Symmetry.rightTensorCurl_unit (C := Obj F₁) _ _).trans Φ.obj_unit_cup_isometry
    rw [loop, (Obj.monoidalDagger F₁).adjoint_id, Category.comp_id]
  | .letter () => by
    apply Obj.read_injective
    change (Obj.read (Φ.objCurl ⟨.letter ()⟩))ᴴ * Obj.read (Φ.objCurl ⟨.letter ()⟩) = 1
    rw [Φ.read_objCurl_letter]
    exact letter
  | .tensor a b => by
    let _ := Φ.rigidObj
    let _ := Φ.braidedObj
    have bal : Φ.objCurl (⟨a⟩ ⊗ ⟨b⟩) = ((β_ (⟨a⟩ : Obj F₁) ⟨b⟩).hom ≫ (β_ (⟨b⟩ : Obj F₁) ⟨a⟩).hom) ≫
        (Φ.objCurl ⟨a⟩ ⊗ₘ Φ.objCurl ⟨b⟩) :=
      Φ.obj_curl_balanced ⟨a⟩ ⟨b⟩
    change Φ.objCurl (⟨a⟩ ⊗ ⟨b⟩) ≫ (Obj.monoidalDagger F₁).adjoint (Φ.objCurl (⟨a⟩ ⊗ ⟨b⟩)) = 𝟙 _
    rw [bal]
    exact Tensor.Symmetry.balanced_unitary (Obj.monoidalDagger F₁) Φ.obj_braiding_unitary
      (TypedFamily.objCurl_unitary letter a) (TypedFamily.objCurl_unitary letter b)

/-- **The curl of every range is unitary** when the curl of the strand letter is. -/
theorem TypedFamily.rangeCurl_unitary (letter : Φ.LetterCurlUnitary) (X : Φ.Ranges) :
    Evaluation.Symmetric.CodeOpeningData.rangeCurl X ≫
      Φ.rangeDagger.adjoint (Evaluation.Symmetric.CodeOpeningData.rangeCurl X) = 𝟙 X := by
  apply DaggerKaroubi.underlying_injective (Obj.complexDagger F₁)
  let _ := Φ.rigidObj
  let _ := Φ.braidedObj
  have key : (Evaluation.Symmetric.CodeOpeningData.rangeCurl X).hom.f = X.obj.p ≫ Φ.objCurl X.obj.X :=
    Tensor.Symmetry.projectionCurl_hom_f (Obj.monoidalDagger F₁) Φ.range_dual X
  have self : (Obj.monoidalDagger F₁).adjoint X.obj.p = X.obj.p := X.property
  change (Evaluation.Symmetric.CodeOpeningData.rangeCurl X).hom.f ≫
      (Obj.monoidalDagger F₁).adjoint (Evaluation.Symmetric.CodeOpeningData.rangeCurl X).hom.f =
    X.obj.p
  rw [key]
  exact Tensor.Symmetry.compression_unitary (Obj.monoidalDagger F₁) X.obj.p (Φ.objCurl X.obj.X) self
    X.obj.idem (TypedFamily.objCurl_unitary Φ letter X.obj.X.word)

end SymPlGH.Decision.Spaces

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.leftRigid IdempotentCompletion.rightRigid
attribute [local instance] paletteProjectionMonoidal

local notation "inc" => inclusion (centralImage K.J) K.fib

variable (letter : Φ.LetterCurlUnitary)

include letter in
/-- **The curl of a unit component is unitary** when the curl of the strand letter is. -/
theorem componentCurl_unitary (X : K.Component χ) :
    componentCurl χ X ≫ (K.componentDagger χ).adjoint (componentCurl χ X) = 𝟙 X := by
  have cX := componentCurl_obj χ X.as
  have adj : (K.componentDagger χ).adjoint ((toComponent χ).map ((inc).map (rangeCurl X.as))) =
      (toComponent χ).map ((inc).map (Φ.rangeDagger.adjoint (rangeCurl X.as))) :=
    (componentDagger'_map χ _).trans
      (congrArg (toComponent χ).map (K.daggerFibre.daggerOpened_source (rangeCurl X.as)))
  have u := congrArg (fun f => (toComponent χ).map ((inc).map f)) (Φ.rangeCurl_unitary letter X.as)
  have m := (congrArg (toComponent χ).map
    ((inc).map_comp (rangeCurl X.as) (Φ.rangeDagger.adjoint (rangeCurl X.as)))).trans
      ((toComponent χ).map_comp _ _)
  refine (congrArg₂ (· ≫ ·) cX (congrArg (K.componentDagger χ).adjoint cX)).trans ?_
  refine (congrArg (_ ≫ ·) adj).trans (m.symm.trans (u.trans ?_))
  exact (congrArg (toComponent χ).map ((inc).map_id _)).trans ((toComponent χ).map_id _)

variable (sectorCurl : K.SectorCurl)
  (rows : ∀ X : K.Component χ, (K.componentDagger χ).toComplexDagger.RowState X)
  (fin : ∀ X Y : K.Component χ, FiniteDimensional ℂ (X ⟶ Y)) (G : K.OpenedGrades χ)

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

include letter in
/-- **The curl twist of the palette is unitary** when the curl of the strand letter is. -/
theorem OpenedGrades.paletteCurl_unitary (X : UnitPalette χ) :
    letI := paletteLeftRigid rows fin
    haveI := palette_isIdempotentComplete rows fin
    (G.paletteCurlBalanced χ sectorCurl rows fin).twist.app X ≫
      paletteDagger.adjoint ((G.paletteCurlBalanced χ sectorCurl rows fin).twist.app X) = 𝟙 X := by
  apply DaggerKaroubi.underlying_injective (K.componentDagger χ).toComplexDagger
  have self : (K.componentDagger χ).adjoint X.obj.p = X.obj.p := X.property
  change (X.obj.p ≫ componentCurl χ X.obj.X) ≫
      (K.componentDagger χ).adjoint (X.obj.p ≫ componentCurl χ X.obj.X) = X.obj.p
  exact Tensor.Symmetry.compression_unitary (K.componentDagger χ) X.obj.p (componentCurl χ X.obj.X)
    self X.obj.idem (componentCurl_unitary χ letter X.obj.X)

/-- The braiding of the palette is unitary. -/
theorem palette_braiding_unitary (X Y : UnitPalette χ) :
    paletteDagger.adjoint (β_ X Y).hom = (β_ X Y).inv :=
  Fibres.range_braided_unitary (K.componentDagger χ)
    (fun A B => component_braiding_unitary χ A.as B.as) X Y

include letter in
/-- **The curl twist squares to the identity on grade one** when the curl of the strand letter is
unitary. -/
theorem OpenedGrades.paletteCurl_sq (X : UnitPalette χ) (hX : G.paletteGrades.Homogeneous X 1) :
    letI := paletteLeftRigid rows fin
    haveI := palette_isIdempotentComplete rows fin
    (G.paletteCurlBalanced χ sectorCurl rows fin).twist.app X ≫
      (G.paletteCurlBalanced χ sectorCurl rows fin).twist.app X = 𝟙 X := by
  let _ := paletteLeftRigid rows fin
  have _ := palette_isIdempotentComplete rows fin
  have involutive : (β_ X X).hom ≫ (β_ X X).hom = 𝟙 _ := by
    rw [GradeProjectors.scalar_monodromy_of_sum _ G.z G.palette_monodromy hX hX, G.z_one_left,
      one_smul]
  have self : paletteDagger.adjoint ((G.paletteCurlBalanced χ sectorCurl rows fin).twist.app X) =
      (G.paletteCurlBalanced χ sectorCurl rows fin).twist.app X := by
    let _ := paletteMateRigid χ sectorCurl
    rw [G.palette_canonical χ sectorCurl rows fin X]
    exact Tensor.Symmetry.rightTensorCurl_selfAdjoint paletteDagger _
      (palette_braiding_unitary χ X X) involutive
  exact Tensor.Symmetry.sq_of_unitary_selfAdjoint paletteDagger _ self
    (G.paletteCurl_unitary χ letter sectorCurl rows fin X)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
