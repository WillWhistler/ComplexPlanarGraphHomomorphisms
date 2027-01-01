module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDuals
public import SymPlGH.Decision.Spaces.Pair.StrandRange

/-!
# The detector ranges in the square of their chain (Section 44)

See Section 44. For a lift on the square `P P` of the probe of its chain, its inclusion, read on
`P ⊗ P`, is an isometry of the self-adjoint ranges of `Tc` from the detector range into the square of
the chain (`liftι`, `liftι_iso`): the field `ι`, `iso` of the detector data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory

variable {E : Type*} [Category E] [MonoidalCategory E] [Preadditive E] [Linear ℂ E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] {e : SymPlGH.MonoidalDagger E}

/-- Every detector is natural for transports along equalities of objects. -/
theorem natural_eqToHom (Y : DetectorPassage e) {A B : E} (h : A = B) : Y.Natural (eqToHom h) := by
  subst h; exact natural_id _

end SymPlGH.Decision.Spaces.Pair.DetectorPassage

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.DetectorPassage SymPlGH.MatrixEnvelope
  SymPlGH.Decision.Compile.Bal CategoryTheory.Idempotents SymPlGH.IdempotentCompletion
  SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry SymPlGH.ComplexDagger

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm real X)
  (hn : ∀ x, (X x).n = 2)

local notation "E" => Mat_.embedding (AWords (lobj X))

/-- The square `P ⊗ (P ⊗ 𝟙)` of a probe read as `P ⊗ P`. -/
def squareRead (b : Pk) : pwW X b 2 ⟶ plW X b ⊗ plW X b := plW X b ◁ (ρ_ (plW X b)).hom

/-- The square reading is an isometry. -/
theorem squareRead_iso (b : Pk) :
    squareRead X b ≫ (AWords.dagger d (lobj X)).adjoint (squareRead X b) = 𝟙 _ := by
  ext
  change ((S b).probe.obj ◁ (ρ_ (S b).probe.obj).hom) ≫
    d.adjoint ((S b).probe.obj ◁ (ρ_ (S b).probe.obj).hom) = 𝟙 _
  rw [d.adjoint_whiskerLeft, d.adjoint_rightUnitor, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id]

/-- The inclusion of a lift on the square of its probe, as a map of words into `P ⊗ P`. -/
def liftSquare (x : Ξ) : xW X x ⟶ plW X (side x) ⊗ plW X (side x) :=
  liftIncl X x ≫ eqToHom (congrArg (pwW X (side x)) (hn x)) ≫ squareRead X (side x)

/-- The lift square inclusion is an isometry. -/
theorem liftSquare_iso (x : Ξ) :
    liftSquare X hn x ≫ (AWords.dagger d (lobj X)).adjoint (liftSquare X hn x) = 𝟙 _ := by
  unfold liftSquare
  simp only [(AWords.dagger d (lobj X)).adjoint_comp, Category.assoc]
  rw [← Category.assoc (squareRead X _), squareRead_iso, Category.id_comp]
  have he : eqToHom (congrArg (pwW X (side x)) (hn x)) ≫
      (AWords.dagger d (lobj X)).adjoint (eqToHom (congrArg (pwW X (side x)) (hn x))) = 𝟙 _ := by
    generalize congrArg (pwW X (side x)) (hn x) = h
    revert h
    generalize pwW X (side x) 2 = B
    rintro rfl
    rw [eqToHom_refl, (AWords.dagger d (lobj X)).adjoint_id, Category.id_comp]
  rw [← Category.assoc (eqToHom _), he, Category.id_comp, liftIncl_iso]

/-- The inclusion of a lift into the square of its chain, in the ambient. -/
def liftSquareAmb (x : Ξ) : (E).obj (xW X x) ⟶ (E).obj (plW X (side x)) ⊗ (E).obj (plW X (side x)) :=
  (E).map (liftSquare X hn x) ≫ (embeddingTensorIso (plW X (side x)) (plW X (side x))).inv

include hru fix hut law in
/-- The lift detectors are natural for the ambient lift square. -/
theorem liftSquareAmb_natural (x y : Ξ) :
    (liftXs real ru X hru fix hut law y).Natural (liftSquareAmb X hn x) :=
  natural_comp (aAmbient_natural _ _ (natural_comp (liftIncl_natural real ru X hru fix hut law x y)
      (natural_comp (natural_eqToHom _ _) (natural_whiskerLeft _ (natural_rightUnitor _)))))
    ((tensorSplitNat real ru X hru fix hut law (plW X (side x)) (plW X (side x))).2 y)

/-- The ambient lift square is an isometry. -/
theorem liftSquareAmb_iso (x : Ξ) :
    liftSquareAmb X hn x ≫ (aAmbientDagger d (lobj X)).adjoint (liftSquareAmb X hn x) = 𝟙 _ := by
  have e2 : (aAmbientDagger d (lobj X)).adjoint (embeddingTensorIso (plW X (side x)) (plW X (side x))).inv =
      (embeddingTensorIso (plW X (side x)) (plW X (side x))).hom := by
    rw [← embeddingTensorIso_adjoint, (aAmbientDagger d (lobj X)).adjoint_adjoint]
  unfold liftSquareAmb
  rw [(aAmbientDagger d (lobj X)).adjoint_comp, e2, Category.assoc, Iso.inv_hom_id_assoc,
    embedding_iso X _ (liftSquare_iso X hn x)]

/-- **The detector range in the square of its chain** (Section 44): the field `ι` of the detector data. -/
def liftι (x : Ξ) : (liftDetectorRanges real ru X hru fix hut law symm).letter x ⟶
    incl (tcDagger (liftXs real ru X hru fix hut law) (liftGens real ru X hru fix hut law))
        (liftChainTc real ru X hru fix hut law x).obj ⊗
      incl (tcDagger (liftXs real ru X hru fix hut law) (liftGens real ru X hru fix hut law))
        (liftChainTc real ru X hru fix hut law x).obj :=
  let Eh : (liftDetectorRanges real ru X hru fix hut law symm).tcObjOf x ⟶
      (liftChainTc real ru X hru fix hut law x).obj ⊗ (liftChainTc real ru X hru fix hut law x).obj :=
    ObjectProperty.homMk ⟨liftSquareAmb X hn x, liftSquareAmb_natural real ru X hru fix hut law hn x⟩
  ObjectProperty.homMk ⟨(liftDetectorRanges real ru X hru fix hut law symm).tcProj x ≫ Eh, by
    change (liftDetectorRanges real ru X hru fix hut law symm).tcProj x ≫
      ((liftDetectorRanges real ru X hru fix hut law symm).tcProj x ≫ Eh) ≫ (𝟙 _ ⊗ₘ 𝟙 _) =
        (liftDetectorRanges real ru X hru fix hut law symm).tcProj x ≫ Eh
    rw [id_tensorHom_id, Category.comp_id, ← Category.assoc,
      (liftDetectorRanges real ru X hru fix hut law symm).tcProj_idem]⟩

/-- The inclusion of a lift detector range into the square of its chain is an isometry. -/
theorem liftι_iso (x : Ξ) :
    liftι real ru X hru fix hut law symm hn x ≫
      (DaggerKaroubi.monoidalDagger (tcDagger (liftXs real ru X hru fix hut law)
        (liftGens real ru X hru fix hut law))).adjoint (liftι real ru X hru fix hut law symm hn x) = 𝟙 _ := by
  apply tcRange_hom_ext
  change (𝟙 _ ≫ liftSquareAmb X hn x) ≫ (aAmbientDagger d (lobj X)).adjoint (𝟙 _ ≫ liftSquareAmb X hn x) =
    𝟙 _
  rw [Category.id_comp, liftSquareAmb_iso]

end SymPlGH.Evaluation.Odd.Detectors.Alpha
