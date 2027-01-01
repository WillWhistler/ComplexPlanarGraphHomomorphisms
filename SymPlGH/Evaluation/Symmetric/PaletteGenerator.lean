module

public import SymPlGH.Evaluation.Symmetric.PaletteSymmetryInput
public import SymPlGH.Evaluation.Symmetric.GradeAssembly
public import SymPlGH.Tensor.Symmetry.GradeOnePowers
public import SymPlGH.Tensor.Symmetry.ParityPowers
public import SymPlGH.Core.TensorPowConcat

@[expose] public section

attribute [local simp] Function.swap

/-!
# A generator of the even palette of a unit component

See Section 17. The even part of the palette of a unit component has a
generator `V0` into whose powers every scalar-simple even object maps nontrivially
(`OpenedGrades.palette_exists_simpleRetracts`). With it, the symmetry inputs of the palette hold
with the unitary coordinates of its even fibre and no further hypothesis on generation
(`OpenedGrades.palette_evenUnitaryCoordinates_of_letter`).

The generator is `V0 = (W ⊗ W)^+`, where `W` is the grade-one summand of two strands:
* every palette object is a retract of a word, and a word is a power of the strand, so every
  nonzero palette object has a nonzero arrow into a power of the strand
  (`palette_exists_ne_zero_strandPow`);
* COPY with `s · COPY†` splits each grade block `V_(ab)` into `V_a ⊗ V_b` (the coisometries of
  Lemma 17.15) and the native cup gives a split arrow `𝟙 → W` (the closure `d > 0`), so a grade-one
  object with a nonzero arrow into a power of the strand has one into a power of `W`
  (`Tensor.Symmetry.exists_ne_zero_gradeOnePower`);
* the twist squares to the identity on grade one, so an even object with a nonzero arrow into a
  power of `W` has one into a power of `V0` (`Tensor.Symmetry.exists_even_ne_zero_power`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
  SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.leftRigid IdempotentCompletion.rightRigid
attribute [local instance] paletteProjectionMonoidal

/-- A component object as an object of the palette, with the identity projection. -/
def paletteFull (X : K.Component χ) : UnitPalette χ :=
  ⟨(toKaroubi _).obj X, (K.componentDagger χ).adjoint_id X⟩

/-- A palette arrow from an arrow of the component compatible with the two projections. -/
def paletteHom {P Q : UnitPalette χ} (f : P.obj.X ⟶ Q.obj.X)
    (h : P.obj.p ≫ f ≫ Q.obj.p = f) : P ⟶ Q :=
  ObjectProperty.homMk ⟨f, h⟩

/-- The projection of the tensor product of two full palette objects is the identity. -/
theorem palette_full_tensor_p (X Y : K.Component χ) :
    (paletteFull χ X ⊗ paletteFull χ Y).obj.p = 𝟙 (X ⊗ Y) :=
  id_tensorHom_id X Y

/-- The strand as an object of the palette. -/
abbrev paletteStrand : UnitPalette χ := paletteFull χ ((toComponent χ).obj K.openedStrand)

/-- The number of strands of a word. -/
def wordStrands : Word Unit → ℕ
  | .empty => 0
  | .letter () => 1
  | .tensor A B => wordStrands A + wordStrands B

/-- A word of the component, read in the palette, is a retract of a power of the strand. -/
theorem split_wordPow : ∀ w : Word Unit,
    ∃ e : paletteFull χ (wQ K χ w) ⟶ SymPlGH.tensorPow (UnitPalette χ) (paletteStrand χ) (wordStrands w),
      SplitArrow e
  | .empty => ⟨𝟙 _, SplitArrow.id _⟩
  | .letter () => ⟨(λ_ (paletteStrand χ)).inv, SplitArrow.ofIsoInv _⟩
  | .tensor A B => by
    obtain ⟨eA, hA⟩ := split_wordPow A
    obtain ⟨eB, hB⟩ := split_wordPow B
    let s : paletteFull χ (wQ K χ (.tensor A B)) ⟶ paletteFull χ (wQ K χ A) ⊗ paletteFull χ (wQ K χ B) :=
      paletteHom χ (𝟙 _) (by
        rw [palette_full_tensor_p]
        exact (Category.id_comp _).trans (Category.id_comp _))
    let t : paletteFull χ (wQ K χ A) ⊗ paletteFull χ (wQ K χ B) ⟶ paletteFull χ (wQ K χ (.tensor A B)) :=
      paletteHom χ (𝟙 _) (by
        rw [palette_full_tensor_p]
        exact (Category.id_comp _).trans (Category.id_comp _))
    have hs : SplitArrow s := ⟨t, ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (by
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _))⟩
    exact ⟨s ≫ (eA ⊗ₘ eB) ≫ (tensorPowConcat (paletteStrand χ) _ _).hom,
      hs.comp ((hA.tensorHom hB).comp (SplitArrow.ofIso _))⟩

/-- **Every nonzero palette object has a nonzero arrow into a power of the strand.** -/
theorem palette_exists_ne_zero_strandPow (Y : UnitPalette χ) (hY : 𝟙 Y ≠ 0) :
    ∃ (n : ℕ) (f : Y ⟶ SymPlGH.tensorPow (UnitPalette χ) (paletteStrand χ) n), f ≠ 0 := by
  let R : Φ.Ranges := Y.obj.X.as
  let a : Y ⟶ paletteFull χ Y.obj.X := paletteHom χ Y.obj.p (by
    change Y.obj.p ≫ Y.obj.p ≫ 𝟙 _ = Y.obj.p
    rw [Category.comp_id, Y.obj.idem])
  have ha : SplitArrow a := ⟨paletteHom χ Y.obj.p (by
    change 𝟙 _ ≫ Y.obj.p ≫ Y.obj.p = Y.obj.p
    rw [Category.id_comp, Y.obj.idem]), ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ Y.obj.idem)⟩
  let b : paletteFull χ Y.obj.X ⟶ paletteFull χ (wQ K χ R.obj.X.word) :=
    ObjectProperty.homMk ((toKaroubi _).map (K.inComponent χ (toWord Φ R)))
  have hb : SplitArrow b := by
    refine ⟨ObjectProperty.homMk ((toKaroubi _).map (K.inComponent χ (fromWord Φ R))), ?_⟩
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change K.inComponent χ (toWord Φ R) ≫ K.inComponent χ (fromWord Φ R) = 𝟙 _
    rw [OpenedGrades.inComponent_comp, toWord_fromWord, OpenedGrades.inComponent_id]
  obtain ⟨e, he⟩ := split_wordPow χ R.obj.X.word
  refine ⟨_, 𝟙 Y ≫ a ≫ b ≫ e, SplitArrow.comp_ne_zero hY (ha.comp (hb.comp he))⟩


variable (G : K.OpenedGrades χ)

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

namespace OpenedGrades

/-- COPY of the strand in the palette. -/
def paletteCopy : paletteStrand χ ⟶ paletteStrand χ ⊗ paletteStrand χ :=
  paletteHom χ (K.inComponent χ (strandCopy Φ G.copy_mem)) (by
    rw [palette_full_tensor_p]
    exact (Category.id_comp _).trans (Category.comp_id _))

/-- `s · COPY†` of the strand in the palette, for `s` the number of grades. -/
def paletteCopyAdj : paletteStrand χ ⊗ paletteStrand χ ⟶ paletteStrand χ :=
  paletteHom χ ((Fintype.card G.Γ : ℂ) •
    (K.componentDagger χ).adjoint (K.inComponent χ (strandCopy Φ G.copy_mem))) (by
    rw [palette_full_tensor_p]
    exact (Category.id_comp _).trans (Category.comp_id _))

/-- **The coisometries of Lemma 17.15 in the palette**: `COPY ≫ (P_a ⊗ P_b) ≫ s · COPY† = P_(ab)`
on the strand. -/
theorem palette_copy (a b : G.Γ) :
    G.paletteCopy χ ≫ ((G.paletteGrades.projection a).app (paletteStrand χ) ⊗ₘ
      (G.paletteGrades.projection b).app (paletteStrand χ)) ≫ G.paletteCopyAdj χ =
      (G.paletteGrades.projection (a * b)).app (paletteStrand χ) := by
  apply DaggerKaroubi.underlying_injective
  let V := (toComponent χ).obj K.openedStrand
  let c : V ⟶ V ⊗ V := K.inComponent χ (strandCopy Φ G.copy_mem)
  let Pa : V ⟶ V := (G.grades.projection a).app V
  let Pb : V ⟶ V := (G.grades.projection b).app V
  change c ≫ ((𝟙 V ≫ Pa) ⊗ₘ (𝟙 V ≫ Pb)) ≫ ((Fintype.card G.Γ : ℂ) • (K.componentDagger χ).adjoint c) =
    𝟙 V ≫ (G.grades.projection (a * b)).app V
  have h := G.coisometry a b
  have adj : (K.componentDagger χ).adjoint ((Pa ⊗ₘ Pb) ≫ (K.componentDagger χ).adjoint c) =
      c ≫ (Pa ⊗ₘ Pb) := by
    rw [(K.componentDagger χ).adjoint_comp, (K.componentDagger χ).adjoint_adjoint,
      DaggerKaroubi.adjoint_tensor, G.grade_adjoint (componentRows χ) a V,
      G.grade_adjoint (componentRows χ) b V]
  change (Fintype.card G.Γ : ℂ) • ((K.componentDagger χ).adjoint ((Pa ⊗ₘ Pb) ≫
    (K.componentDagger χ).adjoint c) ≫ ((Pa ⊗ₘ Pb) ≫ (K.componentDagger χ).adjoint c)) =
      (G.grades.projection (a * b)).app V at h
  have idem : (Pa ⊗ₘ Pb) ≫ (Pa ⊗ₘ Pb) = Pa ⊗ₘ Pb := by
    rw [tensorHom_comp_tensorHom, G.grades.idempotent, G.grades.idempotent]
  rw [adj, Category.assoc, ← Category.assoc (Pa ⊗ₘ Pb), idem] at h
  rw [Category.id_comp, Category.id_comp, Category.id_comp, Linear.comp_smul, Linear.comp_smul,
    ← h]

/-- The native cup on grade one in the palette. -/
def paletteCup : 𝟙_ (UnitPalette χ) ⟶ paletteStrand χ ⊗ paletteStrand χ :=
  paletteHom χ (K.inComponent χ (strandCup Φ) ≫
    ((G.grades.projection 1).app ((toComponent χ).obj K.openedStrand) ▷
      (toComponent χ).obj K.openedStrand)) (by
    rw [palette_full_tensor_p]
    exact (Category.id_comp _).trans (Category.comp_id _))

/-- The left inverse of the cup, by the closure `d`. -/
def paletteCap : paletteStrand χ ⊗ paletteStrand χ ⟶ 𝟙_ (UnitPalette χ) :=
  paletteHom χ (((G.d : ℂ)⁻¹) • (K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ))) (by
    rw [palette_full_tensor_p]
    exact (Category.id_comp _).trans (Category.comp_id _))

/-- The palette cup followed by the palette cap is the identity of the unit. -/
theorem paletteCup_cap : G.paletteCup χ ≫ G.paletteCap χ = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  change (K.inComponent χ (strandCup Φ) ≫
    ((G.grades.projection 1).app ((toComponent χ).obj K.openedStrand) ▷
      (toComponent χ).obj K.openedStrand)) ≫
      (((G.d : ℂ)⁻¹) • (K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ))) = 𝟙 _
  rw [Linear.comp_smul, Category.assoc, G.closure 1, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr G.d_pos.ne'), one_smul]

end OpenedGrades

variable (letter : Φ.LetterCurlUnitary) (sectorCurl : K.SectorCurl)
  (fin : ∀ X Y : K.Component χ, FiniteDimensional ℂ (X ⟶ Y))

include letter in
/-- **A generator of the even palette** (for Lemma 17.16): an even object
`V0` into a power of which every scalar-simple even object has a nonzero arrow. It is the plus
part of `W ⊗ W`, for `W` the grade-one summand of two strands. -/
theorem OpenedGrades.palette_exists_simpleRetracts :
    letI := paletteMateLeftRigid χ sectorCurl
    haveI := palette_isIdempotentComplete (componentRows χ) fin
    ∃ V0 : G.paletteGrades.Even (G.paletteMateBalanced χ sectorCurl (componentRows χ) fin),
      SimpleRetracts V0 := by
  let _ := paletteMateLeftRigid χ sectorCurl
  have _ := palette_isIdempotentComplete (componentRows χ) fin
  obtain ⟨W, hW, ⟨u, hu⟩, hA⟩ := exists_ne_zero_gradeOnePower G.paletteGrades
    (G.paletteCopy χ) (G.paletteCopyAdj χ) (G.palette_copy χ) (G.paletteCup χ) (G.paletteCap χ)
    (G.paletteCup_cap χ)
  obtain ⟨V0, hB⟩ := exists_even_ne_zero_power G.paletteGrades
    (G.paletteMateBalanced χ sectorCurl (componentRows χ) fin)
    (G.paletteMate_sq χ sectorCurl (componentRows χ) fin letter) hW u hu
  refine ⟨V0, fun Y hY => ?_⟩
  have live : 𝟙 Y.obj ≠ 0 := fun z => hY.id_ne_zero (ObjectProperty.hom_ext _ z)
  obtain ⟨n, f, hf⟩ := palette_exists_ne_zero_strandPow χ Y.obj live
  obtain ⟨m, g, hg⟩ := hA Y.property.1 n f hf
  exact hB Y m g hg

include letter in
/-- **The symmetry inputs of the palette with the unitary coordinates of its even fibre**
(for Lemma 17.16), with the generator of
`OpenedGrades.palette_exists_simpleRetracts`. -/
theorem OpenedGrades.palette_evenUnitaryCoordinates_of_letter :
    letI := paletteMateLeftRigid χ sectorCurl
    haveI := palette_isIdempotentComplete (componentRows χ) fin
    letI := paletteMateRigid χ sectorCurl
    EvenUnitaryCoordinates G.paletteGrades
      (G.paletteMateBalanced χ sectorCurl (componentRows χ) fin) G.palette_monodromy
      paletteDagger := by
  let _ := paletteMateLeftRigid χ sectorCurl
  have _ := palette_isIdempotentComplete (componentRows χ) fin
  let _ := paletteMateRigid χ sectorCurl
  obtain ⟨V0, gen⟩ := G.palette_exists_simpleRetracts χ letter sectorCurl fin
  exact G.palette_evenUnitaryCoordinates χ letter sectorCurl fin V0 gen

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
