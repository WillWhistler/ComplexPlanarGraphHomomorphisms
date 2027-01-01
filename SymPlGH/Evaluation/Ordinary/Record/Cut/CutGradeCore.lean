module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeLaws

/-!
# The grade fields of the inputs of the records assembly at the cut

Lemma 17.27 (on `A` the physical grade is used; at a fixed fibre label the projectors are `P_g, L_i, R_j`;
they commute because the neutral actions preserve grades and commute with each other, and their product is the
identity on the indicated corner and zero elsewhere; a tag specifies a full opened point and is pinned in the
fibre, and a pin need not be a map of the original palette; a split or cup at `g` with two outputs requires
`g = g₂g₁`), Lemma 17.19 (the tags `P_g L_i R_j`).

Let the tags of `A` in the regular fibre of the palette of the assembly at the cut be the fibres of endomorphisms `tA`
of the strand read in the range of `A` (`strandConj`), whose sums at a grade are endomorphisms `gr` of the grade.

* When the reading of the coupon map of the copy is a multiple of the adjoint product of the strand, and the adjoint
  product sends the grade `g` only into grades `g₁, g₂` with `g = g₂ g₁`, the grade readers of the fibre obey the grade
  law of the copy (`cutCore_hGRcopy`); when the readings of the counit and the root are multiples of the adjoint unit
  and of the unit, which lies in the unit grade, they obey the laws of the counit and the root (`cutCore_hGRcounit`,
  `cutCore_hGRroot`).
* When each tag is the reader of its grade followed by the left and the right multiplications by the block units of
  its two blocks, and the readers commute with the multiplications by the matrix-unit states, the tags factor through
  the matrix units of the cut (`cutCore_hTagBlk`) and the grade readers commute with them (`cutCore_hGRm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open scoped Matrix

universe u v

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

section Comp

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab)

/-- The fibre of a composite of three morphisms is the product of their fibres in the reversed order. -/
theorem fibreMor_comp₃ {X Y Z W : Word L} (u₁ : Rd.w X ⟶ Rd.w Y) (u₂ : Rd.w Y ⟶ Rd.w Z) (u₃ : Rd.w Z ⟶ Rd.w W)
    (a c : Lab) :
    Rd.fibreMor Pl (u₁ ≫ u₂ ≫ u₃) a c = Rd.fibreMor Pl u₃ a c * Rd.fibreMor Pl u₂ a c * Rd.fibreMor Pl u₁ a c := by
  rw [Rd.fibreMor_comp, Rd.fibreMor_comp]

/-- The fibre of a composite of four morphisms is the product of their fibres in the reversed order. -/
theorem fibreMor_comp₄ {X Y Z W V : Word L} (u₁ : Rd.w X ⟶ Rd.w Y) (u₂ : Rd.w Y ⟶ Rd.w Z) (u₃ : Rd.w Z ⟶ Rd.w W)
    (u₄ : Rd.w W ⟶ Rd.w V) (a c : Lab) :
    Rd.fibreMor Pl (u₁ ≫ u₂ ≫ u₃ ≫ u₄) a c =
      Rd.fibreMor Pl u₄ a c * Rd.fibreMor Pl u₃ a c * Rd.fibreMor Pl u₂ a c * Rd.fibreMor Pl u₁ a c := by
  rw [Rd.fibreMor_comp, Rd.fibreMor_comp, Rd.fibreMor_comp]

/-- A composite through the readings of the words of the copy vanishes when its core does. -/
theorem conj_copy_eq_zero {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] {X Y A : C} (W₁ : X ≅ A) (W₂ : Y ≅ A ⊗ A) (sg sg₁ sg₂ : A ⟶ A) (m : A ⟶ A ⊗ A) (s : ℂ)
    (h : sg ≫ m ≫ (sg₁ ⊗ₘ sg₂) = 0) :
    (W₁.hom ≫ sg ≫ W₁.inv) ≫ (s • (W₁.hom ≫ m ≫ W₂.inv)) ≫ (W₂.hom ≫ (𝟙 _ ⊗ₘ sg₂) ≫ W₂.inv) ≫
      (W₂.hom ≫ (sg₁ ⊗ₘ 𝟙 _) ≫ W₂.inv) = 0 := by
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  rw [reassoc_of% h, Limits.zero_comp, Limits.comp_zero, smul_zero]

/-- A composite through the readings of the words of the counit vanishes when its core does. -/
theorem conj_counit_eq_zero {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {X Y A U : C} (W₁ : X ≅ A)
    (Z : Y ≅ U) (sg : A ⟶ A) (m : A ⟶ U) (s : ℂ) (h : sg ≫ m = 0) :
    (W₁.hom ≫ sg ≫ W₁.inv) ≫ (s • (W₁.hom ≫ m ≫ Z.inv)) = 0 := by
  simp only [Linear.comp_smul, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, Limits.zero_comp, Limits.comp_zero, smul_zero]

/-- A composite through the readings of the words of the root vanishes when its core does. -/
theorem conj_root_eq_zero {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {X Y A U : C} (Z : X ≅ U)
    (W₁ : Y ≅ A) (sg : A ⟶ A) (m : U ⟶ A) (s : ℂ) (h : m ≫ sg = 0) :
    (s • (Z.hom ≫ m ≫ W₁.inv)) ≫ (W₁.hom ≫ sg ≫ W₁.inv) = 0 := by
  simp only [Linear.smul_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, Limits.zero_comp, Limits.comp_zero, smul_zero]

end Comp

namespace Ribbon

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Odd.Record LabelProp CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette mulReadA unitReadA lmulA rmulA RoleParity)
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)}
  (Pp : PlainPalette ((cutReadingB pd R).regularFibre Pl) line neutral evenSort reader)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl]
  {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (((cutReadingB pd R).regularFibre Pl).Idx (.letter y) a b)
    (((cutReadingB pd R).regularFibre Pl).Idx (.letter y) a b) ℂ)
  (grOf : ∀ y, Gy y → Gl)
  (tA : Gy (cutL .even) → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  (gr : Gl → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  (hT1 : ∀ g a b, Tf (cutL .even) g a b = (cutReadingB pd R).fibreMor Pl (strandConj pd R (tA g)) a b)
  (hT2 : ∀ h, ∑ g ∈ Finset.univ.filter (fun g => grOf (cutL .even) g = h), tA g = gr h)

include hT1 hT2 in
/-- **The grade readers of `A` in the fibre are the fibres of the grade endomorphisms read in the range of `A`.** -/
theorem tagGradeSum_strandConj (h : Gl) (a b : Lab) :
    tagGradeSum Tf grOf (cutL .even) h a b = (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr h)) a b := by
  rw [tagGradeSum_fibreMor (cutReadingB pd R) Pl Tf grOf (cutL .even) (fun g => strandConj pd R (tA g)) hT1 h a b,
    strandConjAt_sum, hT2]

include hT1 hT2 in
/-- **The copy adds the grades of its outputs** (Lemma 17.27: a split at `g` with two outputs requires `g = g₂ g₁`): the
field `hGRcopy` of the inputs of the records assembly at the cut. -/
theorem cutCore_hGRcopy
    (hmul : ∀ g g₁ g₂ : Gl, g ≠ g₂ * g₁ →
      gr g ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA _ _ R) ≫ (gr g₁ ⊗ₘ gr g₂) = 0)
    (hcopy : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .copy))), ∃ s : ℂ,
      (cutReadingB pd R).G ⟨gRZ T Rf pd.Z ((physRoles T Rf).coupon .copy) h, (gRZ_rRealB pd T Rf _ h).mem⟩ =
        s • ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_copy T Rf)).hom ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (mulCut pd R) ≫
            (wordTwo (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigOut_copy T Rf)).inv)) :
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .copy))) (g g₁ g₂ : Gl) (a c : Lab), g ≠ g₂ * g₁ →
      cutGrade T Rf Pp Tf grOf g₁ (cutSigOut T Rf .copy) 0 a c *
          cutGrade T Rf Pp Tf grOf g₂ (cutSigOut T Rf .copy) 1 a c *
          cutRoleF T Rf Pp .copy h a c * cutGrade T Rf Pp Tf grOf g (cutSigIn T Rf .copy) 0 a c = 0 := by
  intro extra Rf h g g₁ g₂ a c hg
  obtain ⟨s, hs⟩ := hcopy Rf h
  have hG := tagGradeSum_strandConj pd R Pl Tf grOf tA gr hT1 hT2
  have e0 : cutGrade T Rf Pp Tf grOf g₁ (cutSigOut T Rf .copy) 0 a c = (cutReadingB pd R).fibreMor Pl
      ((wordTwo (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigOut_copy T Rf)).hom ≫
        (strandConj pd R (gr g₁) ⊗ₘ 𝟙 _) ≫
          (wordTwo (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigOut_copy T Rf)).inv) a c :=
    shapeAt_wordTwo_fst (cutReadingB pd R) Pl Pp _ _ _ _ _ (cutSigOut_copy T Rf) _ (hG g₁) a c
  have e1 : cutGrade T Rf Pp Tf grOf g₂ (cutSigOut T Rf .copy) 1 a c = (cutReadingB pd R).fibreMor Pl
      ((wordTwo (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigOut_copy T Rf)).hom ≫
        (𝟙 _ ⊗ₘ strandConj pd R (gr g₂)) ≫
          (wordTwo (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigOut_copy T Rf)).inv) a c :=
    shapeAt_wordTwo_snd (cutReadingB pd R) Pl Pp _ _ _ _ _ (cutSigOut_copy T Rf) _ (hG g₂) a c
  have e2 : cutGrade T Rf Pp Tf grOf g (cutSigIn T Rf .copy) 0 a c = (cutReadingB pd R).fibreMor Pl
      ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_copy T Rf)).hom ≫
        strandConj pd R (gr g) ≫
          (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_copy T Rf)).inv) a c :=
    shapeAt_wordOne (cutReadingB pd R) Pl Pp _ _ _ _ (cutSigIn_copy T Rf) _ (hG g) a c
  have eF : cutRoleF T Rf Pp .copy h a c = (cutReadingB pd R).fibreMor Pl
      ((cutReadingB pd R).G ⟨gRZ T Rf pd.Z ((physRoles T Rf).coupon .copy) h, (gRZ_rRealB pd T Rf _ h).mem⟩) a c :=
    rfl
  rw [e0, e1, eF, e2, hs]
  have hz : ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_copy T Rf)).hom ≫
        strandConj pd R (gr g) ≫
          (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_copy T Rf)).inv) ≫
      (s • ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_copy T Rf)).hom ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (mulCut pd R) ≫
            (wordTwo (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigOut_copy T Rf)).inv)) ≫
      ((wordTwo (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigOut_copy T Rf)).hom ≫
        (𝟙 _ ⊗ₘ strandConj pd R (gr g₂)) ≫
          (wordTwo (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigOut_copy T Rf)).inv) ≫
      ((wordTwo (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigOut_copy T Rf)).hom ≫
        (strandConj pd R (gr g₁) ⊗ₘ 𝟙 _) ≫
          (wordTwo (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ _ (cutSigOut_copy T Rf)).inv) = 0 := by
    exact conj_copy_eq_zero _ _ _ _ _ _ s (strandConj_copy pd R _ cutL_even_eq (gr g) (gr g₁) (gr g₂) (hmul g g₁ g₂ hg))
  exact (fibreMor_comp₄ (cutReadingB pd R) Pl _ _ _ _ a c).symm.trans
    ((congrArg (fun u => (cutReadingB pd R).fibreMor Pl u a c) hz).trans ((cutReadingB pd R).fibreMor_zero Pl _ _ a c))

include hT1 hT2 in
/-- **The counit sees only the unit grade** (Lemma 17.27): the field `hGRcounit` of the inputs of the records assembly
at the cut. -/
theorem cutCore_hGRcounit (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hunit : ∀ g : Gl, g ≠ 1 → unitReadA _ _ R ≫ gr g = 0)
    (hcounit : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .counit))), ∃ s : ℂ,
      (cutReadingB pd R).G ⟨gRZ T Rf pd.Z ((physRoles T Rf).coupon .counit) h, (gRZ_rRealB pd T Rf _ h).mem⟩ =
        s • ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_counit T Rf)).hom ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd R) ≫
            (wordZero (cutReadingB pd R) (someL (physLetterT T Rf)) _ (cutSigOut_counit T Rf)).inv)) :
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .counit))) (g : Gl) (a c : Lab), g ≠ 1 →
      cutRoleF T Rf Pp .counit h a c * cutGrade T Rf Pp Tf grOf g (cutSigIn T Rf .counit) 0 a c = 0 := by
  intro extra Rf h g a c hg
  obtain ⟨s, hs⟩ := hcounit Rf h
  have hG := tagGradeSum_strandConj pd R Pl Tf grOf tA gr hT1 hT2
  have e2 : cutGrade T Rf Pp Tf grOf g (cutSigIn T Rf .counit) 0 a c = (cutReadingB pd R).fibreMor Pl
      ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_counit T Rf)).hom ≫
        strandConj pd R (gr g) ≫
          (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_counit T Rf)).inv) a c :=
    shapeAt_wordOne (cutReadingB pd R) Pl Pp _ _ _ _ (cutSigIn_counit T Rf) _ (hG g) a c
  have eF : cutRoleF T Rf Pp .counit h a c = (cutReadingB pd R).fibreMor Pl
      ((cutReadingB pd R).G ⟨gRZ T Rf pd.Z ((physRoles T Rf).coupon .counit) h, (gRZ_rRealB pd T Rf _ h).mem⟩) a c :=
    rfl
  rw [eF, e2, hs]
  have hz : ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_counit T Rf)).hom ≫
        strandConj pd R (gr g) ≫
          (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_counit T Rf)).inv) ≫
      (s • ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_counit T Rf)).hom ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd R) ≫
            (wordZero (cutReadingB pd R) (someL (physLetterT T Rf)) _ (cutSigOut_counit T Rf)).inv)) = 0 := by
    exact conj_counit_eq_zero _ _ _ _ s (strandConj_counit pd R _ cutL_even_eq (gr g) (hadj g) (hunit g hg))
  exact ((cutReadingB pd R).fibreMor_comp Pl _ _ a c).symm.trans
    ((congrArg (fun u => (cutReadingB pd R).fibreMor Pl u a c) hz).trans ((cutReadingB pd R).fibreMor_zero Pl _ _ a c))

include hT1 hT2 in
/-- **The root sees only the unit grade** (Lemma 17.27): the field `hGRroot` of the inputs of the records assembly at
the cut. -/
theorem cutCore_hGRroot (hunit : ∀ g : Gl, g ≠ 1 → unitReadA _ _ R ≫ gr g = 0)
    (hroot : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .root))), ∃ s : ℂ,
      (cutReadingB pd R).G ⟨gRZ T Rf pd.Z ((physRoles T Rf).coupon .root) h, (gRZ_rRealB pd T Rf _ h).mem⟩ =
        s • ((wordZero (cutReadingB pd R) (someL (physLetterT T Rf)) _ (cutSigIn_root T Rf)).hom ≫ unitCut pd R ≫
          (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigOut_root T Rf)).inv)) :
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .root))) (g : Gl) (a c : Lab), g ≠ 1 →
      cutGrade T Rf Pp Tf grOf g (cutSigOut T Rf .root) 0 a c * cutRoleF T Rf Pp .root h a c = 0 := by
  intro extra Rf h g a c hg
  obtain ⟨s, hs⟩ := hroot Rf h
  have hG := tagGradeSum_strandConj pd R Pl Tf grOf tA gr hT1 hT2
  have e2 : cutGrade T Rf Pp Tf grOf g (cutSigOut T Rf .root) 0 a c = (cutReadingB pd R).fibreMor Pl
      ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigOut_root T Rf)).hom ≫
        strandConj pd R (gr g) ≫
          (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigOut_root T Rf)).inv) a c :=
    shapeAt_wordOne (cutReadingB pd R) Pl Pp _ _ _ _ (cutSigOut_root T Rf) _ (hG g) a c
  have eF : cutRoleF T Rf Pp .root h a c = (cutReadingB pd R).fibreMor Pl
      ((cutReadingB pd R).G ⟨gRZ T Rf pd.Z ((physRoles T Rf).coupon .root) h, (gRZ_rRealB pd T Rf _ h).mem⟩) a c :=
    rfl
  rw [eF, e2, hs]
  have hz : (s • ((wordZero (cutReadingB pd R) (someL (physLetterT T Rf)) _ (cutSigIn_root T Rf)).hom ≫
        unitCut pd R ≫ (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigOut_root T Rf)).inv)) ≫
      ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigOut_root T Rf)).hom ≫
        strandConj pd R (gr g) ≫
          (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigOut_root T Rf)).inv) = 0 := by
    exact conj_root_eq_zero _ _ _ _ s (unitCut_strandConj pd R _ cutL_even_eq (gr g) (hunit g hg))
  exact ((cutReadingB pd R).fibreMor_comp Pl _ _ a c).symm.trans
    ((congrArg (fun u => (cutReadingB pd R).fibreMor Pl u a c) hz).trans ((cutReadingB pd R).fibreMor_zero Pl _ _ a c))

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))

/-- The strand read in the range of the letter of `A` composes as the strand. -/
theorem strandConj_comp (u w : R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) :
    strandConj pd R u ≫ strandConj pd R w = strandConj pd R (u ≫ w) :=
  strandConjAt_comp pd R _ cutL_even_eq u w

/-- The strand read in the range of the letter of `A` is additive. -/
theorem strandConj_sum {κ : Type*} (s : Finset κ)
    (u : κ → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) :
    ∑ k ∈ s, strandConj pd R (u k) = strandConj pd R (∑ k ∈ s, u k) :=
  strandConjAt_sum pd R _ cutL_even_eq s u

/-- The left units of the cut on `A` are the left multiplications read in the range of `A`. -/
theorem cutUnitL_even (i : Blk) (p q' : Fin B) (a b : Lab) :
    cutUnitL pd R Pl f (cutL .even) i p q' a b =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (lmulA _ _ R (f i p q'))) a b := by
  unfold cutUnitL
  rw [cutLetterUnitL_at pd R _ cutL_even_eq]

/-- The right units of the cut on `A` are the right multiplications read in the range of `A`. -/
theorem cutUnitR_even (i : Blk) (p q' : Fin B) (a b : Lab) :
    cutUnitR pd R Pl f (cutL .even) i p q' a b =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (rmulA _ _ R (f i p q'))) a b := by
  unfold cutUnitR
  rw [cutLetterUnitR_at pd R _ cutL_even_eq]

variable (hcomm : ∀ (h : Gl) (i : Blk) (p q' : Fin B),
    gr h ≫ lmulA _ _ R (f i p q') = lmulA _ _ R (f i p q') ≫ gr h ∧
      gr h ≫ rmulA _ _ R (f i p q') = rmulA _ _ R (f i p q') ≫ gr h)

include hT1 hT2 hcomm in
/-- **The grade readers of `A` commute with the matrix units** (Lemma 17.27: the neutral actions preserve grades): the
field `hGRm` of the inputs of the records assembly at the cut. -/
theorem cutCore_hGRm : ∀ (g : Gl) (i : Blk) (p q' : Fin B) (b c : Lab),
    tagGradeSum Tf grOf (cutL .even) g b c * cutUnitL pd R Pl f (cutL .even) i p q' b c =
        cutUnitL pd R Pl f (cutL .even) i p q' b c * tagGradeSum Tf grOf (cutL .even) g b c ∧
      tagGradeSum Tf grOf (cutL .even) g b c * cutUnitR pd R Pl f (cutL .even) i p q' b c =
        cutUnitR pd R Pl f (cutL .even) i p q' b c * tagGradeSum Tf grOf (cutL .even) g b c := by
  intro g i p q' b c
  have hG := tagGradeSum_strandConj pd R Pl Tf grOf tA gr hT1 hT2 g b c
  have k1 : (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr g)) b c *
        (cutReadingB pd R).fibreMor Pl (strandConj pd R (lmulA _ _ R (f i p q'))) b c =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (lmulA _ _ R (f i p q'))) b c *
        (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr g)) b c := by
    rw [← (cutReadingB pd R).fibreMor_comp, ← (cutReadingB pd R).fibreMor_comp, strandConj_comp, strandConj_comp,
      (hcomm g i p q').1]
  have k2 : (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr g)) b c *
        (cutReadingB pd R).fibreMor Pl (strandConj pd R (rmulA _ _ R (f i p q'))) b c =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (rmulA _ _ R (f i p q'))) b c *
        (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr g)) b c := by
    rw [← (cutReadingB pd R).fibreMor_comp, ← (cutReadingB pd R).fibreMor_comp, strandConj_comp, strandConj_comp,
      (hcomm g i p q').2]
  rw [hG, cutUnitL_even, cutUnitR_even]
  exact ⟨k1, k2⟩

include hT1 hT2 hcomm in
/-- **The tags of `A` are the grade readers between the block units of their two blocks** (Lemma 17.19: the tags
`P_g L_i R_j`): the field `hTagBlk` of the inputs of the records assembly at the cut. -/
theorem cutCore_hTagBlk (blkOf : Gy (cutL .even) → Blk × Blk)
    (hT4 : ∀ g, tA g = gr (grOf _ g) ≫ lmulA _ _ R (∑ p, f (blkOf g).1 p p) ≫ rmulA _ _ R (∑ q', f (blkOf g).2 q' q')) :
    ∀ (g : Gy (cutL .even)) (b c : Lab), Tf (cutL .even) g b c =
      tagGradeSum Tf grOf (cutL .even) (grOf _ g) b c *
        (∑ p, cutUnitL pd R Pl f (cutL .even) (blkOf g).1 p p b c) *
          (∑ q', cutUnitR pd R Pl f (cutL .even) (blkOf g).2 q' q' b c) := by
  intro g b c
  have hL : ∀ i, ∑ p, cutUnitL pd R Pl f (cutL .even) i p p b c =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (lmulA _ _ R (∑ p, f i p p))) b c := fun i => by
    simp only [cutUnitL_even]
    rw [Palette.lmulA_sum, ← strandConj_sum, (cutReadingB pd R).fibreMor_sum]
    rfl
  have hR : ∀ i, ∑ q', cutUnitR pd R Pl f (cutL .even) i q' q' b c =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (rmulA _ _ R (∑ q', f i q' q'))) b c := fun i => by
    simp only [cutUnitR_even]
    rw [Palette.rmulA_sum, ← strandConj_sum, (cutReadingB pd R).fibreMor_sum]
    rfl
  have cL : ∀ h i, gr h ≫ lmulA _ _ R (∑ p, f i p p) = lmulA _ _ R (∑ p, f i p p) ≫ gr h := fun h i => by
    rw [Palette.lmulA_sum, Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun p _ => (hcomm h i p p).1
  have cR : ∀ h i, gr h ≫ rmulA _ _ R (∑ q', f i q' q') = rmulA _ _ R (∑ q', f i q' q') ≫ gr h := fun h i => by
    rw [Palette.rmulA_sum, Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun p _ => (hcomm h i p p).2
  have key : tA g = rmulA _ _ R (∑ q', f (blkOf g).2 q' q') ≫ lmulA _ _ R (∑ p, f (blkOf g).1 p p) ≫
      gr (grOf _ g) := by
    rw [hT4, reassoc_of% (cL (grOf _ g) (blkOf g).1), cR, ← reassoc_of% (Palette.lmulA_comm_rmulA _ _ R _ _)]
  rw [hT1, tagGradeSum_strandConj pd R Pl Tf grOf tA gr hT1 hT2, hL, hR, key, ← strandConj_comp, ← strandConj_comp]
  exact fibreMor_comp₃ (cutReadingB pd R) Pl _ _ _ b c

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
