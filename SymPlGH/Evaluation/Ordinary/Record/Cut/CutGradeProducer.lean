module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeCore

/-!
# The grade fields at the cut from the grade factors of the strand

Lemmas 17.27 and 17.16 (the grade projectors grade the product), Lemma 17.16 (the tags `P_g L_i R_j`),
Lemma 17.19 (the grade projections commute with the neutral actions).

Take for the grade endomorphisms of the strand the grade readers `gradeOf gt tagTr` of grade factors `gt` of the tags
of `A` (`GradeTagsA`) that grade the product of the strand (`GradedMulR`). The index product must be read as the
product of the grades (`tagTr (mulIdx s t) = tagTr s * tagTr t`), and there must be a neutral index `t₀` of unit grade
whose factor fixes the unit. Then the laws of the grade endomorphisms used by the grade fields hold: the adjoint
product sends a grade only into pairs of grades of product that grade, the readers are self-adjoint, the unit lies in
the unit grade, and the readers commute with the multiplications by states in the range of the neutral factor. So the
grade fields of the inputs of the records assembly at the cut follow from the tags in the fibre, the readings of the
coupon maps and the matrix-unit states (`cutCore_hGRcopy_of_pins`, `cutCore_hGRcounit_of_pins`,
`cutCore_hGRroot_of_pins`, `cutCore_hGRm_of_pins`, `cutCore_hTagBlk_of_pins`).

When the neutral factor is the projection onto orthonormal neutral points, the unit lies in its range as soon as it
lies in the range of the projection (`unitReadA_comp_neutral_of_points`). States with coordinates in the neutral points
lie in the range of the neutral factor (`states_comp_neutral_of_points`).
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

namespace Ribbon

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Odd.Record LabelProp CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette mulReadA unitReadA lmulA rmulA RoleParity GradeTagsA
  GradedMulR gradeOf gradeOf_copy gradeOf_adjoint unit_gradeOf gradeOf_comm PointsOrth GradeFactorsA gradeOf_copy_ofF
  gradeOf_adjoint_ofF unit_gradeOf_ofF gradeOf_comm_ofF)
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
  {D : ℕ} (gt : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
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
  (HF : GradeFactorsA _ _ R gt)
  {shift : Fin D → Lab → Lab} (HG : GradeTagsA _ _ R Pl gt shift) (tagTr : Fin D → Gl)
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R gt mulIdx)
  (htm : ∀ s t, tagTr (mulIdx s t) = tagTr s * tagTr t)
  (hT1 : ∀ g a b, Tf (cutL .even) g a b = (cutReadingB pd R).fibreMor Pl (strandConj pd R (tA g)) a b)
  (hT2 : ∀ h, ∑ g ∈ Finset.univ.filter (fun g => grOf (cutL .even) g = h), tA g = gradeOf gt tagTr h)

include HF hgm htm hT1 hT2 in
/-- **The copy adds the grades of its outputs**, for the grade readers of grade factors of the tags of `A` grading the
product: the field `hGRcopy`. -/
theorem cutCore_hGRcopy_of_pins_ofF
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
          cutRoleF T Rf Pp .copy h a c * cutGrade T Rf Pp Tf grOf g (cutSigIn T Rf .copy) 0 a c = 0 :=
  cutCore_hGRcopy (pd := pd) (R := R) (Pl := Pl) (T := T) (Pp := Pp) (Tf := Tf) (grOf := grOf) (tA := tA)
    (gr := gradeOf gt tagTr) hT1 hT2 (fun g g₁ g₂ hne => gradeOf_copy_ofF HF tagTr hgm htm g g₁ g₂ hne) hcopy

include HG hgm htm hT1 hT2 in
/-- The same with grade factors carrying label supports. -/
theorem cutCore_hGRcopy_of_pins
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
          cutRoleF T Rf Pp .copy h a c * cutGrade T Rf Pp Tf grOf g (cutSigIn T Rf .copy) 0 a c = 0 :=
  cutCore_hGRcopy_of_pins_ofF (HF := HG.factors) (hcopy := hcopy) (hgm := hgm) (htm := htm) (hT1 := hT1) (hT2 := hT2)
      (Pp := Pp) (R := R) (T := T) (Tf := Tf) (grOf := grOf) (pd := pd)

include HF hT1 hT2 in
/-- **The counit sees only the unit grade**, for the grade readers of grade factors of the tags of `A` whose neutral
factor fixes the unit: the field `hGRcounit`. -/
theorem cutCore_hGRcounit_of_pins_ofF {t₀ : Fin D} (hP : unitReadA _ _ R ≫ gt t₀ = unitReadA _ _ R)
    (ht₀ : tagTr t₀ = 1)
    (hcounit : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .counit))), ∃ s : ℂ,
      (cutReadingB pd R).G ⟨gRZ T Rf pd.Z ((physRoles T Rf).coupon .counit) h, (gRZ_rRealB pd T Rf _ h).mem⟩ =
        s • ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_counit T Rf)).hom ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd R) ≫
            (wordZero (cutReadingB pd R) (someL (physLetterT T Rf)) _ (cutSigOut_counit T Rf)).inv)) :
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .counit))) (g : Gl) (a c : Lab), g ≠ 1 →
      cutRoleF T Rf Pp .counit h a c * cutGrade T Rf Pp Tf grOf g (cutSigIn T Rf .counit) 0 a c = 0 :=
  cutCore_hGRcounit (pd := pd) (R := R) (Pl := Pl) (T := T) (Pp := Pp) (Tf := Tf) (grOf := grOf) (tA := tA)
    (gr := gradeOf gt tagTr) hT1 hT2 (gradeOf_adjoint_ofF HF tagTr) (unit_gradeOf_ofF HF tagTr hP ht₀) hcounit

include HG hT1 hT2 in
/-- The same with grade factors carrying label supports. -/
theorem cutCore_hGRcounit_of_pins {t₀ : Fin D} (hP : unitReadA _ _ R ≫ gt t₀ = unitReadA _ _ R)
    (ht₀ : tagTr t₀ = 1)
    (hcounit : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .counit))), ∃ s : ℂ,
      (cutReadingB pd R).G ⟨gRZ T Rf pd.Z ((physRoles T Rf).coupon .counit) h, (gRZ_rRealB pd T Rf _ h).mem⟩ =
        s • ((wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigIn_counit T Rf)).hom ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd R) ≫
            (wordZero (cutReadingB pd R) (someL (physLetterT T Rf)) _ (cutSigOut_counit T Rf)).inv)) :
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .counit))) (g : Gl) (a c : Lab), g ≠ 1 →
      cutRoleF T Rf Pp .counit h a c * cutGrade T Rf Pp Tf grOf g (cutSigIn T Rf .counit) 0 a c = 0 :=
  cutCore_hGRcounit_of_pins_ofF (HF := HG.factors) (t₀ := t₀) (hP := hP) (ht₀ := ht₀) (hcounit := hcounit)
      (hT1 := hT1) (hT2 := hT2) (Pp := Pp) (R := R) (T := T) (Tf := Tf) (grOf := grOf) (gt := gt) (pd := pd)
      (tagTr := tagTr)

include HF hT1 hT2 in
/-- **The root sees only the unit grade**, for the grade readers of grade factors of the tags of `A` whose neutral
factor fixes the unit: the field `hGRroot`. -/
theorem cutCore_hGRroot_of_pins_ofF {t₀ : Fin D} (hP : unitReadA _ _ R ≫ gt t₀ = unitReadA _ _ R)
    (ht₀ : tagTr t₀ = 1)
    (hroot : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .root))), ∃ s : ℂ,
      (cutReadingB pd R).G ⟨gRZ T Rf pd.Z ((physRoles T Rf).coupon .root) h, (gRZ_rRealB pd T Rf _ h).mem⟩ =
        s • ((wordZero (cutReadingB pd R) (someL (physLetterT T Rf)) _ (cutSigIn_root T Rf)).hom ≫ unitCut pd R ≫
          (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigOut_root T Rf)).inv)) :
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .root))) (g : Gl) (a c : Lab), g ≠ 1 →
      cutGrade T Rf Pp Tf grOf g (cutSigOut T Rf .root) 0 a c * cutRoleF T Rf Pp .root h a c = 0 :=
  cutCore_hGRroot (pd := pd) (R := R) (Pl := Pl) (T := T) (Pp := Pp) (Tf := Tf) (grOf := grOf) (tA := tA)
    (gr := gradeOf gt tagTr) hT1 hT2 (unit_gradeOf_ofF HF tagTr hP ht₀) hroot

include HG hT1 hT2 in
/-- The same with grade factors carrying label supports. -/
theorem cutCore_hGRroot_of_pins {t₀ : Fin D} (hP : unitReadA _ _ R ≫ gt t₀ = unitReadA _ _ R)
    (ht₀ : tagTr t₀ = 1)
    (hroot : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .root))), ∃ s : ℂ,
      (cutReadingB pd R).G ⟨gRZ T Rf pd.Z ((physRoles T Rf).coupon .root) h, (gRZ_rRealB pd T Rf _ h).mem⟩ =
        s • ((wordZero (cutReadingB pd R) (someL (physLetterT T Rf)) _ (cutSigIn_root T Rf)).hom ≫ unitCut pd R ≫
          (wordOne (cutReadingB pd R) (someL (physLetterT T Rf)) _ _ (cutSigOut_root T Rf)).inv)) :
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon .root))) (g : Gl) (a c : Lab), g ≠ 1 →
      cutGrade T Rf Pp Tf grOf g (cutSigOut T Rf .root) 0 a c * cutRoleF T Rf Pp .root h a c = 0 :=
  cutCore_hGRroot_of_pins_ofF (HF := HG.factors) (t₀ := t₀) (hP := hP) (ht₀ := ht₀) (hroot := hroot) (hT1 := hT1)
      (hT2 := hT2) (Pp := Pp) (R := R) (T := T) (Tf := Tf) (grOf := grOf) (gt := gt) (pd := pd) (tagTr := tagTr)

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))

include HF hgm hT1 hT2 in
/-- **The grade readers of `A` commute with the matrix units** when the matrix-unit states lie in the range of the
neutral factor: the field `hGRm`. -/
theorem cutCore_hGRm_of_pins_ofF {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    (hz : ∀ i p q', f i p q' ≫ gt t₀ = f i p q') :
    ∀ (g : Gl) (i : Blk) (p q' : Fin B) (b c : Lab),
      tagGradeSum Tf grOf (cutL .even) g b c * cutUnitL pd R Pl f (cutL .even) i p q' b c =
          cutUnitL pd R Pl f (cutL .even) i p q' b c * tagGradeSum Tf grOf (cutL .even) g b c ∧
        tagGradeSum Tf grOf (cutL .even) g b c * cutUnitR pd R Pl f (cutL .even) i p q' b c =
          cutUnitR pd R Pl f (cutL .even) i p q' b c * tagGradeSum Tf grOf (cutL .even) g b c :=
  cutCore_hGRm (pd := pd) (R := R) (Pl := Pl) (Tf := Tf) (grOf := grOf) (tA := tA) (gr := gradeOf gt tagTr) hT1 hT2 f
    (fun h i p q' => gradeOf_comm_ofF HF tagTr hgm hl hr (hz i p q') h)

include HG hgm hT1 hT2 in
/-- The same with grade factors carrying label supports. -/
theorem cutCore_hGRm_of_pins {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    (hz : ∀ i p q', f i p q' ≫ gt t₀ = f i p q') :
    ∀ (g : Gl) (i : Blk) (p q' : Fin B) (b c : Lab),
      tagGradeSum Tf grOf (cutL .even) g b c * cutUnitL pd R Pl f (cutL .even) i p q' b c =
          cutUnitL pd R Pl f (cutL .even) i p q' b c * tagGradeSum Tf grOf (cutL .even) g b c ∧
        tagGradeSum Tf grOf (cutL .even) g b c * cutUnitR pd R Pl f (cutL .even) i p q' b c =
          cutUnitR pd R Pl f (cutL .even) i p q' b c * tagGradeSum Tf grOf (cutL .even) g b c :=
  cutCore_hGRm_of_pins_ofF (HF := HG.factors) (t₀ := t₀) (hl := hl) (hr := hr) (hz := hz) (hgm := hgm) (hT1 := hT1)
      (hT2 := hT2) (Pl := Pl) (R := R) (Tf := Tf) (f := f) (grOf := grOf) (gt := gt) (pd := pd)

include HF hgm hT1 hT2 in
/-- **The tags of `A` are the grade readers between the block units of their two blocks** when each tag is its grade
reader followed by the multiplications by the block units and the matrix-unit states lie in the range of the neutral
factor: the field `hTagBlk`. -/
theorem cutCore_hTagBlk_of_pins_ofF {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    (hz : ∀ i p q', f i p q' ≫ gt t₀ = f i p q') (blkOf : Gy (cutL .even) → Blk × Blk)
    (hT4 : ∀ g, tA g = gradeOf gt tagTr (grOf _ g) ≫ lmulA _ _ R (∑ p, f (blkOf g).1 p p) ≫
      rmulA _ _ R (∑ q', f (blkOf g).2 q' q')) :
    ∀ (g : Gy (cutL .even)) (b c : Lab), Tf (cutL .even) g b c =
      tagGradeSum Tf grOf (cutL .even) (grOf _ g) b c *
        (∑ p, cutUnitL pd R Pl f (cutL .even) (blkOf g).1 p p b c) *
          (∑ q', cutUnitR pd R Pl f (cutL .even) (blkOf g).2 q' q' b c) :=
  cutCore_hTagBlk (pd := pd) (R := R) (Pl := Pl) (Tf := Tf) (grOf := grOf) (tA := tA) (gr := gradeOf gt tagTr) hT1
    hT2 f (fun h i p q' => gradeOf_comm_ofF HF tagTr hgm hl hr (hz i p q') h) blkOf hT4

include HG hgm hT1 hT2 in
/-- The same with grade factors carrying label supports. -/
theorem cutCore_hTagBlk_of_pins {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    (hz : ∀ i p q', f i p q' ≫ gt t₀ = f i p q') (blkOf : Gy (cutL .even) → Blk × Blk)
    (hT4 : ∀ g, tA g = gradeOf gt tagTr (grOf _ g) ≫ lmulA _ _ R (∑ p, f (blkOf g).1 p p) ≫
      rmulA _ _ R (∑ q', f (blkOf g).2 q' q')) :
    ∀ (g : Gy (cutL .even)) (b c : Lab), Tf (cutL .even) g b c =
      tagGradeSum Tf grOf (cutL .even) (grOf _ g) b c *
        (∑ p, cutUnitL pd R Pl f (cutL .even) (blkOf g).1 p p b c) *
          (∑ q', cutUnitR pd R Pl f (cutL .even) (blkOf g).2 q' q' b c) :=
  cutCore_hTagBlk_of_pins_ofF (HF := HG.factors) (t₀ := t₀) (hl := hl) (hr := hr) (hz := hz) (blkOf := blkOf)
      (hT4 := hT4) (hgm := hgm) (hT1 := hT1) (hT2 := hT2) (Pl := Pl) (R := R) (Tf := Tf) (f := f) (grOf := grOf)
      (gt := gt) (pd := pd) (tA := tA) (tagTr := tagTr)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
