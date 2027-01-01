module

public import SymPlGH.Evaluation.Symmetric.FermionCutCornerOC
public import SymPlGH.Evaluation.Symmetric.HalfBraidingCentralHom

/-!
# Central arrows from the normalized image of a central summand at the pointed cut category

See Lemma 17.16 (`N^- = f^(+m')` in `Z(C_2)`). The
normalized comparison of the image of a central summand at the pointed cut category is central for the half-braiding
of the summand along it and the corner half-braiding of the image of the object, and so is its composite with the
image of an arrow commuting with half-braidings (`cutSummandHalfBraidingC_central_comp`). The image of the
comparison followed by an arrow factors through the normalized comparison (`cutComparison_factor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger UniformSpace

universe u

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

attribute [local instance] cutOCCornerCompletedMonoidal
attribute [local instance] cutOCCornerCompletedPreadditive
attribute [local instance] cutOCCornerCompletedLinear
attribute [local instance] cutOCCornerKaroubiLinear
attribute [local instance] cutOCCornerKaroubiMonoidal
attribute [local instance] cutOCCornerKaroubiPreadditive
attribute [local instance] cutOCCornerKaroubiMonoidalLinear

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

attribute [local instance] cutOCCornerProjectionMonoidal

local notation "M" => completedProjectionNorm N
local notation "DK" => DaggerKaroubi.monoidalDagger (DC)

attribute [local instance] cutOCCornerProjectionTensor
attribute [local instance] cutOCCornerProjectionCompletedMonoidal
attribute [local instance] cutOCCornerProjectionCompletedPreadditive
attribute [local instance] cutOCCornerProjectionCompletedLinear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] cutOCCornerResolves

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

attribute [local instance] cutOCCornerCongruence
attribute [local instance] cutOCCornerStable
attribute [local instance] cutOCCornerMonoidal
attribute [local instance] cutOCCornerPreadditive
attribute [local instance] cutOCCornerLinear
attribute [local instance] cutOCCornerOKaroubiMonoidal
attribute [local instance] cutOCCornerOKaroubiLinear
attribute [local instance] cutOCCornerOKaroubiPreadditive
attribute [local instance] cutOCCornerOKaroubiMonoidalLinear
attribute [local instance] cutOCCornerCutProjectionMonoidal


variable {Z : C} {a : Z ⟶ Z} (ha : a ≫ a = a)
  {b : HalfBraiding Z} (hbu : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)
  (hac : ∀ U, (a ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ a))

/-- **The normalized comparison is central** for the half-braiding of the image of the summand along it and the
corner half-braiding of the image of the object. -/
theorem cutSummandHalfBraidingC_central
    {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hiso : (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _)
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _) :
    CentralHom (cutSummandHalfBraidingC D N S ha hbu hac hiso hinv)
      (cornerHalfBraiding (Dq) (cutObjectHalfBraidingO D N S b))
      (isometryHom (Dq) (P := trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) (h ≫ cutCompO D N S ha)
        (Category.id_comp _)) :=
  CentralHom.retract_i (cornerCentral (Dq) (cutObjectHalfBraidingO D N S b))
    (isometryRetract (Dq) (P := trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) (h ≫ cutCompO D N S ha)
      (Category.id_comp _) hiso)
    (isometryRetract_comm (Dq) _ _ _ hiso (isometricSummand_range_central (Dq)
      (P := trivialCorner (Dq) ((q).obj (cutSummandL D N ha)))
      (cutObjectHalfBraidingO_unitary D N S hbu)
      (cutIdemO_central D N S hac) (h ≫ cutCompO D N S ha) (cutNormalized_idem D N S ha (h := h))
      (cutNormalized_range D N S ha hinv)))

set_option maxHeartbeats 440000 in
/-- **The normalized comparison followed by the image of a central arrow is central** at the pointed cut category. -/
theorem cutSummandHalfBraidingC_central_comp {Z' : C} {b' : HalfBraiding Z'} {g : Z ⟶ Z'}
    {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hiso : (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _)
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _)
    (hg : ∀ U, (g ▷ U) ≫ (b'.β U).hom = (b.β U).hom ≫ (U ◁ g)) :
    CentralHom (cutSummandHalfBraidingC D N S ha hbu hac hiso hinv)
      (cornerHalfBraiding (Dq) (cutObjectHalfBraidingO D N S b'))
      (isometryHom (Dq) (P := trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) (h ≫ cutCompO D N S ha)
          (Category.id_comp _) ≫
        ObjectProperty.homMk ((toKaroubi (O)).map ((q).map ((M).toCompleted.map
          (ObjectProperty.homMk ((toKaroubi N.Completed).map (N.toCompleted.map g)) :
            cutObjectK D N Z ⟶ cutObjectK D N Z'))))) :=
  CentralHom.comp (cutSummandHalfBraidingC_central D N S ha hbu hac hiso hinv)
    (cornerHalfBraiding_central (Dq) _ (CategoryTheory.Quotient.quotient_central (closedOrbitRel (J))
      (CStarNorm.completed_central (D := DK) (M) (T := cutOCCornerProjectionTensor D N)
        (cornerHalfBraiding_central (DC) _ (N.completed_central hg)))))

/-- **The comparison of the summand factors through the normalized comparison**: `u = (u u† h†) (h u)` when
`(u u†) h† h = 1`. -/
theorem comp_factor_normalized {Q : Type*} [Category Q] {X Y : Q} {u : X ⟶ Y} {h : X ⟶ X} {ud : Y ⟶ X}
    {hd : X ⟶ X} (hinv : (u ≫ ud) ≫ hd ≫ h = 𝟙 X) : u = (u ≫ ud ≫ hd) ≫ (h ≫ u) := by
  calc u = ((u ≫ ud) ≫ hd ≫ h) ≫ u := by rw [hinv, Category.id_comp]
    _ = (u ≫ ud ≫ hd) ≫ (h ≫ u) := by simp only [Category.assoc]

/-- The functor from the completed projection palette to the pointed cut category is additive. -/
theorem cutQuotientIncl_additive : ((q) ⋙ projectionIncl (Dq)).Additive := by
  have h₁ : (q).Additive := inferInstance
  have h₂ : (projectionIncl (Dq)).Additive := inferInstance
  infer_instance

/-- **The image of the comparison followed by an arrow factors through the normalized comparison** at the pointed
cut category. -/
theorem cutComparison_factor {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _)
    {Y : (M).Completed} (G : (M).toCompleted.obj (cutObjectK D N Z) ⟶ Y) :
    ((q) ⋙ projectionIncl (Dq)).map ((M).toCompleted.map (cutCompK D N ha) ≫ G) =
      (ObjectProperty.homMk ((toKaroubi (O)).map
          (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha) ≫ (Dq).adjoint h)) :
          trivialCorner (Dq) ((q).obj (cutSummandL D N ha)) ⟶
            trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) ≫
        isometryHom (Dq) (P := trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) (h ≫ cutCompO D N S ha)
          (Category.id_comp _) ≫ (ObjectProperty.homMk ((toKaroubi (O)).map ((q).map G)) :
            trivialCorner (Dq) ((q).obj ((M).toCompleted.obj (cutObjectK D N Z))) ⟶
              trivialCorner (Dq) ((q).obj Y)) := by
  have e : ((q) ⋙ projectionIncl (Dq)).map ((M).toCompleted.map (cutCompK D N ha)) =
      (ObjectProperty.homMk ((toKaroubi (O)).map
          (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha) ≫ (Dq).adjoint h)) :
          trivialCorner (Dq) ((q).obj (cutSummandL D N ha)) ⟶
            trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) ≫
        isometryHom (Dq) (P := trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) (h ≫ cutCompO D N S ha)
          (Category.id_comp _) := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    exact comp_factor_normalized hinv
  exact (Functor.map_comp _ _ _).trans ((congrArg (· ≫ ((q) ⋙ projectionIncl (Dq)).map G) e).trans
    (Category.assoc _ _ _))

section Transport

variable {A : Type*} [Category A] [Preadditive A] {B : Type*} [Category B] [Preadditive B] [Linear ℂ B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]

/-- **A span through a full additive functor carries central arrows along an isomorphism**: when every arrow
`L → V` is a sum of the arrows `x i`, each zero or an arrow `img g` whose image factors as `K ≫ E g` with `E g`
central, and the functor is surjective on these arrows, then every arrow from an object isomorphic to the image of
`L` to the image of `V` is a sum of arrows of a fixed family central for the carried half-braiding, each composed
after an endomorphism. -/
theorem centralSpan_transport (Φ : A ⥤ B) [Φ.Additive] {L V : A} {n : ℕ} (x : Fin n → (L ⟶ V))
    (hspan : ∀ w : L ⟶ V, ∃ c : Fin n → (L ⟶ L), w = ∑ i, c i ≫ x i)
    (hfull : ∀ t : Φ.obj L ⟶ Φ.obj V, ∃ w : L ⟶ V, Φ.map w = t)
    {G : Type*} (img : G → (L ⟶ V)) (hx : ∀ i, x i = 0 ∨ ∃ g, x i = img g)
    (K : Φ.obj L ⟶ Φ.obj L) (E : G → (Φ.obj L ⟶ Φ.obj V)) (hfac : ∀ g, Φ.map (img g) = K ≫ E g)
    {bL : HalfBraiding (Φ.obj L)} {bV : HalfBraiding (Φ.obj V)} (hE : ∀ g, CentralHom bL bV (E g))
    {F : B} (ψ : Φ.obj L ≅ F) :
    ∃ e : Fin n → (F ⟶ Φ.obj V), (∀ i, CentralHom (halfBraidingOfIso bL ψ) bV (e i)) ∧
      ∀ s : F ⟶ Φ.obj V, ∃ c : Fin n → (F ⟶ F), s = ∑ i, c i ≫ e i := by
  have hi : ∀ i, ∃ (K' : Φ.obj L ⟶ Φ.obj L) (e : F ⟶ Φ.obj V),
      Φ.map (x i) = K' ≫ ψ.hom ≫ e ∧ CentralHom (halfBraidingOfIso bL ψ) bV e := fun i => by
    rcases hx i with h | ⟨g, hg⟩
    · exact ⟨0, 0, by rw [h, Φ.map_zero, Limits.zero_comp], CentralHom.zero⟩
    · exact ⟨K, ψ.inv ≫ E g, by rw [hg, hfac, Iso.hom_inv_id_assoc],
        CentralHom.comp (CentralHom.ofIso_inv bL ψ) (hE g)⟩
  choose K' e hKe hce using hi
  refine ⟨e, hce, fun s => ?_⟩
  obtain ⟨w, hw⟩ := hfull (ψ.hom ≫ s)
  obtain ⟨c, hc⟩ := hspan w
  refine ⟨fun i => ψ.inv ≫ Φ.map (c i) ≫ K' i ≫ ψ.hom, ?_⟩
  calc s = ψ.inv ≫ (ψ.hom ≫ s) := by rw [Iso.inv_hom_id_assoc]
    _ = ψ.inv ≫ Φ.map w := by rw [hw]
    _ = ∑ i, ψ.inv ≫ Φ.map (c i ≫ x i) := by rw [hc, Φ.map_sum, Preadditive.comp_sum]
    _ = ∑ i, (ψ.inv ≫ Φ.map (c i) ≫ K' i ≫ ψ.hom) ≫ e i := Finset.sum_congr rfl fun i _ => by
        rw [Φ.map_comp, hKe i]
        simp only [Category.assoc]

end Transport


/-- **The arrows from the normalized image of a central summand to the image of an object are spanned by central
arrows** at the pointed cut category: when the arrows at the completed projection palette from the image of the
summand are spanned by a family each zero or the comparison followed by the image of a central arrow, every arrow from
an object isomorphic to the normalized image of the summand is a sum of arrows of a fixed family central for the
carried half-braiding of the summand, each composed after an endomorphism. -/
theorem cutSummandC_span
    {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hiso : (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _)
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _)
    {Z' : C} {b' : HalfBraiding Z'} {n : ℕ} (x : Fin n → (cutSummandL D N ha ⟶ (M).toCompleted.obj (cutObjectK D N Z')))
    (hspan : ∀ w, ∃ c : Fin n → (cutSummandL D N ha ⟶ cutSummandL D N ha), w = ∑ i, c i ≫ x i)
    {Γ : Type*} (g : Γ → (Z ⟶ Z')) (hg : ∀ γ U, (g γ ▷ U) ≫ (b'.β U).hom = (b.β U).hom ≫ (U ◁ g γ))
    (hx : ∀ i, x i = 0 ∨ ∃ γ, x i = (M).toCompleted.map (cutCompK D N ha) ≫ (M).toCompleted.map
      (ObjectProperty.homMk ((toKaroubi N.Completed).map (N.toCompleted.map (g γ))) :
        cutObjectK D N Z ⟶ cutObjectK D N Z'))
    {F : OC} (ψ : trivialCorner (Dq) ((q).obj (cutSummandL D N ha)) ≅ F) :
    ∃ e : Fin n → (F ⟶ ((q) ⋙ projectionIncl (Dq)).obj ((M).toCompleted.obj (cutObjectK D N Z'))),
      (∀ i, CentralHom (halfBraidingOfIso (cutSummandHalfBraidingC D N S ha hbu hac hiso hinv) ψ)
        (cornerHalfBraiding (Dq) (cutObjectHalfBraidingO D N S b')) (e i)) ∧
      ∀ s : F ⟶ ((q) ⋙ projectionIncl (Dq)).obj ((M).toCompleted.obj (cutObjectK D N Z')),
        ∃ c : Fin n → (F ⟶ F), s = ∑ i, c i ≫ e i := by
  have hadd := cutQuotientIncl_additive D N S
  have hfull : ∀ t : ((q) ⋙ projectionIncl (Dq)).obj (cutSummandL D N ha) ⟶
      ((q) ⋙ projectionIncl (Dq)).obj ((M).toCompleted.obj (cutObjectK D N Z')),
      ∃ w, ((q) ⋙ projectionIncl (Dq)).map w = t :=
    fun t => by
      have hs := (q).map_surjective t.hom.f
      obtain ⟨w, hw⟩ := hs
      exact ⟨w, ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ hw)⟩
  exact centralSpan_transport ((q) ⋙ projectionIncl (Dq)) x hspan hfull _ hx _ _
    (fun γ => cutComparison_factor D N S ha hinv _) (fun γ => cutSummandHalfBraidingC_central_comp D N S ha hbu hac
      hiso hinv (hg γ)) ψ

end SymPlGH.Evaluation.Symmetric
