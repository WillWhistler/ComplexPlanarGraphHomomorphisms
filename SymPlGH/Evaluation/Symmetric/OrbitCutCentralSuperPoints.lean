module

public import SymPlGH.Evaluation.Symmetric.OrbitCutCornerFrame
public import SymPlGH.Evaluation.Symmetric.CornerCentralSuperPoints
public import SymPlGH.Evaluation.Symmetric.OrbitCutTransparentScalar

/-!
# Central super points at the pointed cut category

See Lemma 17.16: `N^+ = 1^(+m)` and `N^- = f^(+m')` in
`Z(C_2)`. Arrows of the pointed cut category with zero square vanish (`orbitCut_faithful`). Let a
half-braided object `N`
of the pointed cut category be resolved by the unit and a braided fermion, with its points spanned by central points
over the endomorphisms of the unit and its arrows from the fermion by central arrows over the endomorphisms of the
fermion. The super points of the compression of `N` to the corner of the selected unit point
(`exists_cornerSuperPoints`) lift to central super points of the range of an isometry of `N` absorbing a product and a
unit with central restrictions (`exists_cutCentralSuperPoints`): the transparent scalars of the pointed cut category
are scalars (`orbitCut_transparent_scalar`) and the selected unit point is minimal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Words

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal
attribute [local instance] Corner.monoidal

local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DK" => Corner.dagger (d := Dq) (o := orbitCutPoint S)

/-- The fact `UnitProj (Dq) (orbitCutPoint S)`. -/
local instance orbitCutCentralFact : Fact (UnitProj (Dq) (orbitCutPoint S)) := orbitCutPoint_fact S

variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)

include squares in
/-- **Arrows of the pointed cut category with zero square vanish.** -/
theorem orbitCut_faithful {Y Z : OC} (g : Y ⟶ Z) (hg : g ≫ (DOC).adjoint g = 0) : g = 0 := by
  let := S.finiteLabels
  obtain ⟨-, Lab, -, -, ⟨P⟩⟩ := orbitCut_pointedLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point squares
  exact P.eq_zero_of_comp_adjoint g hg

include squares in
/-- **Central super points at the pointed cut category** (Lemma 17.16): for a half-braided object
`N` resolved by the unit and a braided fermion `f`, whose points are spanned by central points over the endomorphisms
of the unit and whose arrows from `f` by central arrows over the endomorphisms of `f`, and an isometry `ι` of `N` into
`W` absorbing a product and a unit with central restrictions, there are super points of `W` resolving the range
projection of `ι`, passing every map that restricts along `ι` to the half-braiding of `N`, whose matrix coefficients
of an endomorphism with central restriction are scalars. -/
theorem exists_cutCentralSuperPoints (cf : CutFermion S squares) (B : FermionBraiding (DOC) cf.obj cf.square)
    {NO W : OC} {bN : HalfBraiding NO} (hbN : ∀ U, (DOC).adjoint (bN.β U).hom = (bN.β U).inv)
    (rO : FiniteResolution (fun b : Bool => if b then cf.obj else 𝟙_ (OC)) NO)
    (hspanU : ∃ (n : ℕ) (c : Fin n → (𝟙_ (OC) ⟶ NO)), (∀ l, CentralHom unitHB bN (c l)) ∧
      ∀ x : 𝟙_ (OC) ⟶ NO, ∃ w : Fin n → (𝟙_ (OC) ⟶ 𝟙_ (OC)), x = ∑ l, w l ≫ c l)
    (hspanV : ∃ (n : ℕ) (c : Fin n → (cf.obj ⟶ NO)), (∀ l, CentralHom B.toHalfBraiding bN (c l)) ∧
      ∀ y : cf.obj ⟶ NO, ∃ w : Fin n → (cf.obj ⟶ cf.obj), y = ∑ l, w l ≫ c l)
    (ι : NO ⟶ W) (hι : ι ≫ (DOC).adjoint ι = 𝟙 NO) (μ : W ⊗ W ⟶ W) (η : 𝟙_ (OC) ⟶ W)
    (hmul : (ι ⊗ₘ ι) ≫ μ ≫ (DOC).adjoint ι ≫ ι = (ι ⊗ₘ ι) ≫ μ) (hunit : η ≫ (DOC).adjoint ι ≫ ι = η)
    (hμ : CentralHom (tensorHB bN bN) bN ((ι ⊗ₘ ι) ≫ μ ≫ (DOC).adjoint ι))
    (hη : CentralHom unitHB bN (η ≫ (DOC).adjoint ι)) :
    ∃ (m m' : ℕ) (U : Fin m → (𝟙_ (OC) ⟶ W)) (V : Fin m' → (cf.obj ⟶ W))
      (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ),
      SuperPoints (DOC) cf.square ((DOC).adjoint ι ≫ ι) U V μ η M e ∧
      (∀ (i : Fin m) (Y : OC) (c : W ⊗ Y ⟶ Y ⊗ W), (ι ▷ Y) ≫ c = (bN.β Y).hom ≫ (Y ◁ ι) →
        (U i ▷ Y) ≫ c = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ U i)) ∧
      (∀ (j : Fin m') (Y : OC) (c : W ⊗ Y ⟶ Y ⊗ W), (ι ▷ Y) ≫ c = (bN.β Y).hom ≫ (Y ◁ ι) →
        (V j ▷ Y) ≫ c = (B.β Y).hom ≫ (Y ◁ V j)) ∧
      (∀ g : W ⟶ W, CentralHom bN bN (ι ≫ g ≫ (DOC).adjoint ι) →
        ∀ i k, ∃ t : ℂ, U i ≫ g ≫ (DOC).adjoint (U k) = t • 𝟙 _) ∧
      (∀ g : W ⟶ W, CentralHom bN bN (ι ≫ g ≫ (DOC).adjoint ι) →
        ∀ j l, ∃ t : ℂ, V j ≫ g ≫ (DOC).adjoint (V l) = t • 𝟙 cf.obj) := by
  have hc := exists_cornerSuperPoints S squares cf ⟨B⟩ rO (𝟙 NO)
    (by rw [(DOC).adjoint_id, Category.comp_id]) ((ι ⊗ₘ ι) ≫ μ ≫ (DOC).adjoint ι) (η ≫ (DOC).adjoint ι)
    (by simp only [(DOC).adjoint_id, Category.comp_id]) (by simp only [(DOC).adjoint_id, Category.comp_id])
  obtain ⟨m, m', U', V', M', e', hP', hsU, hsV⟩ := hc
  have hid : (DK).adjoint (cmpMap (orbitCutPoint S) (𝟙 NO)) ≫ cmpMap (orbitCutPoint S) (𝟙 NO) = 𝟙 _ := by
    rw [cmpMap_id, (DK).adjoint_id, Category.comp_id]
  have h := exists_centralSuperPoints_of_corner (d := Dq) (o := orbitCutPoint S) (orbitCutPoint_ne_zero S)
    (orbitCutPoint_corner S) (orbitCut_transparent_scalar S) (orbitCut_faithful S squares) hbN cf.square B
    cf.move.point_eq_zero rO hspanU hspanV U' V' hP'.orthU hP'.orthV
    (fun x => hsU x (by rw [hid, Category.comp_id])) (fun y => hsV y (by rw [hid, Category.comp_id]))
    ι hι μ η hmul hunit hμ hη
  obtain ⟨U, V, M, e, hP, h1, h2, h3, h4⟩ := h
  exact ⟨m, m', U, V, M, e, hP, h1, h2, h3, h4⟩

end SymPlGH.Evaluation.Symmetric
