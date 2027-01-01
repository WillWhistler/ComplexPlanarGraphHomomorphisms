module

public import SymPlGH.Evaluation.Symmetric.OpenedPointsCentral
public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal

/-!
# Opened points along unitary isomorphisms and dagger tensor functors

Theorem 13.16 and Lemma 17.16: the opened points of the code in the
first opening are carried to the pointed cut category by the opening of the palette, its completions and
the orbit quotient, each a dagger tensor functor. Complete orthonormal opened points of an object pass
along a unitary isomorphism (`OpenedPoints.ofIso`) and along a dagger tensor functor
(`OpenedPoints.map`, the image of `p_i` read through the unit comparison; `OpenedPoints.mapOf` needs only
that the functor preserves the adjoints and has a unitary unit comparison). An arrow `c : K ⊗ Y → Y ⊗ K`
through which a point `p : 1 → K` passes literally, `(p ▷ Y) ≫ c = λ ≫ ρ⁻¹ ≫ (Y ◁ p)`, is carried to such
an arrow, `μ ≫ Φ c ≫ μ⁻¹`, at the image point (`passes_map`); for a reading followed by the functor this
is the literal passage of the code past every word at the image points (`GeneratedReading.wordPass_comp`), past the
code in particular (`GeneratedReading.codePass_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v u' v'

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
variable {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']

namespace OpenedPoints

variable {d : MonoidalDagger Q} {K : Q} {D : ℕ} (O : OpenedPoints d K D)

/-- **Opened points along a unitary isomorphism.** -/
def ofIso {K' : Q} (e : K ≅ K') (he : d.adjoint e.hom = e.inv) : OpenedPoints d K' D where
  pt i := O.pt i ≫ e.hom
  orth i j := by
    rw [d.adjoint_comp, he, Category.assoc, e.hom_inv_id_assoc, O.orth]
  complete := by
    have h : ∀ i, d.adjoint (O.pt i ≫ e.hom) ≫ O.pt i ≫ e.hom =
        e.inv ≫ ((d.adjoint (O.pt i) ≫ O.pt i) ≫ e.hom) := fun i => by
      rw [d.adjoint_comp, he]
      simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.sum_comp, O.complete,
      Category.id_comp, e.inv_hom_id]

variable {d' : MonoidalDagger Q'} (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive]

/-- **Opened points along a functor preserving the adjoints, with unitary unit comparison**: the images of
the points read through the unit comparison. -/
def mapOf (map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f))
    (ε_unitary : d'.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv) :
    OpenedPoints d' (Φ.obj K) D where
  pt i := (Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt i)
  orth i j := by
    rw [d'.adjoint_comp, ε_unitary, ← map_adjoint, Category.assoc, ← Φ.map_comp_assoc, O.orth]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  complete := by
    have e : ∀ i, d'.adjoint ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt i)) ≫
        (Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt i) = Φ.map (d.adjoint (O.pt i) ≫ O.pt i) := fun i => by
      rw [d'.adjoint_comp, ε_unitary, ← map_adjoint, Category.assoc, Iso.inv_hom_id_assoc, Φ.map_comp]
    simp only [e]
    rw [← Φ.map_sum, O.complete, Φ.map_id]

/-- **Opened points along a dagger tensor functor**: the images of the points read through the unit
comparison. -/
def map (h : DaggerTensorFunctor d d' Φ) : OpenedPoints d' (Φ.obj K) D :=
  O.mapOf Φ h.map_adjoint h.ε_unitary

end OpenedPoints

section Passes

variable (Φ : Q ⥤ Q') [Φ.Monoidal]

/-- **A literal passage is carried by a monoidal functor**: if `(p ▷ Y) ≫ c = λ ≫ ρ⁻¹ ≫ (Y ◁ p)`, then
`((ε ≫ Φ p) ▷ Φ Y) ≫ μ ≫ Φ c ≫ μ⁻¹ = λ ≫ ρ⁻¹ ≫ (Φ Y ◁ (ε ≫ Φ p))`. -/
theorem passes_map {K Y : Q} (p : 𝟙_ Q ⟶ K) (c : K ⊗ Y ⟶ Y ⊗ K)
    (hp : (p ▷ Y) ≫ c = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ p)) :
    (((Functor.Monoidal.εIso Φ).hom ≫ Φ.map p) ▷ Φ.obj Y) ≫ (Functor.Monoidal.μIso Φ K Y).hom ≫
        Φ.map c ≫ (Functor.Monoidal.μIso Φ Y K).inv =
      (λ_ (Φ.obj Y)).hom ≫ (ρ_ (Φ.obj Y)).inv ≫ (Φ.obj Y ◁ ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map p)) := by
  simp only [Functor.Monoidal.εIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [μ_natural_left_assoc, ← Φ.map_comp_assoc, hp]
  simp only [Functor.map_comp, Category.assoc]
  rw [← δ_natural_right, Functor.Monoidal.map_rightUnitor_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [Functor.LaxMonoidal.left_unitality]
  simp only [Category.assoc]

omit [Preadditive Q] [Linear ℂ Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- **Every point passes the braiding literally**: in a braided category,
`(p ▷ Y) ≫ β_(X,Y) = λ ≫ ρ⁻¹ ≫ (Y ◁ p)` for `p : 𝟙 → X`. -/
theorem passes_braiding [BraidedCategory Q] {X Y : Q} (p : 𝟙_ Q ⟶ X) :
    (p ▷ Y) ≫ (β_ X Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ p) := by
  rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
  simp only [Category.assoc]

omit [Preadditive Q] [Linear ℂ Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- **A literal passage is carried along isomorphisms** of the point's object and of the passed
object. -/
theorem passes_iso {X Y X' Y' : Q} (p : 𝟙_ Q ⟶ X) (c : X ⊗ Y ⟶ Y ⊗ X)
    (hp : (p ▷ Y) ≫ c = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ p)) (u : X ≅ X') (w : Y ≅ Y') :
    ((p ≫ u.hom) ▷ Y') ≫ ((u.inv ⊗ₘ w.inv) ≫ c ≫ (w.hom ⊗ₘ u.hom)) =
      (λ_ Y').hom ≫ (ρ_ Y').inv ≫ (Y' ◁ (p ≫ u.hom)) := by
  have e₀ : (p ≫ u.hom) ▷ Y' ≫ u.inv ▷ Y' = p ▷ Y' := by
    rw [← comp_whiskerRight, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [tensorHom_def, Category.assoc]
  rw [reassoc_of% e₀, ← whisker_exchange_assoc, reassoc_of% hp, whisker_exchange_assoc,
    leftUnitor_naturality_assoc, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
    MonoidalCategory.whiskerLeft_comp]

end Passes

namespace GeneratedReading

variable {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} {ι : Type} {F : Alphabet (Option ι)}
  (R : GeneratedReading d F) (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
  (map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f))
  (μ_unitary : ∀ X Y : Q, d'.adjoint (Functor.Monoidal.μIso Φ X Y).hom = (Functor.Monoidal.μIso Φ X Y).inv)
  (ε_unitary : d'.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv)
  (faithful : ∀ {X Y : Word (Option ι)} (f : F.homSpan X Y), Φ.map (R.G f) = 0 → R.G f = 0)

/-- **The literal passage of the code past a word at points is carried along a reading followed by a
functor.** -/
theorem wordPass_comp {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) (Y : Word (Option ι))
    (g : F.homSpan (.tensor (.letter none) Y) (.tensor Y (.letter none)))
    (hg : ∀ i, (O.pt i ▷ R.w Y) ≫ (R.e (.letter none) Y).inv ≫ R.G g ≫ (R.e Y (.letter none)).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y ◁ O.pt i))
    (i : Fin D) :
    ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt i)) ▷ (R.comp Φ map_adjoint μ_unitary ε_unitary faithful).w Y ≫
        ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).e (.letter none) Y).inv ≫
      (R.comp Φ map_adjoint μ_unitary ε_unitary faithful).G g ≫
        ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).e Y (.letter none)).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).w Y ◁
        ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt i))) := by
  have h := passes_map Φ (O.pt i) _ (hg i)
  refine Eq.trans ?_ h
  change _ ≫ ((Functor.Monoidal.μIso Φ _ _).hom ≫ Φ.map (R.e _ _).inv) ≫ Φ.map (R.G g) ≫
    (Φ.map (R.e _ _).hom ≫ (Functor.Monoidal.μIso Φ _ _).inv) = _
  simp only [Functor.map_comp, Category.assoc]
  rfl

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
