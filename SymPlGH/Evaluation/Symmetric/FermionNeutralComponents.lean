module

public import SymPlGH.Evaluation.Symmetric.LabelFermionFibre

/-!
# The components of the even and odd points of the neutral object at the labels

See Lemma 17.16: the centre morphism with constant coordinates `(λ_1, ..., λ_m)` through `1^(+m)`,
resp. (λ_1, ..., λ_(m')) through f^(+m'), has the component (λ_i 1_1)_i, resp. `(λ_i 1_f)_i`, is read
at `b`, and `(a c)_b = F'(mu) F'(a (x) c) J(1_Y (x) 1_(Y')) = F'(mu) J(a_b (x) c_b)`.

Let the fermion `f` act on the labels from the left as well as from the right: unitary isomorphisms
`ℓ_{(b, s)} : f ⊗ (b, s) ≅ (b, 1 - s)`. The component of an even point `g : 𝟙 → W` at a label `x` is
`λ⁻¹ ≫ (g ▷ x)` (`evenHom`), and that of an odd point `q : f → W` at the first label `(b, 0)` of a pair is
`ℓ_{(b,1)}⁻¹ ≫ (q ▷ (b, 1))` (`oddHom`), of the right label `(b, 1)`. The joins of components are components of the
tensor products of the points, through the unitors, through `ε⁻¹` for two odd points (`joinHom_evenHom_evenHom`,
`joinHom_evenHom_oddHom`, `joinHom_oddHom_evenHom`, `joinHom_oddHom_oddHom`), once the fermion move of a component
is computed (`moveHom_evenHom`, `moveHom_oddHom`). For two odd points this uses that the left and right actions of the
fermion commute (`LeftFermion.comm`) and that the left action contracts twice through `ε` (`LeftFermion.square`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel)
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}

/-- **The fermion acting on the labels from the left** (Lemma 17.16: `f ⊗ b` and `b ⊗ f`, `f` transparent):
unitary isomorphisms `f ⊗ ℓ ≅ flip ℓ` that commute with the moves from the right and contract twice through `ε`. -/
structure LeftFermion {J₀ : Type} {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
    (Mv : FermionMove P f ε) where
  l : ∀ ℓ : J₀ × Bool, f ⊗ P.obj ℓ ≅ P.obj (flipLabel ℓ)
  unitary : ∀ ℓ, d.adjoint (l ℓ).hom = (l ℓ).inv
  /-- The left and the right actions commute. -/
  comm : ∀ b : J₀, (f ◁ (Mv.w (b, true)).hom) ≫ (l (b, false)).hom =
    (α_ f (P.obj (b, true)) f).inv ≫ ((l (b, true)).hom ▷ f) ≫ (Mv.w (b, false)).hom
  /-- The left action contracts twice through `ε`. -/
  square : ∀ b : J₀, (f ◁ (l (b, false)).hom) ≫ (l (b, true)).hom =
    (α_ f f (P.obj (b, false))).inv ≫ (ε.hom ▷ P.obj (b, false)) ≫ (λ_ (P.obj (b, false))).hom

namespace LeftFermion

variable {J₀ : Type} {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q} {Mv : FermionMove P f ε}
  (Lf : LeftFermion Mv)

/-- The component of an even point at a label. -/
def evenHom {W : Q} (g : 𝟙_ Q ⟶ W) (x : J₀ × Bool) : P.obj x ⟶ W ⊗ P.obj x := (λ_ (P.obj x)).inv ≫ (g ▷ P.obj x)

/-- The component of an odd point at the first label of a pair, of the second label. -/
def oddHom {W : Q} (q : f ⟶ W) (b : J₀) : P.obj (b, false) ⟶ W ⊗ P.obj (b, true) :=
  (Lf.l (b, true)).inv ≫ (q ▷ P.obj (b, true))

/-- The move of an even component at a label is the even component at the flipped label. -/
theorem moveHom_evenHom {W : Q} (g : 𝟙_ Q ⟶ W) (x : J₀ × Bool) :
    Mv.moveHom (evenHom (P := P) g x) = evenHom g (flipLabel x) := by
  have core : ((λ_ (P.obj x)).inv ▷ f) ≫ ((g ▷ P.obj x) ▷ f) ≫ (α_ W (P.obj x) f).hom ≫ (W ◁ (Mv.w x).hom) =
      (Mv.w x).hom ≫ (λ_ (P.obj (flipLabel x))).inv ≫ (g ▷ P.obj (flipLabel x)) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
    monoidal
  simp only [FermionMove.moveHom, evenHom, comp_whiskerRight, Category.assoc]
  rw [core, Iso.inv_hom_id_assoc]

/-- The move of the odd component of `q` at `b` is the inverse label isomorphism at `(b, false)`
    followed by `q ▷ P.obj (b, false)`. -/
theorem moveHom_oddHom {W : Q} (q : f ⟶ W) (b : J₀) :
    Mv.moveHom (Lf.oddHom q b) = (Lf.l (b, false)).inv ≫ (q ▷ P.obj (b, false)) := by
  simp only [FermionMove.moveHom, oddHom, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange]
  have hc : (f ◁ (Mv.w (b, true)).hom) = (α_ f (P.obj (b, true)) f).inv ≫ ((Lf.l (b, true)).hom ▷ f) ≫
      (Mv.w (b, false)).hom ≫ (Lf.l (b, false)).inv := by
    have h := (Iso.eq_comp_inv (Lf.l (b, false))).mpr (Lf.comm b)
    simpa only [Category.assoc] using h
  rw [reassoc_of% hc]
  simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  simp only [flipLabel, Iso.inv_hom_id_assoc]
  rfl

variable {W : Q} (m : W ⊗ W ⟶ W)

/-- The join of two even components at a label, followed by the multiplication, is the even
    component of their product. -/
theorem joinHom_evenHom_evenHom (g g' : 𝟙_ Q ⟶ W) (x : J₀ × Bool) :
    P.joinHom (evenHom g x) (evenHom g' x) ≫ (m ▷ P.obj x) = evenHom ((λ_ (𝟙_ Q)).inv ≫ (g ⊗ₘ g') ≫ m) x := by
  simp only [PointedLabels.joinHom, evenHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    tensorHom_def]
  monoidal

/-- The join of an even and an odd component, followed by the multiplication, is the odd component
    of their product. -/
theorem joinHom_evenHom_oddHom (g : 𝟙_ Q ⟶ W) (q : f ⟶ W) (b : J₀) :
    P.joinHom (evenHom g (b, false)) (Lf.oddHom q b) ≫ (m ▷ P.obj (b, true)) =
      Lf.oddHom ((λ_ f).inv ≫ (g ⊗ₘ q) ≫ m) b := by
  simp only [PointedLabels.joinHom, evenHom, oddHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, tensorHom_def]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  monoidal

/-- The join of an odd and an even component, followed by the multiplication, is the odd component
    of their product. -/
theorem joinHom_oddHom_evenHom (q : f ⟶ W) (g : 𝟙_ Q ⟶ W) (b : J₀) :
    P.joinHom (Lf.oddHom q b) (evenHom g (b, true)) ≫ (m ▷ P.obj (b, true)) =
      Lf.oddHom ((ρ_ f).inv ≫ (q ⊗ₘ g) ≫ m) b := by
  simp only [PointedLabels.joinHom, evenHom, oddHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, tensorHom_def]
  monoidal

/-- The join of two odd components, followed by the multiplication, is the even component of their
    product through the fermion square `ε`. -/
theorem joinHom_oddHom_oddHom (q q' : f ⟶ W) (b : J₀) :
    P.joinHom (Lf.oddHom q b) ((Lf.l (b, false)).inv ≫ (q' ▷ P.obj (b, false))) ≫ (m ▷ P.obj (b, false)) =
      evenHom (ε.inv ≫ (q ⊗ₘ q') ≫ m) (b, false) := by
  have hs : (Lf.l (b, true)).inv ≫ (f ◁ (Lf.l (b, false)).inv) =
      (λ_ (P.obj (b, false))).inv ≫ (ε.inv ▷ P.obj (b, false)) ≫ (α_ f f (P.obj (b, false))).hom := by
    rw [← cancel_mono ((f ◁ (Lf.l (b, false)).hom) ≫ (Lf.l (b, true)).hom)]
    conv_rhs => rw [Lf.square b]
    simp
  simp only [PointedLabels.joinHom, evenHom, oddHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, tensorHom_def]
  rw [← whisker_exchange_assoc, reassoc_of% hs]
  monoidal

end LeftFermion

end SymPlGH.Evaluation.Symmetric
