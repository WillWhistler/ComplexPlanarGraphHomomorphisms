module

public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Odd.Chains.CutPairRestrict
public import SymPlGH.Evaluation.Odd.Chains.CentralCorner
public import SymPlGH.Evaluation.Odd.Chains.SHostSquares
public import SymPlGH.Evaluation.Odd.Chains.HostMixedCorner

/-!
# Maps of twisted products (Lemma 15.16)

Lemma 15.16 (the fine host `D_R ⊗ D_L` with the product `(μ ⊗ μ)(I ⊗ τ ⊗ I)`),
Section 15 (the `e`-corner of the joint crossing is `e F(τ)`).

* `twist_map`: the middle exchange is natural for maps of the four factors carrying one exchange to the other;
* `twistedMul_map`: **maps of the two factors, multiplicative and carrying one twist to the other, carry one twisted
  product to the other**;
* `twist_mul_map`: the same on morphisms;
* `hostProd_eq_twist`: the product `(m_D ⊗ m_A)(I ⊗ U ⊗ I)` of the S-host squares is the twisted product;
* `CentralSplit.j_mul`: the splitting of a central corner is multiplicative;
* `corner_adj_mul`: the adjoint of a corner isometry with central range is multiplicative;
* `cross_corner_adj`: the corner crossing followed by the adjoints of the corner isometries is the crossing of the
  corners;
* `tensor_cut_comm`, `chart_mul_of_steps`: maps of tensor products keep central cuts; composites of multiplicative
  steps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **The middle exchange is natural** for maps `a, x, y, b` of the four factors with `φ (y ⊗ x) = (x ⊗ y) φ'`. -/
theorem twist_map {A B X Y A' B' X' Y' : C} (φ : X ⊗ Y ⟶ Y ⊗ X) (φ' : X' ⊗ Y' ⟶ Y' ⊗ X') (a : A ⟶ A')
    (x : X ⟶ X') (y : Y ⟶ Y') (b : B ⟶ B') (h : φ ≫ (y ⊗ₘ x) = (x ⊗ₘ y) ≫ φ') :
    twist A B φ ≫ ((a ⊗ₘ y) ⊗ₘ (x ⊗ₘ b)) = ((a ⊗ₘ x) ⊗ₘ (y ⊗ₘ b)) ≫ twist A' B' φ' := by
  have hW : φ ≫ (y ▷ X) ≫ (Y' ◁ x) = (x ▷ Y) ≫ (X' ◁ y) ≫ φ' := by
    simpa only [MonoidalCategory.tensorHom_def, Category.assoc] using h
  calc _ = 𝟙 _ ⊗≫ ((A ◁ (φ ▷ B)) ≫ (a ▷ ((Y ⊗ X) ⊗ B))) ⊗≫ (A' ◁ (y ▷ X) ▷ B) ⊗≫ (A' ◁ (Y' ◁ x) ▷ B) ⊗≫
        (A' ◁ (Y' ⊗ X') ◁ b) ⊗≫ 𝟙 _ := by
        unfold twist
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.id_comp, Category.comp_id]
        monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ ((X ⊗ Y) ⊗ B)) ⊗≫ (A' ◁ ((φ ≫ (y ▷ X) ≫ (Y' ◁ x)) ▷ B)) ⊗≫ (A' ◁ (Y' ⊗ X') ◁ b) ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ ((X ⊗ Y) ⊗ B)) ⊗≫ (A' ◁ (x ▷ Y) ▷ B) ⊗≫ (A' ◁ (X' ◁ y) ▷ B) ⊗≫
        (A' ◁ ((φ' ▷ B) ≫ ((Y' ⊗ X') ◁ b))) ⊗≫ 𝟙 _ := by
        rw [hW]
        monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ ((X ⊗ Y) ⊗ B)) ⊗≫ (A' ◁ (x ▷ Y) ▷ B) ⊗≫ (A' ◁ (X' ◁ y) ▷ B) ⊗≫
        (A' ◁ (((X' ⊗ Y') ◁ b) ≫ (φ' ▷ B'))) ⊗≫ 𝟙 _ := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = _ := by
        unfold twist
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.id_comp, Category.comp_id]
        monoidal

/-- **Maps of twisted products** (Lemma 15.16): multiplicative maps `gR`, `gL` of the two factors carrying the twist
`τ` to the twist `τ'` carry the twisted product `(m_R ⊗ m_L)(I ⊗ τ ⊗ I)` to the twisted product. -/
theorem twist_mul_map {AR AL BR BL : C} (mR : AR ⊗ AR ⟶ AR) (mL : AL ⊗ AL ⟶ AL) (nR : BR ⊗ BR ⟶ BR)
    (nL : BL ⊗ BL ⟶ BL) (τ : AL ⊗ AR ⟶ AR ⊗ AL) (τ' : BL ⊗ BR ⟶ BR ⊗ BL) (gR : AR ⟶ BR) (gL : AL ⟶ BL)
    (hR : mR ≫ gR = (gR ⊗ₘ gR) ≫ nR) (hL : mL ≫ gL = (gL ⊗ₘ gL) ≫ nL)
    (hτ : τ ≫ (gR ⊗ₘ gL) = (gL ⊗ₘ gR) ≫ τ') :
    (twist AR AL τ ≫ (mR ⊗ₘ mL)) ≫ (gR ⊗ₘ gL) = ((gR ⊗ₘ gL) ⊗ₘ (gR ⊗ₘ gL)) ≫ twist BR BL τ' ≫ (nR ⊗ₘ nL) := by
  rw [Category.assoc, tensorHom_comp_tensorHom, hR, hL, ← tensorHom_comp_tensorHom, ← Category.assoc,
    twist_map τ τ' gR gL gR gL hτ, Category.assoc]

/-- **The product of the S-host squares is the twisted product**: `(m_D ⊗ m_A)(I ⊗ U ⊗ I)`. -/
theorem hostProd_eq_twist {DD AA : C} (mD : DD ⊗ DD ⟶ DD) (mA : AA ⊗ AA ⟶ AA) (U : AA ⊗ DD ⟶ DD ⊗ AA) :
    hostProd mD mA U = twist DD AA U ≫ (mD ⊗ₘ mA) := by
  have ex : ((DD ⊗ DD) ◁ mA) ≫ (mD ▷ AA) = (mD ▷ (AA ⊗ AA)) ≫ (DD ◁ mA) :=
    MonoidalCategory.whisker_exchange mD mA
  unfold hostProd twist
  rw [MonoidalCategory.tensorHom_def mD mA]
  calc _ = (α_ DD AA (DD ⊗ AA)).hom ≫ (DD ◁ (α_ AA DD AA).inv) ≫ (DD ◁ (U ▷ AA)) ≫ (DD ◁ (α_ DD AA AA).hom) ≫
        (α_ DD DD (AA ⊗ AA)).inv ≫ (((DD ⊗ DD) ◁ mA) ≫ (mD ▷ AA)) := rfl
    _ = _ := by
        rw [ex]
        simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
        monoidal

/-- **The splitting of a central corner is multiplicative.** -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.CentralSplit.j_mul {Z : FrobeniusAlgebra D} (S : CentralSplit Z) :
    (S.j ⊗ₘ S.j) ≫ Z.mul = S.mul ≫ S.j := by
  have hjπ : S.j ≫ (D.adjoint S.j ≫ S.j) = S.j := by rw [reassoc_of% S.iso]
  rw [MonoidalCategory.tensorHom_def]
  unfold CentralSplit.mul
  simp only [Category.assoc]
  rw [← S.central_left, MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hjπ]

/-- **The adjoint of a corner isometry with central range is multiplicative**: for an isometry `i : B → Q` carrying
products, with range the action of a central idempotent `e` of the unit acting equally on both sides of `Q`. -/
theorem corner_adj_mul {e : 𝟙_ C ⟶ 𝟙_ C} {B Q : C} {mB : B ⊗ B ⟶ B} {mQ : Q ⊗ Q ⟶ Q} (i : B ⟶ Q)
    (hiso : i ≫ D.adjoint i = 𝟙 B) (hrange : D.adjoint i ≫ i = unitLeft e Q) (hQ : UnitCommutes e Q)
    (hmul : (i ⊗ₘ i) ≫ mQ = mB ≫ i) : mQ ≫ D.adjoint i = (D.adjoint i ⊗ₘ D.adjoint i) ≫ mB := by
  have h1 : unitLeft e Q ≫ D.adjoint i = D.adjoint i := by rw [← hrange, Category.assoc, hiso, Category.comp_id]
  have hi : unitLeft e Q ≫ unitLeft e Q = unitLeft e Q := by
    rw [← hrange, Category.assoc, reassoc_of% hiso]
  calc mQ ≫ D.adjoint i = mQ ≫ unitLeft e Q ≫ D.adjoint i := by rw [h1]
    _ = (unitLeft e Q ⊗ₘ unitLeft e Q) ≫ mQ ≫ D.adjoint i := by
        rw [← reassoc_of% (unitLeft_tensorHom_mul hQ hi mQ)]
    _ = (D.adjoint i ⊗ₘ D.adjoint i) ≫ ((i ⊗ₘ i) ≫ mQ) ≫ D.adjoint i := by
        rw [← hrange, ← tensorHom_comp_tensorHom_assoc, Category.assoc]
    _ = (D.adjoint i ⊗ₘ D.adjoint i) ≫ mB := by
        rw [hmul, Category.assoc, hiso, Category.comp_id]

/-- **The corner crossing followed by the adjoints of the corner isometries is the crossing of the corners**, for a
map `Cr` whose cut by a central idempotent `e` is the corner crossing (Section 15). -/
theorem cross_corner_adj {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) {P Q A B : C} (iA : A ⟶ P) (iB : B ⟶ Q)
    (τ : A ⊗ B ⟶ B ⊗ A) (Cr : P ⊗ Q ⟶ Q ⊗ P) (hA : iA ≫ D.adjoint iA = 𝟙 A)
    (hAr : D.adjoint iA ≫ iA = unitLeft e P) (hB : iB ≫ D.adjoint iB = 𝟙 B)
    (hBr : D.adjoint iB ≫ iB = unitLeft e Q) (hQ : UnitCommutes e Q)
    (hlact : unitLeft e (P ⊗ Q) ≫ Cr = D.adjoint (iA ⊗ₘ iB) ≫ τ ≫ (iB ⊗ₘ iA)) :
    Cr ≫ (D.adjoint iB ⊗ₘ D.adjoint iA) = (D.adjoint iA ⊗ₘ D.adjoint iB) ≫ τ := by
  have h1 : unitLeft e Q ≫ D.adjoint iB = D.adjoint iB := by rw [← hBr, Category.assoc, hB, Category.comp_id]
  have h2 : unitLeft e P ≫ D.adjoint iA = D.adjoint iA := by rw [← hAr, Category.assoc, hA, Category.comp_id]
  have hcut : (D.adjoint iB ⊗ₘ D.adjoint iA) = unitLeft e (Q ⊗ P) ≫ (D.adjoint iB ⊗ₘ D.adjoint iA) := by
    rw [← unitLeft_tensor_of_commutes he hQ, tensorHom_comp_tensorHom, h1, h2]
  have hii : (iB ⊗ₘ iA) ≫ (D.adjoint iB ⊗ₘ D.adjoint iA) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, hB, hA, MonoidalCategory.id_tensorHom_id]
  rw [hcut, ← Category.assoc, ← unitLeft_natural, hlact]
  rw [Category.assoc, Category.assoc, hii, Category.comp_id, adjoint_tensorHom']

/-- **A map of tensor products commutes with the cuts by a central idempotent** on both factors, the cuts given as
projections equal to the action of `e`. -/
theorem tensor_cut_comm {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) {X Y X' Y' : C} (hX : UnitCommutes e X)
    (hY' : UnitCommutes e Y') {πX : X ⟶ X} {πY : Y ⟶ Y} {πX' : X' ⟶ X'} {πY' : Y' ⟶ Y'}
    (hπX : πX = unitLeft e X) (hπY : πY = unitLeft e Y) (hπX' : πX' = unitLeft e X') (hπY' : πY' = unitLeft e Y')
    (f : X ⊗ Y ⟶ Y' ⊗ X') : (πX ⊗ₘ πY) ≫ f = f ≫ (πY' ⊗ₘ πX') := by
  rw [hπX, hπY, hπX', hπY', unitLeft_tensor_of_commutes he hX, unitLeft_tensor_of_commutes he hY', unitLeft_natural]

/-- **A chart through two multiplicative steps is multiplicative**: for `c`, `j`, `g` with `μ c = (c ⊗ c) t₁`,
`t₁ j = (j ⊗ j) t₂`, `t₂ = μ₂` and `(g ⊗ g) μ' = μ₂ g`, the composite `c j g` carries `μ` to `μ'`. -/
theorem chart_mul_of_steps {H X₁ X₂ E : C} {μ : H ⊗ H ⟶ H} {t₁ : X₁ ⊗ X₁ ⟶ X₁} {t₂ μ₂ : X₂ ⊗ X₂ ⟶ X₂}
    {μ' : E ⊗ E ⟶ E} {c : H ⟶ X₁} {j : X₁ ⟶ X₂} {g : X₂ ⟶ E} (s1 : μ ≫ c = (c ⊗ₘ c) ≫ t₁)
    (s2 : t₁ ≫ j = (j ⊗ₘ j) ≫ t₂) (s3 : t₂ = μ₂) (s4 : (g ⊗ₘ g) ≫ μ' = μ₂ ≫ g) :
    ((c ≫ j ≫ g) ⊗ₘ (c ≫ j ≫ g)) ≫ μ' = μ ≫ c ≫ j ≫ g := by
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, s4, ← s3,
    ← reassoc_of% s2, ← reassoc_of% s1]

end SymPlGH.Evaluation.Odd.Fine
