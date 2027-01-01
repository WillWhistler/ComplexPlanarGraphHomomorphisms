module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.ChainDuality

/-!
# The self-duality of the lift detectors (Section 44)

Section 44 (just the detector `X = Z_P` and its dual are used; the
conjugate passages and their cups and caps are the restricted genuine mates of Lemma 15.16).

A lift `X` on the chain word `Pⁿ` whose range projection is its own mate under the Frobenius cup of `Pⁿ`
(`SelfMate`) is self-dual: the Frobenius cup and cap of `Pⁿ`, cut by the inclusion of `X`, are a cup and
a cap of `X` (`liftCup`, `liftCap`, snakes from `retract_zig`, `retract_zag`). They satisfy the naturality equation for
every detector (`liftCup_natural`, `liftCap_natural`): the cup and cap of `Pⁿ` are built from the products
and units of the chain, and the inclusion of `X` is natural.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory MonoidalCategory

variable {E : Type*} [Category E] [MonoidalCategory E] [Preadditive E] [Linear ℂ E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] {e : SymPlGH.MonoidalDagger E}
variable {Y : DetectorPassage e}

/-- Naturality passes to inverses of isomorphisms. -/
theorem natural_inv {A B : E} (f : A ≅ B) (h : Y.Natural f.hom) : Y.Natural f.inv := by
  unfold Natural at *
  calc Y.obj ◁ f.inv ≫ Y.pass A = Y.obj ◁ f.inv ≫ Y.pass A ≫ (f.hom ≫ f.inv) ▷ Y.obj := by simp
    _ = Y.obj ◁ f.inv ≫ (Y.pass A ≫ f.hom ▷ Y.obj) ≫ f.inv ▷ Y.obj := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = Y.obj ◁ f.inv ≫ (Y.obj ◁ f.hom ≫ Y.pass B) ≫ f.inv ▷ Y.obj := by rw [← h]
    _ = Y.pass B ≫ f.inv ▷ Y.obj := by
        rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Every detector is natural for inverse associators. -/
theorem natural_associator_inv (A B C' : E) : Y.Natural (α_ A B C').inv :=
  natural_inv _ (natural_associator A B C')

/-- Every detector is natural for inverse left unitors. -/
theorem natural_leftUnitor_inv (A : E) : Y.Natural (λ_ A).inv := natural_inv _ (natural_leftUnitor A)

/-- Every detector is natural for inverse right unitors. -/
theorem natural_rightUnitor_inv (A : E) : Y.Natural (ρ_ A).inv :=
  natural_inv _ (natural_rightUnitor A)

/-- Nested cups of natural cups are natural. -/
theorem natural_nestCup {X₁ Y₁ X₂ Y₂ : E} {η₁ : 𝟙_ E ⟶ X₁ ⊗ Y₁} {η₂ : 𝟙_ E ⟶ X₂ ⊗ Y₂}
    (h₁ : Y.Natural η₁) (h₂ : Y.Natural η₂) :
    Y.Natural (SymPlGH.Evaluation.Odd.Detectors.nestCup η₁ η₂) := by
  unfold SymPlGH.Evaluation.Odd.Detectors.nestCup
  exact natural_comp h₁ (natural_comp (natural_whiskerLeft _ (natural_comp (natural_leftUnitor_inv _)
    (natural_whiskerRight h₂ _))) (natural_comp (natural_whiskerLeft _ (natural_associator _ _ _))
      (natural_associator_inv _ _ _)))

/-- Nested caps of natural caps are natural. -/
theorem natural_nestCap {X₁ Y₁ X₂ Y₂ : E} {ε₁ : Y₁ ⊗ X₁ ⟶ 𝟙_ E} {ε₂ : Y₂ ⊗ X₂ ⟶ 𝟙_ E}
    (h₁ : Y.Natural ε₁) (h₂ : Y.Natural ε₂) :
    Y.Natural (SymPlGH.Evaluation.Odd.Detectors.nestCap ε₁ ε₂) := by
  unfold SymPlGH.Evaluation.Odd.Detectors.nestCap
  exact natural_comp (natural_associator _ _ _) (natural_comp
    (natural_whiskerLeft _ (natural_associator_inv _ _ _)) (natural_comp
      (natural_whiskerLeft _ (natural_whiskerRight h₁ _)) (natural_comp
        (natural_whiskerLeft _ (natural_leftUnitor _)) h₂)))

end SymPlGH.Decision.Spaces.Pair.DetectorPassage

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.DetectorPassage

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
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- The word detector of `y`. -/
abbrev wdet (y : Ξ) : DetectorPassage (AWords.dagger d (lobj X)) :=
  aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr y))) ((liftFamily real ru X hru fix hut law).letters y)

include hru fix hut law in
/-- The lift detectors are natural for the multiplication of the chain word. -/
theorem wordChain_mul_natural (b : Pk) (y : Ξ) :
    (wdet real ru X hru fix hut law y).Natural (wordChain (d := d) X b).mul :=
  (liftFamily real ru X hru fix hut law).wordNatural_of_state
    (U := .tensor (.of (Sum.inr (Sum.inl b))) (.of (Sum.inr (Sum.inl b)))) (V := .of (Sum.inr (Sum.inl b)))
    (S b).probe.mul (unit_tensor_mul (S b).probe)
    (DetectorFamily.realize_actual (side_mul_actual _)) y

include hru fix hut law in
/-- The lift detectors are natural for the unit of the chain word. -/
theorem wordChain_unit_natural (b : Pk) (y : Ξ) :
    (wdet real ru X hru fix hut law y).Natural (wordChain (d := d) X b).unit :=
  (liftFamily real ru X hru fix hut law).wordNatural_of_state (U := .unit) (V := .of (Sum.inr (Sum.inl b)))
    (S b).probe.unit (Category.id_comp _) (DetectorFamily.realize_actual (side_unit_actual _)) y

include hru fix hut law in
/-- The lift detectors are natural for the chain cups. -/
theorem wcup_natural (b : Pk) (y : Ξ) : ∀ n, (wdet real ru X hru fix hut law y).Natural (wcup (d := d) X b n)
  | 0 => natural_leftUnitor_inv _
  | n + 1 => natural_nestCup (natural_comp (wordChain_unit_natural real ru X hru fix hut law b y)
      (natural_adjoint (wordChain_mul_natural real ru X hru fix hut law b y))) (wcup_natural b y n)

include hru fix hut law in
/-- The lift detectors are natural for the chain caps. -/
theorem wcap_natural (b : Pk) (y : Ξ) : ∀ n, (wdet real ru X hru fix hut law y).Natural (wcap (d := d) X b n)
  | 0 => natural_leftUnitor _
  | n + 1 => natural_nestCap (natural_comp (wordChain_mul_natural real ru X hru fix hut law b y)
      (natural_adjoint (wordChain_unit_natural real ru X hru fix hut law b y))) (wcap_natural b y n)

/-- Every detector is natural for the chain shifts. -/
theorem wshift_natural (b : Pk) (Y : DetectorPassage (AWords.dagger d (lobj X))) :
    ∀ n, Y.Natural (wshift X b n).hom
  | 0 => natural_comp (natural_leftUnitor _) (natural_rightUnitor_inv _)
  | n + 1 => natural_comp (natural_associator _ _ _) (natural_whiskerLeft _ (wshift_natural b Y n))

/-- Every detector is natural for the reversal isomorphisms. -/
theorem wrevIso_natural (b : Pk) (Y : DetectorPassage (AWords.dagger d (lobj X))) :
    ∀ n, Y.Natural (wrevIso X b n).hom
  | 0 => natural_id _
  | n + 1 => natural_comp (natural_whiskerRight (wrevIso_natural b Y n) _) (wshift_natural X b Y n)

include hru fix hut law in
/-- The lift detectors are natural for the powers of the chain cups. -/
theorem wcupPow_natural (b : Pk) (n : ℕ) (y : Ξ) :
    (wdet real ru X hru fix hut law y).Natural (wcupPow (d := d) X b n) :=
  natural_comp (wcup_natural real ru X hru fix hut law b y n)
    (natural_whiskerLeft _ (wrevIso_natural X b _ n))

include hru fix hut law in
/-- The lift detectors are natural for the powers of the chain caps. -/
theorem wcapPow_natural (b : Pk) (n : ℕ) (y : Ξ) :
    (wdet real ru X hru fix hut law y).Natural (wcapPow (d := d) X b n) :=
  natural_comp (natural_whiskerRight (natural_inv _ (wrevIso_natural X b _ n)) _)
    (wcap_natural real ru X hru fix hut law b y n)

/-! ### The cups and caps of the lifts -/

/-- The lift `x` as a letter of the ambient. -/
abbrev xW (x : Ξ) : AWords (lobj X) := FreeMonoidalCategory.of (Sum.inr (Sum.inr x))

/-- The inclusion of the lift `x` into its chain word. -/
def liftIncl (x : Ξ) : xW X x ⟶ pwW X (side x) (X x).n :=
  InducedCategory.homMk ((X x).incl ≫ powRead X (side x) (X x).n)

/-- The inclusion of a lift into its chain word is an isometry. -/
theorem liftIncl_iso (x : Ξ) :
    liftIncl X x ≫ (AWords.dagger d (lobj X)).adjoint (liftIncl X x) = 𝟙 _ := by
  ext
  change ((X x).incl ≫ powRead X _ _) ≫ d.adjoint ((X x).incl ≫ powRead X _ _) = 𝟙 _
  rw [adjoint_comp', Category.assoc, ← Category.assoc (powRead X _ _), powRead_iso,
    Category.id_comp, (X x).incl_iso]

include hru fix hut law in
/-- The lift detectors are natural for the inclusions of the lifts. -/
theorem liftIncl_natural (x y : Ξ) : (wdet real ru X hru fix hut law y).Natural (liftIncl X x) := by
  refine (liftFamily real ru X hru fix hut law).wordNatural_of_state (U := .of (Sum.inr (Sum.inr x)))
    (V := powWord (side x) (X x).n) ((X x).incl ≫ powRead X (side x) (X x).n) ?_
    (DetectorFamily.realize_actual (act.comp_mem (X x).incl_actual (powRead_actual X _ _))) y
  change ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫ (X x).incl ≫ powRead X _ _ = _
  rw [rstate_powWord real ru X hru fix, ← Category.assoc, lstate_incl X fix]

/-- **The range projection of a lift is its own mate** under the Frobenius cup of its chain word
(Section 15 under the Frobenius duality: the total-zero projection is closed under the reversal of
grades). -/
def SelfMate : Prop := ∀ x, wcupPow (d := d) X (side x) (X x).n ≫
    ((AWords.dagger d (lobj X)).adjoint (liftIncl X x) ≫ liftIncl X x) ▷ _ =
  wcupPow (d := d) X (side x) (X x).n ≫
    _ ◁ ((AWords.dagger d (lobj X)).adjoint (liftIncl X x) ≫ liftIncl X x)

/-- **The cup of a lift**: the Frobenius cup of its chain word cut by its inclusion. -/
def liftCup (x : Ξ) : 𝟙_ (AWords (lobj X)) ⟶
    xW X x ⊗ xW X x :=
  wcupPow (d := d) X (side x) (X x).n ≫
    ((AWords.dagger d (lobj X)).adjoint (liftIncl X x) ⊗ₘ (AWords.dagger d (lobj X)).adjoint (liftIncl X x))

/-- **The cap of a lift**: the Frobenius cap of its chain word cut by its inclusion. -/
def liftCap (x : Ξ) :
    xW X x ⊗ xW X x ⟶
      𝟙_ (AWords (lobj X)) :=
  (liftIncl X x ⊗ₘ liftIncl X x) ≫ wcapPow (d := d) X (side x) (X x).n

/-- The cups and caps of the lifts satisfy the zig snake identity. -/
theorem liftCup_zig (mate : SelfMate (d := d) X) (x : Ξ) :
    xW X x ◁ liftCup (d := d) X x ≫ (α_ _ _ _).inv ≫
      liftCap (d := d) X x ▷ xW X x = (ρ_ _).hom ≫ (λ_ _).inv :=
  retract_zig _ _ (liftIncl X x) _ (liftIncl X x) _ (wcupPow_zig X _ _) (liftIncl_iso X x) (mate x)

/-- The cups and caps of the lifts satisfy the zag snake identity. -/
theorem liftCup_zag (mate : SelfMate (d := d) X) (x : Ξ) :
    liftCup (d := d) X x ▷ xW X x ≫ (α_ _ _ _).hom ≫
      xW X x ◁ liftCap (d := d) X x = (λ_ _).hom ≫ (ρ_ _).inv :=
  retract_zag _ _ (liftIncl X x) _ (liftIncl X x) _ (wcupPow_zag X _ _) (liftIncl_iso X x) (mate x)

include hru fix hut law in
/-- The lift detectors are natural for the cups of the lifts. -/
theorem liftCup_natural (x y : Ξ) : (wdet real ru X hru fix hut law y).Natural (liftCup (d := d) X x) :=
  natural_comp (wcupPow_natural real ru X hru fix hut law _ _ y)
    (natural_tensorHom (natural_adjoint (liftIncl_natural real ru X hru fix hut law x y))
      (natural_adjoint (liftIncl_natural real ru X hru fix hut law x y)))

include hru fix hut law in
/-- The lift detectors are natural for the caps of the lifts. -/
theorem liftCap_natural (x y : Ξ) : (wdet real ru X hru fix hut law y).Natural (liftCap (d := d) X x) :=
  natural_comp (natural_tensorHom (liftIncl_natural real ru X hru fix hut law x y)
      (liftIncl_natural real ru X hru fix hut law x y))
    (wcapPow_natural real ru X hru fix hut law _ _ y)

end SymPlGH.Evaluation.Odd.Detectors.Alpha
