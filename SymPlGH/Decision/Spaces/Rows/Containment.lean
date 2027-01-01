module

public import SymPlGH.Decision.Spaces.Words.Basic

/-!
# Containment in all contexts for a row table at the scalar opening

See Theorem 43.4 with the scalar initial algebra and the single summand of the unit
(Theorem 43.4; the unit has a single summand). The letters
have coordinate duals with a cup and a cap satisfying one snake identity (`LetterDuals`). The
physical maps form a family `Ph` of maps between words closed under the operations of a monoidal
linear category (`WordClosed`). The leaves of the row table are states `u a` on words `T a`, and
`RowSpan W` is the span of the states `u a ≫ A` with `A` physical (the containment through prefixes).

The states of the sweep of Theorem 43.4 are obtained from the empty state by insertions of primitive
states in gaps and by physical maps, in particular caps (`Sweep`). If the row table passes the
leaf, join and bend rows of Theorem 43.4, every state of the sweep lies in `RowSpan`
(`rows_containment`, Theorem 43.4). The proof follows Theorem 43.4: a leaf state is passed through a prefix
`P` by induction on `P` (`prefix_mem`): through one letter by unbending the bend row with the
snake identity, through a product by passing both factors. An insertion then is the join row
applied to the passed leaf and the state.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Rows

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} (D : Λ → C)

/-- **Coordinate duals of the letters** (Theorem 43.4): a dual
letter, a cup `1 → Y Y^∨` and a cap `Y^∨ Y → 1` with the snake identity at `Y`. -/
structure LetterDuals where
  /-- The dual letter. -/
  dual : Λ → Λ
  /-- The coordinate cup. -/
  cup : ∀ a, 𝟙_ C ⟶ D a ⊗ D (dual a)
  /-- The coordinate cap. -/
  cap : ∀ a, D (dual a) ⊗ D a ⟶ 𝟙_ C
  /-- The snake identity. -/
  snake : ∀ a, (λ_ (D a)).inv ≫ cup a ▷ D a ≫ (α_ _ _ _).hom ≫ D a ◁ cap a ≫ (ρ_ (D a)).hom =
    𝟙 (D a)

/-- **A family of maps between words closed under the operations of a monoidal linear
category**: the physical maps of Theorem 43.4. -/
structure WordClosed (Ph : ∀ {U V : Word Λ}, (real D U ⟶ real D V) → Prop) : Prop where
  id : ∀ U, Ph (𝟙 (real D U))
  comp : ∀ {U V W} {f : real D U ⟶ real D V} {g : real D V ⟶ real D W}, Ph f → Ph g → Ph (f ≫ g)
  tensor : ∀ {U V U' V'} {f : real D U ⟶ real D V} {g : real D U' ⟶ real D V'}, Ph f → Ph g →
    Ph (U := .tensor U U') (V := .tensor V V') (f ⊗ₘ g)
  assoc : ∀ U V W, Ph (U := .tensor (.tensor U V) W) (V := .tensor U (.tensor V W))
    (α_ (real D U) (real D V) (real D W)).hom
  assocInv : ∀ U V W, Ph (U := .tensor U (.tensor V W)) (V := .tensor (.tensor U V) W)
    (α_ (real D U) (real D V) (real D W)).inv
  leftUnitor : ∀ U, Ph (U := .tensor .empty U) (V := U) (λ_ (real D U)).hom
  leftUnitorInv : ∀ U, Ph (U := U) (V := .tensor .empty U) (λ_ (real D U)).inv
  rightUnitor : ∀ U, Ph (U := .tensor U .empty) (V := U) (ρ_ (real D U)).hom
  rightUnitorInv : ∀ U, Ph (U := U) (V := .tensor U .empty) (ρ_ (real D U)).inv

variable {D} {Ph : ∀ {U V : Word Λ}, (real D U ⟶ real D V) → Prop}

/-- A word-closed property is closed under left whiskering. -/
theorem WordClosed.whiskerLeft (h : WordClosed D Ph) (U : Word Λ) {V W : Word Λ}
    {f : real D V ⟶ real D W} (hf : Ph f) : Ph (U := .tensor U V) (V := .tensor U W) (real D U ◁ f) := by
  have := h.tensor (h.id U) hf
  rwa [id_tensorHom] at this

/-- A word-closed property is closed under right whiskering. -/
theorem WordClosed.whiskerRight (h : WordClosed D Ph) {V W : Word Λ} {f : real D V ⟶ real D W}
    (hf : Ph f) (U : Word Λ) : Ph (U := .tensor V U) (V := .tensor W U) (f ▷ real D U) := by
  have := h.tensor hf (h.id U)
  rwa [tensorHom_id] at this

variable {ι : Type} (T : ι → Word Λ) (u : ∀ a, 𝟙_ C ⟶ real D (T a))

variable (Ph) in
/-- **The span of the containment through prefixes**: states `u a ≫ A` with `A` physical. -/
def RowSpan (W : Word Λ) : Submodule ℂ (𝟙_ C ⟶ real D W) :=
  Submodule.span ℂ {f | ∃ a, ∃ A : real D (T a) ⟶ real D W, Ph A ∧ f = u a ≫ A}

variable (Ph) in
/-- **Passage of a leaf through a prefix**: the maps `D_b (u_b 1_P)` with `D_b` physical, in the
span of which (Theorem 43.4) places `1_P u_a`. -/
def PassSpan (P : Word Λ) (a : ι) : Submodule ℂ (real D P ⟶ real D P ⊗ real D (T a)) :=
  Submodule.span ℂ {g | ∃ b, ∃ Db : real D (.tensor (T b) P) ⟶ real D (.tensor P (T a)),
    Ph Db ∧ g = (λ_ (real D P)).inv ≫ u b ▷ real D P ≫ Db}

/-- A linear map sending generators into a submodule sends the span into it. -/
theorem map_span_mem {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (L : M →ₗ[ℂ] N) {S : Set M} {Q : Submodule ℂ N} (h : ∀ x ∈ S, L x ∈ Q) {x : M}
    (hx : x ∈ Submodule.span ℂ S) : L x ∈ Q :=
  (Submodule.span_le.2 h : Submodule.span ℂ S ≤ Q.comap L) hx

/-- Postcomposition as a linear map. -/
def postL {X Y Z : C} (g : Y ⟶ Z) : (X ⟶ Y) →ₗ[ℂ] (X ⟶ Z) where
  toFun f := f ≫ g
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := Linear.smul_comp _ _ _ _ _ _

/-- Precomposition as a linear map. -/
def preL {X Y Z : C} (f : X ⟶ Y) : (Y ⟶ Z) →ₗ[ℂ] (X ⟶ Z) where
  toFun g := f ≫ g
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := Linear.comp_smul _ _ _ _ _ _

/-- Left whiskering as a linear map. -/
def wlL (X : C) {Y Z : C} : (Y ⟶ Z) →ₗ[ℂ] (X ⊗ Y ⟶ X ⊗ Z) where
  toFun f := X ◁ f
  map_add' _ _ := MonoidalPreadditive.whiskerLeft_add _ _
  map_smul' _ _ := MonoidalLinear.whiskerLeft_smul _ _ _

/-- Right whiskering as a linear map. -/
def wrL {Y Z : C} (X : C) : (Y ⟶ Z) →ₗ[ℂ] (Y ⊗ X ⟶ Z ⊗ X) where
  toFun f := f ▷ X
  map_add' _ _ := MonoidalPreadditive.add_whiskerRight _ _
  map_smul' _ _ := MonoidalLinear.smul_whiskerRight _ _ _

variable {T u}

/-- **Physical maps act on `RowSpan`.** -/
theorem RowSpan.comp_mem (h : WordClosed D Ph) {U V : Word Λ} {f : 𝟙_ C ⟶ real D U}
    (hf : f ∈ RowSpan Ph T u U) {g : real D U ⟶ real D V} (hg : Ph g) :
    f ≫ g ∈ RowSpan Ph T u V := by
  refine map_span_mem (postL g) (fun x hx => ?_) hf
  obtain ⟨a, A, hA, rfl⟩ := hx
  exact Submodule.subset_span ⟨a, A ≫ g, h.comp hA hg, by simp [postL]⟩

/-- **Physical maps act on `PassSpan`.** -/
theorem PassSpan.comp_mem (h : WordClosed D Ph) {P : Word Λ} {a a' : ι}
    {f : real D P ⟶ real D P ⊗ real D (T a)} (hf : f ∈ PassSpan Ph T u P a)
    {g : real D (.tensor P (T a)) ⟶ real D (.tensor P (T a'))} (hg : Ph g) :
    f ≫ g ∈ PassSpan Ph T u P a' := by
  refine map_span_mem (postL g) (fun x hx => ?_) hf
  obtain ⟨b, Db, hDb, rfl⟩ := hx
  exact Submodule.subset_span ⟨b, Db ≫ g, h.comp hDb hg, by simp [postL]⟩

variable (Du : LetterDuals D)

/-- **The bend row unbent** (Theorem 43.4: for one letter the last test is multiplied on the right by `j(p)`
and capped by `Y^∨ Y`): the snake identity turns the bent state `(1_Y u_a 1_{Y^∨}) cup_Y` into `1_Y u_a`. -/
theorem unbend (y : Λ) {Z : C} (w : 𝟙_ C ⟶ Z) :
    (λ_ (D y)).inv ≫ (Du.cup y ≫ D y ◁ ((λ_ (D (Du.dual y))).inv ≫ w ▷ D (Du.dual y))) ▷ D y ≫
      (α_ (D y) (Z ⊗ D (Du.dual y)) (D y)).hom ≫ D y ◁ (α_ Z (D (Du.dual y)) (D y)).hom ≫
        D y ◁ (Z ◁ Du.cap y) ≫ D y ◁ (ρ_ Z).hom =
      (ρ_ (D y)).inv ≫ D y ◁ w := by
  have inner : (λ_ (D (Du.dual y) ⊗ D y)).inv ≫ w ▷ (D (Du.dual y) ⊗ D y) ≫ Z ◁ Du.cap y ≫
      (ρ_ Z).hom = Du.cap y ≫ w := by
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, rightUnitor_naturality,
      ← unitors_equal, Iso.inv_hom_id_assoc]
  have hsn : (λ_ (D y)).inv ≫ Du.cup y ▷ D y ≫ (α_ _ _ _).hom ≫ D y ◁ Du.cap y = (ρ_ (D y)).inv := by
    rw [← Category.comp_id ((λ_ (D y)).inv ≫ Du.cup y ▷ D y ≫ (α_ _ _ _).hom ≫ D y ◁ Du.cap y),
      ← (ρ_ (D y)).hom_inv_id]
    simp only [Category.assoc]
    rw [reassoc_of% (Du.snake y)]
  calc _ = (λ_ (D y)).inv ≫ Du.cup y ▷ D y ≫ (α_ _ _ _).hom ≫
        D y ◁ ((λ_ (D (Du.dual y) ⊗ D y)).inv ≫ w ▷ (D (Du.dual y) ⊗ D y) ≫ Z ◁ Du.cap y ≫
          (ρ_ Z).hom) := by monoidal
    _ = (ρ_ (D y)).inv ≫ D y ◁ w := by
      rw [inner, MonoidalCategory.whiskerLeft_comp, ← hsn]
      simp only [Category.assoc]

variable (Ph) in
include Du in
/-- **Passing a leaf through a prefix** (Theorem 43.4: for `P=YP'` one takes `p=y⊗p'` and applies the identity
first to `p'`, tensoring the maps on the left with identity on `F(Y)`): `1_P u_a` lies in the span of the
`D_b (u_b 1_P)`. -/
theorem prefix_mem (h : WordClosed D Ph) (hcap : ∀ y, Ph (U := .tensor (.letter (Du.dual y)) (.letter y))
      (V := .empty) (Du.cap y))
    (bend : ∀ y a, Du.cup y ≫ D y ◁ ((λ_ (D (Du.dual y))).inv ≫ u a ▷ D (Du.dual y)) ∈
      RowSpan Ph T u (.tensor (.letter y) (.tensor (T a) (.letter (Du.dual y))))) :
    ∀ (P : Word Λ) (a : ι), (ρ_ (real D P)).inv ≫ real D P ◁ u a ∈ PassSpan Ph T u P a
  | .empty, a => by
    refine Submodule.subset_span ⟨a, (ρ_ (real D (T a))).hom ≫ (λ_ (real D (T a))).inv,
      h.comp (h.rightUnitor _) (h.leftUnitorInv _), ?_⟩
    show (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ u a = (λ_ (𝟙_ C)).inv ≫ u a ▷ 𝟙_ C ≫ _
    rw [← unitors_inv_equal, ← leftUnitor_inv_naturality, rightUnitor_naturality_assoc,
      ← unitors_equal, Iso.inv_hom_id_assoc]
  | .letter y, a => by
    let Kc : real D (.tensor (.tensor (.letter y) (.tensor (T a) (.letter (Du.dual y)))) (.letter y)) ⟶
        real D (.tensor (.letter y) (T a)) :=
      (α_ (D y) (real D (T a) ⊗ D (Du.dual y)) (D y)).hom ≫ D y ◁ (α_ _ (D (Du.dual y)) (D y)).hom ≫
        D y ◁ (real D (T a) ◁ Du.cap y) ≫ D y ◁ (ρ_ (real D (T a))).hom
    have hK : Ph Kc :=
      h.comp (h.assoc (.letter y) (.tensor (T a) (.letter (Du.dual y))) (.letter y))
        (h.comp (h.whiskerLeft (.letter y) (h.assoc (T a) (.letter (Du.dual y)) (.letter y)))
          (h.comp (h.whiskerLeft (.letter y) (h.whiskerLeft (T a) (hcap y)))
            (h.whiskerLeft (.letter y) (h.rightUnitor (T a)))))
    let L := preL (Z := real D (.tensor (.letter y) (T a))) (λ_ (D y)).inv ∘ₗ
      (postL (X := 𝟙_ C ⊗ D y) Kc ∘ₗ wrL (D y))
    have key := map_span_mem L (Q := PassSpan Ph T u (.letter y) a) (fun x hx => ?_) (bend y a)
    · have e := unbend Du y (u a)
      simp only [L, LinearMap.comp_apply, preL, postL, wrL, LinearMap.coe_mk, AddHom.coe_mk, Kc] at key
      exact e ▸ key
    · obtain ⟨b, B, hB, rfl⟩ := hx
      refine Submodule.subset_span ⟨b, B ▷ D y ≫ Kc, h.comp (h.whiskerRight hB _) hK, ?_⟩
      simp [L, preL, postL, wrL]
  | .tensor P₁ P₂, a => by
    have h₂ := prefix_mem h hcap bend P₂ a
    have e : (ρ_ (real D P₁ ⊗ real D P₂)).inv ≫ (real D P₁ ⊗ real D P₂) ◁ u a =
        real D P₁ ◁ ((ρ_ (real D P₂)).inv ≫ real D P₂ ◁ u a) ≫ (α_ _ _ _).inv := by monoidal
    show _ ∈ PassSpan Ph T u (.tensor P₁ P₂) a
    rw [show (ρ_ (real D (.tensor P₁ P₂))).inv ≫ real D (.tensor P₁ P₂) ◁ u a =
      (ρ_ (real D P₁ ⊗ real D P₂)).inv ≫ (real D P₁ ⊗ real D P₂) ◁ u a from rfl, e]
    refine map_span_mem (postL (α_ _ _ _).inv ∘ₗ wlL (real D P₁)) (fun x hx => ?_) h₂
    obtain ⟨b, Db, hDb, rfl⟩ := hx
    have h₁ := prefix_mem h hcap bend P₁ b
    have e2 : real D P₁ ◁ ((λ_ (real D P₂)).inv ≫ u b ▷ real D P₂ ≫ Db) ≫ (α_ _ _ _).inv =
        ((ρ_ (real D P₁)).inv ≫ real D P₁ ◁ u b) ▷ real D P₂ ≫ (α_ _ _ _).hom ≫
          real D P₁ ◁ Db ≫ (α_ _ _ _).inv := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      monoidal
    simp only [LinearMap.comp_apply, postL, wlL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [e2]
    refine map_span_mem (postL ((α_ _ _ _).hom ≫ real D P₁ ◁ Db ≫ (α_ _ _ _).inv) ∘ₗ
      wrL (real D P₂)) (fun x hx => ?_) h₁
    obtain ⟨c, Dc, hDc, rfl⟩ := hx
    refine Submodule.subset_span ⟨c, (α_ _ _ _).inv ≫ Dc ▷ real D P₂ ≫ (α_ _ _ _).hom ≫
        real D P₁ ◁ Db ≫ (α_ _ _ _).inv,
      h.comp (h.assocInv (T c) P₁ P₂) (h.comp (h.whiskerRight hDc P₂) (h.comp
        (h.assoc P₁ (T b) P₂) (h.comp (h.whiskerLeft P₁ hDb) (h.assocInv P₁ P₂ (T a))))), ?_⟩
    simp only [LinearMap.comp_apply, postL, wrL, LinearMap.coe_mk, AddHom.coe_mk,
      comp_whiskerRight, Category.assoc]
    show _ = (λ_ (real D P₁ ⊗ real D P₂)).inv ≫ u c ▷ (real D P₁ ⊗ real D P₂) ≫ _
    monoidal

variable (prims : ∀ W : Word Λ, Set (𝟙_ C ⟶ real D W))

variable (Ph) in
/-- **The states of the sweep** of Theorem 43.4: from the empty state by insertions of primitive states
in arbitrary gaps and by physical maps (caps and changes of bracketing). -/
inductive Sweep : ∀ W : Word Λ, (𝟙_ C ⟶ real D W) → Prop
  | empty : Sweep .empty (𝟙 (𝟙_ C))
  | insert {P Q X : Word Λ} {f : 𝟙_ C ⟶ real D P ⊗ real D Q} {σ : 𝟙_ C ⟶ real D X} :
      Sweep (.tensor P Q) f → σ ∈ prims X →
        Sweep (.tensor P (.tensor X Q)) (f ≫ real D P ◁ ((λ_ (real D Q)).inv ≫ σ ▷ real D Q))
  | post {U V : Word Λ} {f : 𝟙_ C ⟶ real D U} {g : real D U ⟶ real D V} :
      Sweep U f → Ph g → Sweep V (f ≫ g)

variable (Ph) in
include Du in
/-- **Insertion of a leaf into a gap of a state of `RowSpan`** (Theorem 43.4, with the join row). -/
theorem insert_leaf_mem (h : WordClosed D Ph)
    (hcap : ∀ y, Ph (U := .tensor (.letter (Du.dual y)) (.letter y)) (V := .empty) (Du.cap y))
    (join : ∀ b c, (λ_ (𝟙_ C)).inv ≫ (u b ⊗ₘ u c) ∈ RowSpan Ph T u (.tensor (T b) (T c)))
    (bend : ∀ y a, Du.cup y ≫ D y ◁ ((λ_ (D (Du.dual y))).inv ≫ u a ▷ D (Du.dual y)) ∈
      RowSpan Ph T u (.tensor (.letter y) (.tensor (T a) (.letter (Du.dual y)))))
    {P Q : Word Λ} {f : 𝟙_ C ⟶ real D P ⊗ real D Q} (hf : f ∈ RowSpan Ph T u (.tensor P Q)) (a : ι) :
    f ≫ real D P ◁ ((λ_ (real D Q)).inv ≫ u a ▷ real D Q) ∈
      RowSpan Ph T u (.tensor P (.tensor (T a) Q)) := by
  have e : real D P ◁ ((λ_ (real D Q)).inv ≫ u a ▷ real D Q) =
      ((ρ_ (real D P)).inv ≫ real D P ◁ u a) ▷ real D Q ≫ (α_ _ _ _).hom := by monoidal
  rw [e]
  refine map_span_mem (postL (((ρ_ (real D P)).inv ≫ real D P ◁ u a) ▷ real D Q ≫ (α_ _ _ _).hom))
    (fun x hx => ?_) hf
  obtain ⟨j, A, hA, rfl⟩ := hx
  show (u j ≫ A) ≫ _ ∈ _
  refine map_span_mem (preL (u j ≫ A) ∘ₗ postL (α_ _ _ _).hom ∘ₗ wrL (real D Q)) (fun x hx => ?_)
    (prefix_mem Ph Du h hcap bend P a)
  obtain ⟨b, Db, hDb, rfl⟩ := hx
  have eq : (u j ≫ A) ≫ ((λ_ (real D P)).inv ≫ u b ▷ real D P ≫ Db) ▷ real D Q ≫ (α_ _ _ _).hom =
      ((λ_ (𝟙_ C)).inv ≫ (u b ⊗ₘ u j)) ≫ (real D (T b) ◁ A ≫ (α_ _ _ _).inv ≫ Db ▷ real D Q ≫
        (α_ _ _ _).hom) := by
    rw [tensorHom_def]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    monoidal
  simp only [LinearMap.comp_apply, preL, postL, wrL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show (u j ≫ A) ≫ ((λ_ (real D P)).inv ≫ u b ▷ real D P ≫ Db) ▷ real D Q ≫ (α_ _ _ _).hom =
    _ from eq]
  exact RowSpan.comp_mem h (join b j) (h.comp (h.whiskerLeft (T b) hA) (h.comp
    (h.assocInv (T b) P Q) (h.comp (h.whiskerRight hDb Q) (h.assoc P (T a) Q))))

variable (Ph) in
include Du in
/-- **Containment in all contexts** (Theorem 43.4 at the scalar opening): if the leaf, join and bend
rows of Theorem 43.4, hold, every state of the sweep is a sum of physical maps after leaves. -/
theorem rows_containment (h : WordClosed D Ph)
    (hcap : ∀ y, Ph (U := .tensor (.letter (Du.dual y)) (.letter y)) (V := .empty) (Du.cap y))
    (hempty : 𝟙 (𝟙_ C) ∈ RowSpan Ph T u .empty)
    (leaf : ∀ X, ∀ σ ∈ prims X, σ ∈ RowSpan Ph T u X)
    (join : ∀ b c, (λ_ (𝟙_ C)).inv ≫ (u b ⊗ₘ u c) ∈ RowSpan Ph T u (.tensor (T b) (T c)))
    (bend : ∀ y a, Du.cup y ≫ D y ◁ ((λ_ (D (Du.dual y))).inv ≫ u a ▷ D (Du.dual y)) ∈
      RowSpan Ph T u (.tensor (.letter y) (.tensor (T a) (.letter (Du.dual y)))))
    {W : Word Λ} {f : 𝟙_ C ⟶ real D W} (hf : Sweep Ph prims W f) : f ∈ RowSpan Ph T u W := by
  induction hf with
  | empty => exact hempty
  | @insert P Q X f σ _ hσ ih =>
    refine map_span_mem (preL f ∘ₗ wlL (real D P) ∘ₗ preL (λ_ (real D Q)).inv ∘ₗ wrL (real D Q))
      (fun x hx => ?_) (leaf X σ hσ)
    obtain ⟨a, B, hB, rfl⟩ := hx
    simp only [LinearMap.comp_apply, preL, wlL, wrL, LinearMap.coe_mk, AddHom.coe_mk,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    have := RowSpan.comp_mem h (insert_leaf_mem Ph Du h hcap join bend ih a)
      (h.whiskerLeft P (h.whiskerRight hB Q))
    simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using this
  | post _ hg ih => exact RowSpan.comp_mem h ih hg

end SymPlGH.Decision.Rows
