module

public import SymPlGH.Evaluation.Structural.OpenedFusionReadings
public import SymPlGH.Evaluation.Structural.CodedPoints

/-!
# Point-conditioned diagrams on a unit component have finite type

Section 17 on a unit component of the first opening. A library of
actual maps of ranges with finitely many rays at every boundary (`CodeLibrary`), the opened
points and the coproduct of the code, which copies every opened point (`PointCopy`), form a point
library on the component (`componentPointLibrary`). The cup table and the Gram table of the
fusion argument are reads of closed coded families (`cupRead_coded`, `gramRead_coded`), so their
pointwise powers have finitely many rays.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames

/-- **A library of actual maps of ranges with finite type** (for Lemma 17.15): a
class of maps of ranges closed under composition, whiskering, the structural isomorphisms, the
braiding and scalars, containing the reader, the coproduct of the code, COPY, the cup of the
strand and their adjoints, with finitely many rays at every boundary. -/
structure CodeLibrary {F₁ : Alphabet Unit} (Φ : TypedFamily F₁)
    (Kin : Structural.CodeOpeningInput Φ.passage)
    (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) where
  mem : ∀ {X Y : Φ.Ranges}, (X ⟶ Y) → Prop
  comp : ∀ {X Y Z : Φ.Ranges} {f : X ⟶ Y} {g : Y ⟶ Z}, mem f → mem g → mem (f ≫ g)
  whiskerLeft : ∀ (W : Φ.Ranges) {X Y : Φ.Ranges} {f : X ⟶ Y}, mem f → mem (W ◁ f)
  whiskerRight : ∀ {X Y : Φ.Ranges} {f : X ⟶ Y}, mem f → ∀ W : Φ.Ranges, mem (f ▷ W)
  smul : ∀ {X Y : Φ.Ranges} (c : ℂ) {f : X ⟶ Y}, mem f → mem (c • f)
  associator_hom : ∀ X Y Z : Φ.Ranges, mem (α_ X Y Z).hom
  associator_inv : ∀ X Y Z : Φ.Ranges, mem (α_ X Y Z).inv
  leftUnitor_hom : ∀ X : Φ.Ranges, mem (λ_ X).hom
  leftUnitor_inv : ∀ X : Φ.Ranges, mem (λ_ X).inv
  rightUnitor_inv : ∀ X : Φ.Ranges, mem (ρ_ X).inv
  braiding : ∀ X Y : Φ.Ranges, mem (β_ X Y).hom
  reader : mem (readerRange Φ Kin)
  comul : mem (Φ.rangeDagger.adjoint (mulRange Φ Kin))
  copy : mem (strandCopy Φ copy_mem)
  copy_adjoint : mem (Φ.rangeDagger.adjoint (strandCopy Φ copy_mem))
  cup : mem (strandCup Φ)
  cup_adjoint : mem (Φ.rangeDagger.adjoint (strandCup Φ))
  finite : ∀ X Y : Φ.Ranges, (projectiveRay ℂ '' {f : X ⟶ Y | mem f}).Finite

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance ftyInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance ftyInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance ftyInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance ftyInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

/-- Passing to the component preserves composition. -/
theorem inC_comp {X Y Z : Φ.Ranges} (f : X ⟶ Y) (g : Y ⟶ Z) :
    K.inC χ (f ≫ g) = K.inC χ f ≫ K.inC χ g := by
  unfold inC
  rw [Functor.map_comp, Functor.map_comp]

/-- Passing to the component preserves right whiskering. -/
theorem inC_whiskerRight {X Y : Φ.Ranges} (f : X ⟶ Y) (W : Φ.Ranges) :
    K.inC χ (f ▷ W) = K.inC χ f ▷ K.rc χ W :=
  congrArg (toComponent χ).map (rightWhisker_source (I := centralImage K.J) (F := K.fib) W f).symm

/-- Passing to the component preserves left whiskering. -/
theorem inC_whiskerLeft (W : Φ.Ranges) {X Y : Φ.Ranges} (f : X ⟶ Y) :
    K.inC χ (W ◁ f) = K.rc χ W ◁ K.inC χ f :=
  congrArg (toComponent χ).map (leftWhisker_source K.J (F := K.fib) W f).symm

/-- Passing to the component preserves sums. -/
theorem inC_add {X Y : Φ.Ranges} (f g : X ⟶ Y) : K.inC χ (f + g) = K.inC χ f + K.inC χ g := by
  unfold inC
  rw [Functor.map_add, Functor.map_add]

variable {copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))}
  (L : CodeLibrary Φ Kin copy_mem)

/-- The range underlying an object of the component. -/
def asR (P : K.Component χ) : Φ.Ranges := P.as

/-- The library maps on the component. -/
def memC {P Q : K.Component χ} (u : P ⟶ Q) : Prop :=
  ∃ (X Y : Φ.Ranges) (f : X ⟶ Y) (hX : K.rc χ X = P) (hY : K.rc χ Y = Q),
    L.mem f ∧ u = eqToHom hX.symm ≫ K.inC χ f ≫ eqToHom hY

/-- Library maps pass to library maps of the component. -/
theorem memC_inC {X Y : Φ.Ranges} {f : X ⟶ Y} (hf : L.mem f) : K.memC χ L (K.inC χ f) :=
  ⟨X, Y, f, rfl, rfl, hf, by simp⟩

/-- A library map of the component comes from a library map of the ranges. -/
theorem memC_elim {X Y : Φ.Ranges} {u : K.rc χ X ⟶ K.rc χ Y} (h : K.memC χ L u) :
    ∃ f : X ⟶ Y, L.mem f ∧ u = K.inC χ f := by
  obtain ⟨X', Y', f, hX, hY, hf, rfl⟩ := h
  have e1 : X' = X := congrArg (fun P : K.Component χ => K.asR χ P) hX
  have e2 : Y' = Y := congrArg (fun P : K.Component χ => K.asR χ P) hY
  subst e1
  subst e2
  exact ⟨f, hf, by simp⟩

/-- Library maps of the component compose. -/
theorem memC_comp {P Q R : K.Component χ} {u : P ⟶ Q} {v : Q ⟶ R}
    (hu : K.memC χ L u) (hv : K.memC χ L v) : K.memC χ L (u ≫ v) := by
  obtain ⟨f, hf, rfl⟩ := K.memC_elim χ L (X := K.asR χ P) (Y := K.asR χ Q) hu
  obtain ⟨g, hg, rfl⟩ := K.memC_elim χ L (X := K.asR χ Q) (Y := K.asR χ R) hv
  have e := K.inC_comp χ f g
  exact e ▸ K.memC_inC χ L (L.comp hf hg)

/-- Library maps of the component are closed under left whiskering. -/
theorem memC_whiskerLeft (W : K.Component χ) {P Q : K.Component χ} {u : P ⟶ Q}
    (hu : K.memC χ L u) : K.memC χ L (W ◁ u) := by
  obtain ⟨f, hf, rfl⟩ := K.memC_elim χ L (X := K.asR χ P) (Y := K.asR χ Q) hu
  have e := K.inC_whiskerLeft χ (K.asR χ W) f
  exact e ▸ K.memC_inC χ L (L.whiskerLeft (K.asR χ W) hf)

/-- Library maps of the component are closed under right whiskering. -/
theorem memC_whiskerRight {P Q : K.Component χ} {u : P ⟶ Q} (hu : K.memC χ L u)
    (W : K.Component χ) : K.memC χ L (u ▷ W) := by
  obtain ⟨f, hf, rfl⟩ := K.memC_elim χ L (X := K.asR χ P) (Y := K.asR χ Q) hu
  have e := K.inC_whiskerRight χ f (K.asR χ W)
  exact e ▸ K.memC_inC χ L (L.whiskerRight hf (K.asR χ W))

/-- Library maps of the component are closed under scalar multiples. -/
theorem memC_smul {P Q : K.Component χ} (c : ℂ) {u : P ⟶ Q} (hu : K.memC χ L u) :
    K.memC χ L (c • u) := by
  obtain ⟨f, hf, rfl⟩ := K.memC_elim χ L (X := K.asR χ P) (Y := K.asR χ Q) hu
  have e : K.inC χ (c • f) = c • K.inC χ f := K.inComponent_smul χ c f
  exact e ▸ K.memC_inC χ L (L.smul c hf)

/-- **The opened point is copied by the coproduct of the code** (Section 17). -/
def PointCopy : Prop :=
  ∀ a, K.codePointC χ a ≫ K.inC χ (Φ.rangeDagger.adjoint (mulRange Φ Kin)) =
    (λ_ (𝟙_ (K.Component χ))).inv ≫ (K.codePointC χ a ⊗ₘ K.codePointC χ a)

/-- **The point library of a unit component** (for Lemma 17.15). -/
def componentPointLibrary (hcopy : K.PointCopy χ) : PointLibrary (K.Component χ) where
  A := K.rc χ (codeRange Φ Kin)
  Point := K.Point
  q := K.codePointC χ
  mem := K.memC χ L
  comp := K.memC_comp χ L
  whiskerLeft := K.memC_whiskerLeft χ L
  whiskerRight := K.memC_whiskerRight χ L
  smul := K.memC_smul χ L
  associator_hom := fun X Y Z => by
    exact K.memC_inC χ L (L.associator_hom (K.asR χ X) (K.asR χ Y) (K.asR χ Z))
  associator_inv := fun X Y Z => by
    exact K.memC_inC χ L (L.associator_inv (K.asR χ X) (K.asR χ Y) (K.asR χ Z))
  leftUnitor_hom := fun X => by
    exact K.memC_inC χ L (L.leftUnitor_hom (K.asR χ X))
  leftUnitor_inv := fun X => by
    exact K.memC_inC χ L (L.leftUnitor_inv (K.asR χ X))
  rightUnitor_inv := fun X => by
    exact K.memC_inC χ L (L.rightUnitor_inv (K.asR χ X))
  braiding := fun X Y => by
    exact K.memC_inC χ L (L.braiding (K.asR χ X) (K.asR χ Y))
  copy := K.inC χ (Φ.rangeDagger.adjoint (mulRange Φ Kin))
  copy_mem := K.memC_inC χ L L.comul
  copy_point := hcopy
  finite := fun X => by
    let X₀ := K.asR χ X
    let Λ : (X₀ ⟶ 𝟙_ Φ.Ranges) →ₗ[ℂ] (K.rc χ X₀ ⟶ K.rc χ (𝟙_ Φ.Ranges)) :=
      { toFun := K.inC χ
        map_add' := K.inC_add χ
        map_smul' := K.inComponent_smul χ }
    apply (finite_projectiveRay_image ℂ Λ _ (L.finite X₀ (𝟙_ Φ.Ranges))).subset
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨f, hf, rfl⟩ := K.memC_elim χ L (X := X₀) (Y := 𝟙_ Φ.Ranges) hu
    exact ⟨K.inC χ f, ⟨f, hf, rfl⟩, rfl⟩

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
