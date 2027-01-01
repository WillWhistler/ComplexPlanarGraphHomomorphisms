module

public import SymPlGH.Evaluation.Odd.Detectors.PassNatural
public import SymPlGH.Evaluation.Odd.Detectors.LetterFlip

/-!
# Density neutrality over eligible carriers (Section 15)

Lemma 15.16: let `D` be a probe of a family of Section 15 and `Y` an eligible
word of Section 15 with the passage `c : D ⊗ Y → Y ⊗ D`, `t : 1 → Y` an actual state … For every
total-zero range `X = P_W W` … with the cabled passage `c_X : X ⊗ Y → Y ⊗ X`, there is a unitary
`U_t` of `X` with `c_X(x ⊗ t) = t ⊗ U_t x`; this is applied at the
bent state `t_f`, and Lemma 15.16 (two passages of one carrier, the bent identity).

* `EligibleCarrier s`: an object with an actual passage of the probe, natural for its product and
  unit; `EligibleCarrier.cable`: two eligible carriers give an eligible carrier on their tensor
  product (cabled passage).
* `ProbeSide.powerThrough s c n`: the passage of the power `Pⁿ` through the carrier of `c`, factor
  after factor.
* For a total-zero lift `X`: `X.Passes c` (its projection commutes with the passage of the power)
  and `X.through c h`, the passage of the range (the compression of the passage of the power).
* `TotalZeroLift.StateNeutral X`: Lemma 15.16 for `X`, every eligible carrier and every actual state.
* `CarrierDual Y`: a duality of the carrier `Y` with an eligible dual carrier whose passage is the
  genuine mate (the cup passes the cable of the two passages).
* `TotalZeroLift.densityLaw_between`: the density law between two eligible carriers, from density neutrality at the
  bent state `η (1 ⊗ f)` of the cable carrier `Yᵛ ⊗ Y'` (`law_of_bent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-! ### Maps of the passing objects -/

/-- **A map of passing objects natural for two passages through one carrier**:
`q (g ⊗ 1_Z) = (1_Z ⊗ g) p`. The multiplication square and the unit flip of a probe passage are
instances (`mulNatural_iff`, `unitFlip_iff`). -/
def ObjNatural {A B Z : C} (p : Passage d A Z) (q : Passage d B Z) (g : A ⟶ B) : Prop :=
  (g ▷ Z) ≫ q.map = p.map ≫ (Z ◁ g)

/-- Naturality for passing objects passes to cables. -/
theorem ObjNatural.cable {A B Z₁ Z₂ : C} {p : Passage d A Z₁} {p' : Passage d B Z₁}
    {q : Passage d A Z₂} {q' : Passage d B Z₂} {g : A ⟶ B} (hp : ObjNatural p p' g)
    (hq : ObjNatural q q' g) : ObjNatural (p.cable q) (p'.cable q') g := by
  unfold ObjNatural at *
  simp only [Passage.cable, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hp, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hq,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- A passage is natural for multiplication exactly when the multiplication is natural from the
    tensor passage to the passage. -/
theorem mulNatural_iff {Z : C} (A : FrobeniusAlgebra d) (p : Passage d A.obj Z) :
    p.MulNatural A ↔ ObjNatural (p.tensorLeft p) p A.mul := by
  unfold Passage.MulNatural ObjNatural Passage.tensorLeft
  simp only [Category.assoc]

/-- A passage respects the unit exactly when the unit is natural from the unit passage to the
    passage. -/
theorem unitFlip_iff {Z : C} (A : FrobeniusAlgebra d) (p : Passage d A.obj Z) :
    p.UnitFlip A ↔ ObjNatural (Passage.ofUnit Z) p A.unit := by
  unfold Passage.UnitFlip ObjNatural Passage.ofUnit
  constructor
  · intro h
    calc A.unit ▷ Z ≫ p.map = (λ_ Z).hom ≫ ((λ_ Z).inv ≫ A.unit ▷ Z ≫ p.map) := by simp
      _ = _ := by rw [h]; simp
  · intro h
    rw [h]; simp

/-! ### Interchange of cables -/

/-- **Interchange**: passing `A ⊗ B` through `Z₁ ⊗ Z₂` factor after factor and carrier after
carrier give the same map. -/
theorem tensorLeft_cable_map {A B Z₁ Z₂ : C} (p₁ : Passage d A Z₁) (q₁ : Passage d A Z₂)
    (p₂ : Passage d B Z₁) (q₂ : Passage d B Z₂) :
    ((p₁.cable q₁).tensorLeft (p₂.cable q₂)).map = ((p₁.tensorLeft p₂).cable (q₁.tensorLeft q₂)).map := by
  simp only [Passage.cable, Passage.tensorLeft]
  calc _ = 𝟙 _ ⊗≫ (A ◁ p₂.map) ▷ Z₂ ⊗≫ ((A ⊗ Z₁) ◁ q₂.map ≫ p₁.map ▷ (Z₂ ⊗ B)) ⊗≫
        (Z₁ ◁ q₁.map) ▷ B ⊗≫ 𝟙 ((Z₁ ⊗ Z₂) ⊗ (A ⊗ B)) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The cable of two unit passages is the unit passage. -/
theorem ofUnit_cable_map (Z₁ Z₂ : C) :
    ((Passage.ofUnit (d := d) Z₁).cable (Passage.ofUnit Z₂)).map = (Passage.ofUnit (d := d) (Z₁ ⊗ Z₂)).map := by
  simp only [Passage.cable, Passage.ofUnit]
  monoidal

/-- The compression of a cable to the range of an isometry whose projection commutes with both
passages is the cable of the compressions. -/
theorem restrict_cable_map {D X Z₁ Z₂ : C} (p : Passage d D Z₁) (q : Passage d D Z₂) (i : X ⟶ D)
    (iso : i ≫ d.adjoint i = 𝟙 X)
    (c₁ : ((d.adjoint i ≫ i) ▷ Z₁) ≫ p.map = p.map ≫ (Z₁ ◁ (d.adjoint i ≫ i)))
    (c₂ : ((d.adjoint i ≫ i) ▷ Z₂) ≫ q.map = q.map ≫ (Z₂ ◁ (d.adjoint i ≫ i)))
    (c : ((d.adjoint i ≫ i) ▷ (Z₁ ⊗ Z₂)) ≫ (p.cable q).map =
      (p.cable q).map ≫ ((Z₁ ⊗ Z₂) ◁ (d.adjoint i ≫ i))) :
    ((p.restrict i iso c₁).cable (q.restrict i iso c₂)).map = ((p.cable q).restrict i iso c).map := by
  have ii : d.adjoint i ≫ i ≫ d.adjoint i = d.adjoint i := by
    rw [iso, Category.comp_id]
  simp only [Passage.cable, Passage.restrict]
  calc _ = 𝟙 _ ⊗≫ (i ▷ Z₁) ▷ Z₂ ⊗≫ p.map ▷ Z₂ ⊗≫ Z₁ ◁ (((d.adjoint i ≫ i) ▷ Z₂) ≫ q.map) ⊗≫
        Z₁ ◁ Z₂ ◁ d.adjoint i ⊗≫ 𝟙 ((Z₁ ⊗ Z₂) ⊗ X) := by monoidal
    _ = 𝟙 _ ⊗≫ (i ▷ Z₁) ▷ Z₂ ⊗≫ p.map ▷ Z₂ ⊗≫ Z₁ ◁ q.map ⊗≫
        Z₁ ◁ Z₂ ◁ (d.adjoint i ≫ i ≫ d.adjoint i) ⊗≫ 𝟙 ((Z₁ ⊗ Z₂) ⊗ X) := by
        rw [c₂]; monoidal
    _ = _ := by rw [ii]; monoidal

/-- The tensor of passages depends only on the passage maps. -/
theorem _root_.SymPlGH.Evaluation.Odd.Structure.tensorLeft_maps_congr {D : MonoidalDagger C} {A B Z : C}
    {p p' : Passage D A Z} {q q' : Passage D B Z} (hp : p.map = p'.map) (hq : q.map = q'.map) :
    (p.tensorLeft q).map = (p'.tensorLeft q').map := by
  simp only [Passage.tensorLeft, hp, hq]

/-- The tensor of passages depends only on the map of the second passage. -/
theorem tensorLeft_map_congr {A B Z : C} (p : Passage d A Z) {q q' : Passage d B Z}
    (h : q.map = q'.map) : (p.tensorLeft q).map = (p.tensorLeft q').map :=
  Structure.tensorLeft_maps_congr rfl h

/-- A state transparent for a passage is transparent for its compression to the range of an
isometry. -/
theorem transparent_restrict {D X Z : C} (p : Passage d D Z) (i : X ⟶ D)
    (iso : i ≫ d.adjoint i = 𝟙 X)
    (comm : ((d.adjoint i ≫ i) ▷ Z) ≫ p.map = p.map ≫ (Z ◁ (d.adjoint i ≫ i))) (v : 𝟙_ C ⟶ Z)
    (hv : p.Transparent v) : (p.restrict i iso comm).Transparent v := by
  unfold Passage.Transparent at *
  simp only [Passage.restrict]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, reassoc_of% hv,
    ← whisker_exchange, ← leftUnitor_inv_naturality_assoc, ← Category.assoc i, iso,
    Category.id_comp]

/-- Inverse associators are actual. -/
theorem actual_associator_inv' (X Y Z : C) : (α_ X Y Z).inv ∈ act.actual := by
  have h := act.adjoint_mem (act.associator_mem X Y Z)
  rwa [adjoint_associator_hom] at h

/-- The cable of actual passages is actual. -/
theorem cable_actual {A Z₁ Z₂ : C} {p : Passage d A Z₁} {q : Passage d A Z₂}
    (hp : p.map ∈ act.actual) (hq : q.map ∈ act.actual) : (p.cable q).map ∈ act.actual := by
  simp only [Passage.cable]
  exact act.comp_mem (actual_associator_inv' _ _ _) (act.comp_mem (act.whiskerRight_mem _ hp)
    (act.comp_mem (act.associator_mem _ _ _) (act.comp_mem (act.whiskerLeft_mem _ hq)
      (actual_associator_inv' _ _ _))))

/-! ### Snakes of a tensor product of dualities -/

section TensorSnakes

variable {X₁ Y₁ X₂ Y₂ : C} (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (ε₁ : Y₁ ⊗ X₁ ⟶ 𝟙_ C)
  (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂) (ε₂ : Y₂ ⊗ X₂ ⟶ 𝟙_ C)

/-- The nested cup of a tensor product of two dualities. -/
def nestCup : 𝟙_ C ⟶ (X₁ ⊗ X₂) ⊗ (Y₂ ⊗ Y₁) :=
  η₁ ≫ X₁ ◁ ((λ_ Y₁).inv ≫ η₂ ▷ Y₁) ≫ X₁ ◁ (α_ X₂ Y₂ Y₁).hom ≫ (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv

/-- The nested cap of a tensor product of two dualities. -/
def nestCap : (Y₂ ⊗ Y₁) ⊗ (X₁ ⊗ X₂) ⟶ 𝟙_ C :=
  (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫ Y₂ ◁ (ε₁ ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε₂

variable (zig₁ : Y₁ ◁ η₁ ≫ (α_ Y₁ X₁ Y₁).inv ≫ ε₁ ▷ Y₁ = (ρ_ Y₁).hom ≫ (λ_ Y₁).inv)
  (zag₁ : η₁ ▷ X₁ ≫ (α_ X₁ Y₁ X₁).hom ≫ X₁ ◁ ε₁ = (λ_ X₁).hom ≫ (ρ_ X₁).inv)
  (zig₂ : Y₂ ◁ η₂ ≫ (α_ Y₂ X₂ Y₂).inv ≫ ε₂ ▷ Y₂ = (ρ_ Y₂).hom ≫ (λ_ Y₂).inv)
  (zag₂ : η₂ ▷ X₂ ≫ (α_ X₂ Y₂ X₂).hom ≫ X₂ ◁ ε₂ = (λ_ X₂).hom ≫ (ρ_ X₂).inv)

include zig₁ zag₁ zig₂ zag₂

/-- Nested cups and caps satisfy the zig snake identity. -/
theorem nest_zig : (Y₂ ⊗ Y₁) ◁ nestCup η₁ η₂ ≫ (α_ _ _ _).inv ≫ nestCap ε₁ ε₂ ▷ (Y₂ ⊗ Y₁) =
    (ρ_ _).hom ≫ (λ_ _).inv := by
  let _ : ExactPairing X₁ Y₁ := ⟨η₁, ε₁, zig₁, zag₁⟩
  let _ : ExactPairing X₂ Y₂ := ⟨η₂, ε₂, zig₂, zag₂⟩
  have hc : nestCup η₁ η₂ = η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
    rw [ExactPairing.tensor_coevaluation]
    change _ = η₁ ⊗≫ (X₁ ◁ η₂) ▷ Y₁ ⊗≫ 𝟙 _
    unfold nestCup; monoidal
  have he : nestCap ε₁ ε₂ = ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
    rw [ExactPairing.tensor_evaluation]
    change _ = 𝟙 _ ⊗≫ Y₂ ◁ (ε₁ ▷ X₂) ⊗≫ ε₂
    unfold nestCap; monoidal
  rw [hc, he]
  exact ExactPairing.coevaluation_evaluation _ _

/-- Nested cups and caps satisfy the zag snake identity. -/
theorem nest_zag : nestCup η₁ η₂ ▷ (X₁ ⊗ X₂) ≫ (α_ _ _ _).hom ≫ (X₁ ⊗ X₂) ◁ nestCap ε₁ ε₂ =
    (λ_ _).hom ≫ (ρ_ _).inv := by
  let _ : ExactPairing X₁ Y₁ := ⟨η₁, ε₁, zig₁, zag₁⟩
  let _ : ExactPairing X₂ Y₂ := ⟨η₂, ε₂, zig₂, zag₂⟩
  have hc : nestCup η₁ η₂ = η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
    rw [ExactPairing.tensor_coevaluation]
    change _ = η₁ ⊗≫ (X₁ ◁ η₂) ▷ Y₁ ⊗≫ 𝟙 _
    unfold nestCup; monoidal
  have he : nestCap ε₁ ε₂ = ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
    rw [ExactPairing.tensor_evaluation]
    change _ = 𝟙 _ ⊗≫ Y₂ ◁ (ε₁ ▷ X₂) ⊗≫ ε₂
    unfold nestCap; monoidal
  rw [hc, he]
  exact ExactPairing.evaluation_coevaluation _ _

end TensorSnakes

/-- The nested cup passes literally when both cups do. -/
theorem nestCup_natural {A X₁ Y₁ X₂ Y₂ : C} {pX₁ : Passage d A X₁} {pY₁ : Passage d A Y₁}
    {pX₂ : Passage d A X₂} {pY₂ : Passage d A Y₂} (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂)
    (h₁ : PassNatural (Passage.throughUnit A) (pX₁.cable pY₁) η₁)
    (h₂ : PassNatural (Passage.throughUnit A) (pX₂.cable pY₂) η₂) :
    PassNatural (Passage.throughUnit A) ((pX₁.cable pX₂).cable (pY₂.cable pY₁)) (nestCup η₁ η₂) := by
  have hl : PassNatural pY₁ ((Passage.throughUnit A).cable pY₁) (λ_ Y₁).inv := by
    have := (PassNatural.leftUnitor pY₁).adjoint
    rwa [adjoint_leftUnitor_hom] at this
  have ha : PassNatural (pX₁.cable (pX₂.cable (pY₂.cable pY₁))) ((pX₁.cable pX₂).cable (pY₂.cable pY₁))
      (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv := by
    have := (PassNatural.associator pX₁ pX₂ (pY₂.cable pY₁)).adjoint
    rwa [adjoint_associator_hom] at this
  exact h₁.comp ((PassNatural.whiskerLeft pX₁ (hl.comp (h₂.whiskerRight pY₁))).comp
    ((PassNatural.whiskerLeft pX₁ (PassNatural.associator pX₂ pY₂ pY₁)).comp ha))

/-- The nested cup of actual cups is actual. -/
theorem nestCup_actual {X₁ Y₁ X₂ Y₂ : C} {η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁} {η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂}
    (h₁ : η₁ ∈ act.actual) (h₂ : η₂ ∈ act.actual) : nestCup η₁ η₂ ∈ act.actual := by
  have hl : ∀ A : C, (λ_ A).inv ∈ act.actual := fun A => by
    have h := act.adjoint_mem (act.leftUnitor_mem A); rwa [adjoint_leftUnitor_hom] at h
  unfold nestCup
  exact act.comp_mem h₁ (act.comp_mem (act.whiskerLeft_mem _ (act.comp_mem (hl _)
    (act.whiskerRight_mem _ h₂))) (act.comp_mem (act.whiskerLeft_mem _ (act.associator_mem _ _ _))
      (actual_associator_inv' _ _ _)))

/-- The nested cap of actual caps is actual. -/
theorem nestCap_actual {X₁ Y₁ X₂ Y₂ : C} {ε₁ : Y₁ ⊗ X₁ ⟶ 𝟙_ C} {ε₂ : Y₂ ⊗ X₂ ⟶ 𝟙_ C}
    (h₁ : ε₁ ∈ act.actual) (h₂ : ε₂ ∈ act.actual) : nestCap ε₁ ε₂ ∈ act.actual := by
  unfold nestCap
  exact act.comp_mem (act.associator_mem _ _ _) (act.comp_mem (act.whiskerLeft_mem _
    (actual_associator_inv' _ _ _)) (act.comp_mem (act.whiskerLeft_mem _ (act.whiskerRight_mem _ h₁))
      (act.comp_mem (act.whiskerLeft_mem _ (act.leftUnitor_mem _)) h₂)))

/-! ### Eligible carriers and the passages of total-zero lifts -/

section Carriers

variable {D : ChainData d act}

/-- **An eligible carrier** of a probe (Section 15 and Lemma 15.16): an object with an actual passage of
the probe, natural for the product and the unit of the probe. -/
structure EligibleCarrier (s : D.ProbeSide) where
  obj : C
  pass : Passage d s.probe.obj obj
  actual : pass.map ∈ act.actual
  mul : pass.MulNatural s.probe
  unit : pass.UnitFlip s.probe

/-- The cable of passages natural for multiplication is natural for multiplication. -/
theorem cable_mulNatural (A : FrobeniusAlgebra d) {Z₁ Z₂ : C} {p : Passage d A.obj Z₁}
    {q : Passage d A.obj Z₂} (hp : p.MulNatural A) (hq : q.MulNatural A) :
    (p.cable q).MulNatural A := by
  rw [mulNatural_iff]
  have h := ObjNatural.cable ((mulNatural_iff _ _).1 hp) ((mulNatural_iff _ _).1 hq)
  unfold ObjNatural at h ⊢
  rw [tensorLeft_cable_map]; exact h

/-- The cable of unit-respecting passages respects the unit. -/
theorem cable_unitFlip (A : FrobeniusAlgebra d) {Z₁ Z₂ : C} {p : Passage d A.obj Z₁}
    {q : Passage d A.obj Z₂} (hp : p.UnitFlip A) (hq : q.UnitFlip A) :
    (p.cable q).UnitFlip A := by
  rw [unitFlip_iff]
  have h := ObjNatural.cable ((unitFlip_iff _ _).1 hp) ((unitFlip_iff _ _).1 hq)
  unfold ObjNatural at h ⊢
  rw [← ofUnit_cable_map]; exact h

/-- **The cable of two eligible carriers** is eligible. -/
def EligibleCarrier.cable {s : D.ProbeSide} (Y₁ Y₂ : EligibleCarrier s) : EligibleCarrier s where
  obj := Y₁.obj ⊗ Y₂.obj
  pass := Y₁.pass.cable Y₂.pass
  actual := cable_actual Y₁.actual Y₂.actual
  mul := cable_mulNatural _ Y₁.mul Y₂.mul
  unit := cable_unitFlip _ Y₁.unit Y₂.unit

/-- **The passage of the power `Pⁿ` through a carrier**, factor after factor. -/
def _root_.SymPlGH.Evaluation.Odd.Chains.ChainData.ProbeSide.powerThrough (s : D.ProbeSide)
    {Y : C} (c : Passage d s.probe.obj Y) : ∀ n, Passage d (s.power n) Y
  | 0 => Passage.ofUnit Y
  | n + 1 => c.tensorLeft (s.powerThrough c n)

/-- The power passage through a cable is the cable of the power passages. -/
theorem powerThrough_cable_map (s : D.ProbeSide) {Z₁ Z₂ : C} (c₁ : Passage d s.probe.obj Z₁)
    (c₂ : Passage d s.probe.obj Z₂) :
    ∀ n, (s.powerThrough (c₁.cable c₂) n).map = ((s.powerThrough c₁ n).cable (s.powerThrough c₂ n)).map
  | 0 => (ofUnit_cable_map Z₁ Z₂).symm
  | n + 1 => by
    change ((c₁.cable c₂).tensorLeft (s.powerThrough (c₁.cable c₂) n)).map =
      ((c₁.tensorLeft (s.powerThrough c₁ n)).cable (c₂.tensorLeft (s.powerThrough c₂ n))).map
    rw [tensorLeft_map_congr _ (powerThrough_cable_map s c₁ c₂ n), tensorLeft_cable_map]

/-- The power passage of a probe side through a letter is its power through the letter passage. -/
theorem powerPassage_eq_powerThrough (s : D.ProbeSide) (b : Bool) :
    ∀ n, s.powerPassage b n = s.powerThrough (s.letterPassage b) n
  | 0 => rfl
  | n + 1 => by
    change (s.letterPassage b).tensorLeft (s.powerPassage b n) =
      (s.letterPassage b).tensorLeft (s.powerThrough (s.letterPassage b) n)
    rw [powerPassage_eq_powerThrough s b n]

namespace TotalZeroLift

variable {s : D.ProbeSide} (X : TotalZeroLift s)

/-- The projection of the lift commutes with the passage of the power through a carrier. -/
def Passes {Y : C} (c : Passage d s.probe.obj Y) : Prop :=
  (X.proj ▷ Y) ≫ (s.powerThrough c X.n).map = (s.powerThrough c X.n).map ≫ (Y ◁ X.proj)

/-- **The passage of the range through a carrier**: the compression of the passage of the power. -/
def through {Y : C} (c : Passage d s.probe.obj Y) (h : X.Passes c) : Passage d X.range Y :=
  (s.powerThrough c X.n).restrict X.incl X.incl_iso h

/-- A lift passing two passages passes their cable. -/
theorem passes_cable {Z₁ Z₂ : C} {c₁ : Passage d s.probe.obj Z₁} {c₂ : Passage d s.probe.obj Z₂}
    (h₁ : X.Passes c₁) (h₂ : X.Passes c₂) : X.Passes (c₁.cable c₂) := by
  have h := ObjNatural.cable (g := X.proj) h₁ h₂
  unfold ObjNatural at h
  unfold Passes
  rw [powerThrough_cable_map]; exact h

/-- The passage of a lift through a cable is the cable of its passages. -/
theorem through_cable_map {Z₁ Z₂ : C} {c₁ : Passage d s.probe.obj Z₁}
    {c₂ : Passage d s.probe.obj Z₂} (h₁ : X.Passes c₁) (h₂ : X.Passes c₂) (h : X.Passes (c₁.cable c₂)) :
    (X.through (c₁.cable c₂) h).map = ((X.through c₁ h₁).cable (X.through c₂ h₂)).map := by
  have hc : ((d.adjoint X.incl ≫ X.incl) ▷ (Z₁ ⊗ Z₂)) ≫
      ((s.powerThrough c₁ X.n).cable (s.powerThrough c₂ X.n)).map =
      ((s.powerThrough c₁ X.n).cable (s.powerThrough c₂ X.n)).map ≫
        ((Z₁ ⊗ Z₂) ◁ (d.adjoint X.incl ≫ X.incl)) := by
    have := h; unfold Passes at this; rw [powerThrough_cable_map] at this; exact this
  unfold through
  rw [restrict_cable_map _ _ X.incl X.incl_iso h₁ h₂ hc]
  simp only [Passage.restrict]
  rw [powerThrough_cable_map]

end TotalZeroLift

/-- **A duality of an eligible carrier with the genuine mate** (Lemma 15.16: the ordinary duality of `Z_T`,
unbent by the genuine mate): an eligible dual carrier, an actual cup
and an actual cap with the two snakes, the cup passing the cable of the two passages literally. -/
structure CarrierDual {s : D.ProbeSide} (Y : EligibleCarrier s) where
  dual : EligibleCarrier s
  cup : 𝟙_ C ⟶ dual.obj ⊗ Y.obj
  cap : Y.obj ⊗ dual.obj ⟶ 𝟙_ C
  cup_actual : cup ∈ act.actual
  cap_actual : cap ∈ act.actual
  zig : Y.obj ◁ cup ≫ (α_ _ _ _).inv ≫ cap ▷ Y.obj = (ρ_ _).hom ≫ (λ_ _).inv
  zag : cup ▷ dual.obj ≫ (α_ _ _ _).hom ≫ dual.obj ◁ cap = (λ_ _).hom ≫ (ρ_ _).inv
  mate_cup : CupPasses cup Y.pass dual.pass

namespace CarrierDual

variable {s : D.ProbeSide} {Y : EligibleCarrier s}

/-- **The duality of the dual carrier**: cup `ε^*`, cap `η^*`; its cup passes by
`cap_natural_of_cup`. -/
def flip (E : CarrierDual Y) : CarrierDual E.dual where
  dual := Y
  cup := d.adjoint E.cap
  cap := d.adjoint E.cup
  cup_actual := act.adjoint_mem E.cap_actual
  cap_actual := act.adjoint_mem E.cup_actual
  zig := by
    have h := congrArg d.adjoint E.zag
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_hom,
      adjoint_leftUnitor_hom, adjoint_rightUnitor_inv, Category.assoc] at h
    exact h
  zag := by
    have h := congrArg d.adjoint E.zig
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_inv,
      adjoint_leftUnitor_inv, adjoint_rightUnitor_hom, Category.assoc] at h
    exact h
  mate_cup := by
    have h0 : PassNatural (Passage.throughUnit s.probe.obj) (E.dual.pass.cable Y.pass) E.cup := by
      rw [← transparent_iff_passNatural]; exact E.mate_cup
    have := (cap_natural_of_cup E.cup E.cap E.zig E.zag Y.pass E.dual.pass h0).adjoint
    rw [← transparent_iff_passNatural] at this
    exact this

/-- **The duality of a cable** of two carriers: the dual carriers in the reversed order with the
nested cup and cap. -/
def cable {Y₁ Y₂ : EligibleCarrier s} (E₁ : CarrierDual Y₁) (E₂ : CarrierDual Y₂) :
    CarrierDual (Y₁.cable Y₂) where
  dual := E₂.dual.cable E₁.dual
  cup := nestCup E₂.cup E₁.cup
  cap := nestCap E₂.cap E₁.cap
  cup_actual := nestCup_actual E₂.cup_actual E₁.cup_actual
  cap_actual := nestCap_actual E₂.cap_actual E₁.cap_actual
  zig := nest_zig _ _ _ _ E₂.zig E₂.zag E₁.zig E₁.zag
  zag := nest_zag _ _ _ _ E₂.zig E₂.zag E₁.zig E₁.zag
  mate_cup := by
    have h₁ : PassNatural (Passage.throughUnit s.probe.obj) (E₁.dual.pass.cable Y₁.pass) E₁.cup := by
      rw [← transparent_iff_passNatural]; exact E₁.mate_cup
    have h₂ : PassNatural (Passage.throughUnit s.probe.obj) (E₂.dual.pass.cable Y₂.pass) E₂.cup := by
      rw [← transparent_iff_passNatural]; exact E₂.mate_cup
    have := nestCup_natural _ _ h₂ h₁
    rw [← transparent_iff_passNatural] at this
    exact this

end CarrierDual

namespace TotalZeroLift

variable {s : D.ProbeSide} (X : TotalZeroLift s)

/-- **Density neutrality, Lemma 15.16**: for every eligible carrier `Y` with a duality and its
genuine mate, whose passage and whose dual passage the projection of the lift commutes with, and
every actual state `t` of `Y`, the passage of the range satisfies `c_X(x ⊗ t) = t ⊗ U_t x` with a
unitary `U_t`. -/
def StateNeutral : Prop :=
  ∀ (Y : EligibleCarrier s) (E : CarrierDual Y) (h : X.Passes Y.pass) (_ : X.Passes E.dual.pass)
    (t : 𝟙_ C ⟶ Y.obj), t ∈ act.actual →
    ∃ U : X.range ⟶ X.range, d.adjoint U ≫ U = 𝟙 _ ∧ U ≫ d.adjoint U = 𝟙 _ ∧
      X.range ◁ t ≫ (X.through Y.pass h).map =
        (ρ_ _).hom ≫ (λ_ _).inv ≫ t ▷ X.range ≫ Y.obj ◁ U

end TotalZeroLift

end Carriers

end SymPlGH.Evaluation.Odd.Detectors
