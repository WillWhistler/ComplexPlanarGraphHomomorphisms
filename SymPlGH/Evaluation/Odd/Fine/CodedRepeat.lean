module

public import SymPlGH.Evaluation.Odd.Fine.CodedPowers
public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage

/-!
# Arrows coded at one repeated point, pair points, and the diagram `G` of a vacuum Section 13, Lemma 13.19,
Lemma 15.17

Section 13 (the powers rule), Lemma 13.19 (the actual maps at a fixed
boundary lie on finitely many rays), Lemma 15.17.

* **One repeated point** (`PointClass.CodedRep`): an arrow is coded at the point `a` repeated when it is the point
  `q_a` at every point of a shape, then one member of the class. Members are coded with the empty shape
  (`codedRep_of_mem`), and coded arrows are closed under composites, scalars, whiskers on the right, and whiskers
  on the left by objects the points pass (`CodedRep.comp`, `CodedRep.smul`, `CodedRep.whiskerRight`,
  `CodedRep.whiskerLeft`, `CodedRep.tensorHom`). The diagonal selection merges the repeated points into one through
  the COPY and the counit (`codedEndo_of_codedRep`).
* **Other points** (`PointClass.recode`): the same arrows, read with the points of another object.
* **Pair points** (`pairPoints`): the tensor `q_a ⊗ q'_b` of the points of two objects. They pass an object both
  families pass (`pairPointPass`); the two COPYs with the middle factors exchanged copy them (`pairCopy`,
  `pairCopy_point`); the two counits delete them (`pairCounit`, `pairCounit_point`); and an arrow coded at a point
  of one factor is coded at every pair point through the counit of the other (`codedRep_fst`, `codedRep_snd`).
* **The diagram `G` of a vacuum** (`vacDiagram`): from a projection `E` of a host, its product `M`, its unit `u`, its
  cable `cab` and a normalization `k`, with `m := k (E ⊗ E) M E`, `η := k⁻¹ u`, `s := (E ⊗ E) cab (E ⊗ E)` and
  `Z := sepMorW m η s`, the arrow `G = Z m^* (Z ⊗ Z) m Z`. When `E` is self-adjoint and coded at a repeated point,
  `M`, `u` and `cab` are members, the class is closed under adjoints and the points pass the host, `G` is coded at
  that point (`vacDiagram_codedRep`), and its positive powers lie on finitely many rays once the members at the
  boundary `K ⊗ H ⟶ H` do (`finitePowerRays_vacDiagram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The constant labels of a shape. -/
def shapeConst {P : Type} (a : P) : (s : TagShape) → s.Lab P
  | .leaf => ()
  | .point => a
  | .node s t => (shapeConst a s, shapeConst a t)

/-- The selection of the one point of `.point` at every point of a shape. -/
def diagSel : (s : TagShape) → ShapeSel .point s
  | .leaf => ()
  | .point => ShapePos.here
  | .node s t => (diagSel s, diagSel t)

/-- The diagonal selection evaluates to the constant shape. -/
theorem eval_diagSel {P : Type} (a : P) : ∀ s : TagShape, ShapeSel.eval s (diagSel s) a = shapeConst a s
  | .leaf => rfl
  | .point => rfl
  | .node s t => by
    change (ShapeSel.eval s (diagSel s) a, ShapeSel.eval t (diagSel t) a) = (shapeConst a s, shapeConst a t)
    rw [eval_diagSel a s, eval_diagSel a t]

namespace PointClass

variable {K : C} {P : Type} {q : P → (𝟙_ C ⟶ K)} (L : PointClass K P q)

/-- **An arrow coded at one repeated point**: the point `q_a` at every point of a shape, then one member of the
class. -/
def CodedRep (a : P) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ s : TagShape, L.CodedAt s (fun _ : Unit => shapeConst a s) (fun _ : Unit => f)

/-- **The class with other points**: the same arrows, read with the points `q'` of an object `K'`. -/
def recode (K' : C) (P' : Type) (q' : P' → (𝟙_ C ⟶ K')) : PointClass K' P' q' where
  mem := L.mem
  comp := L.comp
  whiskerLeft := L.whiskerLeft
  whiskerRight := L.whiskerRight
  smul := L.smul
  associator_hom := L.associator_hom
  associator_inv := L.associator_inv
  leftUnitor_hom := L.leftUnitor_hom
  leftUnitor_inv := L.leftUnitor_inv
  rightUnitor_hom := L.rightUnitor_hom
  rightUnitor_inv := L.rightUnitor_inv

/-- Identities belong to the coded class. -/
theorem id_mem (X : C) : L.mem (𝟙 X) := by
  have h := L.comp (L.leftUnitor_inv X) (L.leftUnitor_hom X)
  rwa [Iso.inv_hom_id] at h

/-- The exchange of the middle factors through a member is a member. -/
theorem midExchange_mem {A B A' B' : C} {s : B ⊗ A' ⟶ A' ⊗ B} (hs : L.mem s) :
    L.mem (midExchange (A := A) (B' := B') s) :=
  L.comp (L.associator_hom _ _ _) (L.comp (L.whiskerLeft _ (L.comp (L.associator_inv _ _ _)
    (L.comp (L.whiskerRight hs _) (L.associator_hom _ _ _)))) (L.associator_inv _ _ _))

variable {L}

/-- Members of the class are coded at every repeated point. -/
theorem codedRep_of_mem (a : P) {X Y : C} {f : X ⟶ Y} (hf : L.mem f) : L.CodedRep a f :=
  ⟨.leaf, L.coded_const f hf⟩

/-- A read at the point is coded at that point. -/
theorem codedRep_point {a : P} {X Y : C} (T : K ⊗ X ⟶ Y) (hT : L.mem T) :
    L.CodedRep a ((λ_ X).inv ≫ (q a ▷ X) ≫ T) :=
  ⟨.point, L.coded_point (fun _ : Unit => a) T hT⟩

/-- Arrows coded at one repeated point are closed under composition. -/
theorem CodedRep.comp {a : P} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : L.CodedRep a f)
    (hg : L.CodedRep a g) : L.CodedRep a (f ≫ g) := by
  obtain ⟨s₁, h₁⟩ := hf
  obtain ⟨s₂, h₂⟩ := hg
  exact ⟨.node s₂ s₁, L.coded_comp s₁ s₂ h₁ h₂⟩

/-- Arrows coded at one repeated point are closed under scalar multiplication. -/
theorem CodedRep.smul {a : P} {X Y : C} {f : X ⟶ Y} (c : ℂ) (hf : L.CodedRep a f) : L.CodedRep a (c • f) := by
  obtain ⟨s, h⟩ := hf
  exact ⟨s, L.coded_smul s c h⟩

/-- Arrows coded at one repeated point are closed under right whiskering. -/
theorem CodedRep.whiskerRight {a : P} {X Y : C} {f : X ⟶ Y} (hf : L.CodedRep a f) (Z : C) :
    L.CodedRep a (f ▷ Z) := by
  obtain ⟨s, h⟩ := hf
  exact ⟨s, L.coded_whiskerRight s Z h⟩

/-- Arrows coded at one repeated point are closed under left whiskering by objects the point
    passes. -/
theorem CodedRep.whiskerLeft {a : P} {X Y Z : C} {f : X ⟶ Y} (hZ : L.PointPass Z) (hf : L.CodedRep a f) :
    L.CodedRep a (Z ◁ f) := by
  obtain ⟨s, h⟩ := hf
  exact ⟨s, L.coded_whiskerLeft s hZ h⟩

/-- Arrows coded at one repeated point are closed under tensor products when the point passes the
    middle object. -/
theorem CodedRep.tensorHom {a : P} {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : L.CodedRep a f)
    (hY : L.PointPass Y) (hg : L.CodedRep a g) : L.CodedRep a (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact (hf.whiskerRight X').comp (hg.whiskerLeft hY)

/-- **An endomorphism coded at one repeated point is coded at that point**: the diagonal selection, through the
COPY and the counit of the code. -/
theorem codedEndo_of_codedRep {counit : K ⟶ 𝟙_ C} (hc : L.mem counit) (hc' : ∀ a, q a ≫ counit = 𝟙 (𝟙_ C))
    {copy : K ⟶ K ⊗ K} (hcopy : L.mem copy) (hcopy' : ∀ a, q a ≫ copy = ptensor (q a) (q a))
    (hK : L.PointPass K) {a : P} {X : C} {f : X ⟶ X} (h : L.CodedRep a f) : L.CodedEndo a f := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨T, hT, e⟩ := L.coded_select hc hc' copy hcopy hcopy' hK hs (diagSel s) (fun _ : Unit => a)
    (fun _ => eval_diagSel a s)
  exact ⟨T, hT, e ()⟩

end PointClass

section Pair

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A point passed by an object, beside a point of that object**, is exchanged with it. -/
theorem ptensor_pass_swap {B Z : C} (p : 𝟙_ C ⟶ B) (z : 𝟙_ C ⟶ Z) (c : B ⊗ Z ⟶ Z ⊗ B)
    (hc : (λ_ Z).inv ≫ (p ▷ Z) ≫ c = (ρ_ Z).inv ≫ (Z ◁ p)) : ptensor p z ≫ c = ptensor z p := by
  rw [← insert_point p z, Category.assoc, Category.assoc, hc, ptensor_eq_right]

variable {K₁ K₂ : C} {P₁ P₂ : Type}

/-- **The pair points** `q_a ⊗ q'_b` of the tensor of two objects with points. -/
def pairPoints (q₁ : P₁ → (𝟙_ C ⟶ K₁)) (q₂ : P₂ → (𝟙_ C ⟶ K₂)) : P₁ × P₂ → (𝟙_ C ⟶ K₁ ⊗ K₂) :=
  fun w => ptensor (q₁ w.1) (q₂ w.2)

/-- **The COPY of the pair points**: the two COPYs, then the exchange `s` of the middle factors. -/
def pairCopy (copy₁ : K₁ ⟶ K₁ ⊗ K₁) (copy₂ : K₂ ⟶ K₂ ⊗ K₂) (s : K₁ ⊗ K₂ ⟶ K₂ ⊗ K₁) :
    K₁ ⊗ K₂ ⟶ (K₁ ⊗ K₂) ⊗ (K₁ ⊗ K₂) :=
  (copy₁ ⊗ₘ copy₂) ≫ midExchange s

/-- **The counit of the pair points**: the two counits. -/
def pairCounit (counit₁ : K₁ ⟶ 𝟙_ C) (counit₂ : K₂ ⟶ 𝟙_ C) : K₁ ⊗ K₂ ⟶ 𝟙_ C :=
  (counit₁ ⊗ₘ counit₂) ≫ (λ_ (𝟙_ C)).hom

variable {q₁ : P₁ → (𝟙_ C ⟶ K₁)} {q₂ : P₂ → (𝟙_ C ⟶ K₂)}

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The COPY of the pair points copies them.** -/
theorem pairCopy_point {copy₁ : K₁ ⟶ K₁ ⊗ K₁} {copy₂ : K₂ ⟶ K₂ ⊗ K₂} {s : K₁ ⊗ K₂ ⟶ K₂ ⊗ K₁}
    (h₁ : ∀ a, q₁ a ≫ copy₁ = ptensor (q₁ a) (q₁ a)) (h₂ : ∀ b, q₂ b ≫ copy₂ = ptensor (q₂ b) (q₂ b))
    (hs : ∀ a b, ptensor (q₁ a) (q₂ b) ≫ s = ptensor (q₂ b) (q₁ a)) (w : P₁ × P₂) :
    pairPoints q₁ q₂ w ≫ pairCopy copy₁ copy₂ s = ptensor (pairPoints q₁ q₂ w) (pairPoints q₁ q₂ w) := by
  unfold pairPoints pairCopy
  rw [← Category.assoc, ptensor_comp, h₁, h₂]
  exact midExchange_point s _ _ _ _ (hs w.1 w.2)

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The counit of the pair points deletes them.** -/
theorem pairCounit_point {counit₁ : K₁ ⟶ 𝟙_ C} {counit₂ : K₂ ⟶ 𝟙_ C} (h₁ : ∀ a, q₁ a ≫ counit₁ = 𝟙 (𝟙_ C))
    (h₂ : ∀ b, q₂ b ≫ counit₂ = 𝟙 (𝟙_ C)) (w : P₁ × P₂) :
    pairPoints q₁ q₂ w ≫ pairCounit counit₁ counit₂ = 𝟙 (𝟙_ C) := by
  unfold pairPoints pairCounit
  rw [← Category.assoc, ptensor_comp, h₁, h₂]
  simp [ptensor]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The counit of the second factor deletes the second point of a pair point. -/
theorem pairPoints_fst {counit₂ : K₂ ⟶ 𝟙_ C} (h₂ : ∀ b, q₂ b ≫ counit₂ = 𝟙 (𝟙_ C)) (a : P₁) (b : P₂) :
    pairPoints q₁ q₂ (a, b) ≫ (K₁ ◁ counit₂) ≫ (ρ_ K₁).hom = q₁ a := by
  unfold pairPoints
  rw [← Category.assoc, ptensor_whiskerLeft, h₂]
  simp only [ptensor, tensorHom_id, Category.assoc, rightUnitor_naturality]
  rw [← unitors_equal, Iso.inv_hom_id_assoc]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The counit of the first factor deletes the first point of a pair point. -/
theorem pairPoints_snd {counit₁ : K₁ ⟶ 𝟙_ C} (h₁ : ∀ a, q₁ a ≫ counit₁ = 𝟙 (𝟙_ C)) (a : P₁) (b : P₂) :
    pairPoints q₁ q₂ (a, b) ≫ (counit₁ ▷ K₂) ≫ (λ_ K₂).hom = q₂ b := by
  unfold pairPoints
  rw [← Category.assoc, ptensor_whiskerRight, h₁]
  simp [ptensor]

variable (L : PointClass (K₁ ⊗ K₂) (P₁ × P₂) (pairPoints q₁ q₂))

/-- **The pair points pass an object** that both families of points pass through members of the class. -/
def pairPointPass {Z : C} (c₁ : K₁ ⊗ Z ⟶ Z ⊗ K₁) (m₁ : L.mem c₁)
    (h₁ : ∀ a, (λ_ Z).inv ≫ (q₁ a ▷ Z) ≫ c₁ = (ρ_ Z).inv ≫ (Z ◁ q₁ a)) (c₂ : K₂ ⊗ Z ⟶ Z ⊗ K₂) (m₂ : L.mem c₂)
    (h₂ : ∀ b, (λ_ Z).inv ≫ (q₂ b ▷ Z) ≫ c₂ = (ρ_ Z).inv ≫ (Z ◁ q₂ b)) : L.PointPass Z where
  c := (α_ K₁ K₂ Z).hom ≫ (K₁ ◁ c₂) ≫ (α_ K₁ Z K₂).inv ≫ (c₁ ▷ K₂) ≫ (α_ Z K₁ K₂).hom
  mem := L.comp (L.associator_hom _ _ _) (L.comp (L.whiskerLeft _ m₂) (L.comp (L.associator_inv _ _ _)
    (L.comp (L.whiskerRight m₁ _) (L.associator_hom _ _ _))))
  point w := ptensor_pass _ _ _ _ (h₁ w.1) (h₂ w.2)

variable {L}

/-- **An arrow coded at a point of the first factor is coded at the pair points**, through the counit of the
second factor. -/
theorem codedRep_fst {counit₂ : K₂ ⟶ 𝟙_ C} (hc : L.mem counit₂) (hc' : ∀ b, q₂ b ≫ counit₂ = 𝟙 (𝟙_ C))
    {X Y : C} (T : K₁ ⊗ X ⟶ Y) (hT : L.mem T) (a : P₁) (b : P₂) :
    L.CodedRep (a, b) ((λ_ X).inv ≫ (q₁ a ▷ X) ≫ T) := by
  have h := PointClass.codedRep_point (L := L) (a := (a, b)) ((((K₁ ◁ counit₂) ≫ (ρ_ K₁).hom) ▷ X) ≫ T)
    (L.comp (L.whiskerRight (L.comp (L.whiskerLeft _ hc) (L.rightUnitor_hom _)) X) hT)
  have e : (λ_ X).inv ≫ (q₁ a ▷ X) ≫ T =
      (λ_ X).inv ≫ (pairPoints q₁ q₂ (a, b) ▷ X) ≫ (((K₁ ◁ counit₂) ≫ (ρ_ K₁).hom) ▷ X) ≫ T := by
    rw [← Category.assoc (pairPoints q₁ q₂ (a, b) ▷ X), ← comp_whiskerRight, pairPoints_fst hc' a b]
  rw [e]
  exact h

/-- **An arrow coded at a point of the second factor is coded at the pair points**, through the counit of the
first factor. -/
theorem codedRep_snd {counit₁ : K₁ ⟶ 𝟙_ C} (hc : L.mem counit₁) (hc' : ∀ a, q₁ a ≫ counit₁ = 𝟙 (𝟙_ C))
    {X Y : C} (T : K₂ ⊗ X ⟶ Y) (hT : L.mem T) (a : P₁) (b : P₂) :
    L.CodedRep (a, b) ((λ_ X).inv ≫ (q₂ b ▷ X) ≫ T) := by
  have h := PointClass.codedRep_point (L := L) (a := (a, b)) ((((counit₁ ▷ K₂) ≫ (λ_ K₂).hom) ▷ X) ≫ T)
    (L.comp (L.whiskerRight (L.comp (L.whiskerRight hc _) (L.leftUnitor_hom _)) X) hT)
  have e : (λ_ X).inv ≫ (q₂ b ▷ X) ≫ T =
      (λ_ X).inv ≫ (pairPoints q₁ q₂ (a, b) ▷ X) ≫ (((counit₁ ▷ K₂) ≫ (λ_ K₂).hom) ▷ X) ≫ T := by
    rw [← Category.assoc (pairPoints q₁ q₂ (a, b) ▷ X), ← comp_whiskerRight, pairPoints_snd hc' a b]
  rw [e]
  exact h

end Pair

section Vacuum

variable (D : MonoidalDagger C) {H : C}

/-- **The diagram `G` of a vacuum** (Lemma 15.17): from a projection `E` of a host, its product `M`, its unit `u`, its
cable `cab` and a normalization `k`, with `m := k (E ⊗ E) M E`, `η := k⁻¹ u`, `s := (E ⊗ E) cab (E ⊗ E)` and
`Z := sepMorW m η s`, the arrow `G = Z m^* (Z ⊗ Z) m Z`. -/
def vacDiagram (E : H ⟶ H) (M : H ⊗ H ⟶ H) (u : 𝟙_ C ⟶ H) (cab : H ⊗ H ⟶ H ⊗ H) (k : ℝ) : H ⟶ H :=
  sepMorW D ((k : ℂ) • ((E ⊗ₘ E) ≫ M ≫ E)) (((k⁻¹ : ℝ) : ℂ) • u) ((E ⊗ₘ E) ≫ cab ≫ (E ⊗ₘ E)) ≫
    D.adjoint ((k : ℂ) • ((E ⊗ₘ E) ≫ M ≫ E)) ≫
    (sepMorW D ((k : ℂ) • ((E ⊗ₘ E) ≫ M ≫ E)) (((k⁻¹ : ℝ) : ℂ) • u) ((E ⊗ₘ E) ≫ cab ≫ (E ⊗ₘ E)) ⊗ₘ
      sepMorW D ((k : ℂ) • ((E ⊗ₘ E) ≫ M ≫ E)) (((k⁻¹ : ℝ) : ℂ) • u) ((E ⊗ₘ E) ≫ cab ≫ (E ⊗ₘ E))) ≫
    ((k : ℂ) • ((E ⊗ₘ E) ≫ M ≫ E)) ≫
    sepMorW D ((k : ℂ) • ((E ⊗ₘ E) ≫ M ≫ E)) (((k⁻¹ : ℝ) : ℂ) • u) ((E ⊗ₘ E) ≫ cab ≫ (E ⊗ₘ E))

variable {D} {K : C} {P : Type} {q : P → (𝟙_ C ⟶ K)} {L : PointClass K P q}

/-- **The diagram `G` of a vacuum is coded at the point of its projection** (Lemma 15.17: the centre projection `Z`
and the diagram `G` are actual), when the projection is self-adjoint and coded at a repeated point, the product,
unit and cable of the host are members, the class is closed under adjoints and the points pass the host. -/
theorem vacDiagram_codedRep (hadj : ∀ {X Y : C} {f : X ⟶ Y}, L.mem f → L.mem (D.adjoint f)) {a : P}
    {E : H ⟶ H} (hE : L.CodedRep a E) (hEadj : D.adjoint E = E) {M : H ⊗ H ⟶ H} (hM : L.mem M)
    {u : 𝟙_ C ⟶ H} (hu : L.mem u) {cab : H ⊗ H ⟶ H ⊗ H} (hcab : L.mem cab) (hH : L.PointPass H) (k : ℝ) :
    L.CodedRep a (vacDiagram D E M u cab k) := by
  have hEE : L.CodedRep a (E ⊗ₘ E) := hE.tensorHom hH hE
  have hm : L.CodedRep a ((k : ℂ) • ((E ⊗ₘ E) ≫ M ≫ E)) :=
    (hEE.comp ((PointClass.codedRep_of_mem a hM).comp hE)).smul _
  have hmadj : D.adjoint ((k : ℂ) • ((E ⊗ₘ E) ≫ M ≫ E)) = (k : ℂ) • (E ≫ D.adjoint M ≫ (E ⊗ₘ E)) := by
    have hEEadj : D.adjoint (E ⊗ₘ E) = E ⊗ₘ E := by
      rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft, hEadj]
      exact whisker_exchange E E
    rw [map_smulₛₗ, D.adjoint_comp, D.adjoint_comp, hEEadj, hEadj, Complex.conj_ofReal, Category.assoc]
  have hma : L.CodedRep a (D.adjoint ((k : ℂ) • ((E ⊗ₘ E) ≫ M ≫ E))) := by
    rw [hmadj]
    exact (hE.comp ((PointClass.codedRep_of_mem a (hadj hM)).comp hEE)).smul _
  have hη : L.CodedRep a (((k⁻¹ : ℝ) : ℂ) • u) := PointClass.codedRep_of_mem a (L.smul _ hu)
  have hs : L.CodedRep a ((E ⊗ₘ E) ≫ cab ≫ (E ⊗ₘ E)) :=
    hEE.comp ((PointClass.codedRep_of_mem a hcab).comp hEE)
  have hZ : L.CodedRep a (sepMorW D ((k : ℂ) • ((E ⊗ₘ E) ≫ M ≫ E)) (((k⁻¹ : ℝ) : ℂ) • u)
      ((E ⊗ₘ E) ≫ cab ≫ (E ⊗ₘ E))) := by
    unfold sepMorW
    exact (PointClass.codedRep_of_mem a (L.leftUnitor_inv H)).comp (((hη.comp hma).whiskerRight H).comp
      ((PointClass.codedRep_of_mem a (L.associator_hom H H H)).comp (((hs.comp hm).whiskerLeft hH).comp hm)))
  unfold vacDiagram
  exact hZ.comp (hma.comp ((hZ.tensorHom hH hZ).comp (hm.comp hZ)))

/-- **The positive powers of the diagram `G` of a vacuum lie on finitely many rays** (Section 13, Lemma 13.19,
Lemma 15.17: its serial powers are actual at one boundary), under the hypotheses of `vacDiagram_codedRep`, a COPY
and a counit of the points, the passage of the points through their object, and finitely many rays of the members
at the boundary `K ⊗ H ⟶ H`. -/
theorem finitePowerRays_vacDiagram (hadj : ∀ {X Y : C} {f : X ⟶ Y}, L.mem f → L.mem (D.adjoint f)) {a : P}
    {E : H ⟶ H} (hE : L.CodedRep a E) (hEadj : D.adjoint E = E) {M : H ⊗ H ⟶ H} (hM : L.mem M)
    {u : 𝟙_ C ⟶ H} (hu : L.mem u) {cab : H ⊗ H ⟶ H ⊗ H} (hcab : L.mem cab) (hH : L.PointPass H) (k : ℝ)
    {counit : K ⟶ 𝟙_ C} (hc : L.mem counit) (hc' : ∀ a, q a ≫ counit = 𝟙 (𝟙_ C))
    {copy : K ⟶ K ⊗ K} (hcopy : L.mem copy) (hcopy' : ∀ a, q a ≫ copy = ptensor (q a) (q a))
    (hK : L.PointPass K) (hfin : (projectiveRay ℂ '' {T : K ⊗ H ⟶ H | L.mem T}).Finite) :
    (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of (vacDiagram D E M u cab k) ^ (n + 1)).asHom).Finite :=
  PointClass.finitePowerRays_of_codedEndo hcopy (hcopy' a) hfin
    (PointClass.codedEndo_of_codedRep hc hc' hcopy hcopy' hK
      (vacDiagram_codedRep hadj hE hEadj hM hu hcab hH k))

end Vacuum

section Transfer

universe u' v'

/-- **Finitely many power rays pass along an injective multiplicative linear map of endomorphisms**: if the image of
`f` has finitely many power rays, so has `f`. -/
theorem finitePowerRays_of_linearMap {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear ℂ C'] {X : C}
    {Y : C'} (Φ : (X ⟶ X) →ₗ[ℂ] (Y ⟶ Y)) (hΦ : Function.Injective Φ)
    (hmul : ∀ f g : X ⟶ X, Φ (f ≫ g) = Φ f ≫ Φ g) (f : X ⟶ X)
    (h : (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of (Φ f) ^ (n + 1)).asHom).Finite) :
    (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of f ^ (n + 1)).asHom).Finite := by
  have hpow : ∀ n : ℕ, Φ (End.of f ^ (n + 1)).asHom = (End.of (Φ f) ^ (n + 1)).asHom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (End.of f) (n + 1), pow_succ (End.of (Φ f)) (n + 1), End.mul_asHom, End.mul_asHom, hmul, ih]
  refine (h.preimage (f := fun l => l.map Φ) ?_).subset ?_
  · intro l₁ _ l₂ _ e
    exact Submodule.map_injective_of_injective hΦ e
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    change projectiveRay ℂ (End.of (Φ f) ^ (n + 1)).asHom = Submodule.map Φ (ℂ ∙ (End.of f ^ (n + 1)).asHom)
    rw [Submodule.map_span, Set.image_singleton, hpow]
    rfl

end Transfer

end SymPlGH.Evaluation.Odd.Fine
