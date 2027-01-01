module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Ambient
public import SymPlGH.Evaluation.Odd.Detectors.LetterFlip
public import SymPlGH.Evaluation.Odd.Detectors.Rules

/-!
# Letters realized in words of `W` and `Wᵛ`, and the transfer of naturality (Section 44 and Lemma 15.16)

Section 44 (each detector `X` has its passage `r^X_T` through every product `T` of `W` and
`Wᵛ`), Lemma 15.16 (the projection and anchor rules; every chain passes every realized probe and every
total-zero range on it, the probe being realized inside an independent word on `W` and `Wᵛ` by an actual
isometric inclusion).

* `Passage.Relates p q g`: a map `g` of carriers intertwines two passages of one object,
  `(1_X ⊗ g) q = p (g ⊗ 1_X)`; it is kept by composition, inverses and cabling (`relates_cable`).
* `ChainData.appendIso T T'`: the word `T T'` is the product of the words `T` and `T'`; the cabled passage
  through `T T'` is the cable of the passages through `T` and `T'` (`relates_append`).
* `Realized D L`: an alphabet `L` of objects, each with an actual isometric inclusion `ι_l` into a word
  `T_l` in `W`, `Wᵛ` and a state `σ_l` with a left inverse. A word `w` in `L` is realized in the word `T_w`,
  the concatenation (`rword`, `rincl`), with the product state (`rstate`).
* For an object `X` with passages `q` through `W`, `Wᵛ` whose cable passes every realized state literally
  and satisfies the anchor rule of Lemma 15.16 on the block of each position (`AnchorLaw`), the range projections of
  the realizations pass the cable (`rule`, Lemma 15.16), so the compressions are passages of `X` through the
  letters (`rLetters`), and every map `g` of words carrying the product state to the product state with an
  actual realization is natural for these passages (`natural_of_state`, Lemma 15.16 with the anchor of
  Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- A map `g : A → B` of carriers intertwines a passage of `X` through `A` with one through `B`. -/
def Relates {X A B : C} (p : Passage d X A) (q : Passage d X B) (g : A ⟶ B) : Prop :=
  (X ◁ g) ≫ q.map = p.map ≫ (g ▷ X)

/-- Every passage relates to itself by the identity. -/
theorem relates_id {X A : C} (p : Passage d X A) : p.Relates p (𝟙 A) := by simp [Relates]

/-- The relation between passages is preserved by composition. -/
theorem Relates.comp {X A B Z : C} {p : Passage d X A} {q : Passage d X B} {r : Passage d X Z}
    {g : A ⟶ B} {h : B ⟶ Z} (hg : p.Relates q g) (hh : q.Relates r h) : p.Relates r (g ≫ h) := by
  unfold Relates at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hh, ← Category.assoc, hg, Category.assoc,
    comp_whiskerRight]

/-- The relation along an isomorphism reverses along its inverse. -/
theorem Relates.inv {X A B : C} {p : Passage d X A} {q : Passage d X B} {g : A ≅ B}
    (hg : p.Relates q g.hom) : q.Relates p g.inv := by
  unfold Relates at *
  calc X ◁ g.inv ≫ p.map = X ◁ g.inv ≫ p.map ≫ (g.hom ≫ g.inv) ▷ X := by simp
    _ = X ◁ g.inv ≫ (p.map ≫ g.hom ▷ X) ≫ g.inv ▷ X := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = X ◁ g.inv ≫ (X ◁ g.hom ≫ q.map) ≫ g.inv ▷ X := by rw [← hg]
    _ = q.map ≫ g.inv ▷ X := by
        rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The relation between passages passes to cables on the left. -/
theorem relates_cable_left {X Z₁ Z₁' Z₂ : C} {p : Passage d X Z₁} {p' : Passage d X Z₁'}
    (q : Passage d X Z₂) {g : Z₁ ⟶ Z₁'} (hg : p.Relates p' g) :
    (p.cable q).Relates (p'.cable q) (g ▷ Z₂) := by
  unfold Relates at *
  simp only [cable]
  calc X ◁ g ▷ Z₂ ≫ (α_ X Z₁' Z₂).inv ≫ p'.map ▷ Z₂ ≫ (α_ Z₁' X Z₂).hom ≫ Z₁' ◁ q.map ≫
        (α_ Z₁' Z₂ X).inv
      = (α_ X Z₁ Z₂).inv ≫ (X ◁ g ≫ p'.map) ▷ Z₂ ≫ (α_ Z₁' X Z₂).hom ≫ Z₁' ◁ q.map ≫
          (α_ Z₁' Z₂ X).inv := by monoidal
    _ = (α_ X Z₁ Z₂).inv ≫ p.map ▷ Z₂ ≫ (α_ Z₁ X Z₂).hom ≫ (g ▷ (X ⊗ Z₂) ≫ Z₁' ◁ q.map) ≫
          (α_ Z₁' Z₂ X).inv := by rw [hg]; monoidal
    _ = (α_ X Z₁ Z₂).inv ≫ p.map ▷ Z₂ ≫ (α_ Z₁ X Z₂).hom ≫ (Z₁ ◁ q.map ≫ g ▷ (Z₂ ⊗ X)) ≫
          (α_ Z₁' Z₂ X).inv := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- The relation between passages passes to cables on the right. -/
theorem relates_cable_right {X Z₁ Z₂ Z₂' : C} (p : Passage d X Z₁) {q : Passage d X Z₂}
    {q' : Passage d X Z₂'} {h : Z₂ ⟶ Z₂'} (hh : q.Relates q' h) :
    (p.cable q).Relates (p.cable q') (Z₁ ◁ h) := by
  unfold Relates at *
  simp only [cable]
  calc X ◁ Z₁ ◁ h ≫ (α_ X Z₁ Z₂').inv ≫ p.map ▷ Z₂' ≫ (α_ Z₁ X Z₂').hom ≫ Z₁ ◁ q'.map ≫
        (α_ Z₁ Z₂' X).inv
      = (α_ X Z₁ Z₂).inv ≫ ((X ⊗ Z₁) ◁ h ≫ p.map ▷ Z₂') ≫ (α_ Z₁ X Z₂').hom ≫ Z₁ ◁ q'.map ≫
          (α_ Z₁ Z₂' X).inv := by monoidal
    _ = (α_ X Z₁ Z₂).inv ≫ (p.map ▷ Z₂ ≫ (Z₁ ⊗ X) ◁ h) ≫ (α_ Z₁ X Z₂').hom ≫ Z₁ ◁ q'.map ≫
          (α_ Z₁ Z₂' X).inv := by rw [whisker_exchange]
    _ = (α_ X Z₁ Z₂).inv ≫ p.map ▷ Z₂ ≫ (α_ Z₁ X Z₂).hom ≫ Z₁ ◁ (X ◁ h ≫ q'.map) ≫
          (α_ Z₁ Z₂' X).inv := by monoidal
    _ = _ := by rw [hh]; monoidal

/-- **Cabling keeps intertwining.** -/
theorem relates_cable {X Z₁ Z₁' Z₂ Z₂' : C} {p : Passage d X Z₁} {p' : Passage d X Z₁'}
    {q : Passage d X Z₂} {q' : Passage d X Z₂'} {g : Z₁ ⟶ Z₁'} {h : Z₂ ⟶ Z₂'}
    (hg : p.Relates p' g) (hh : q.Relates q' h) : (p.cable q).Relates (p'.cable q') (g ⊗ₘ h) := by
  rw [tensorHom_def]
  exact (relates_cable_left q hg).comp (relates_cable_right p' hh)

/-- Cables of passages are related by inverse associators. -/
theorem relates_cable_assoc_inv {X Z₁ Z₂ Z₃ : C} (p : Passage d X Z₁) (q : Passage d X Z₂)
    (r : Passage d X Z₃) : (p.cable (q.cable r)).Relates ((p.cable q).cable r) (α_ Z₁ Z₂ Z₃).inv := by
  unfold Relates
  simp only [cable]
  monoidal

/-- A passage is related to its cable with the unit passage by the inverse left unitor. -/
theorem relates_unit_left {X Z : C} (q : Passage d X Z) :
    q.Relates ((throughUnit X).cable q) (λ_ Z).inv := by
  unfold Relates
  simp only [cable, throughUnit]
  monoidal

/-- A state transparent for a passage is passed literally in the form of an intertwining from the unit. -/
theorem relates_of_transparent {X Z : C} (p : Passage d X Z) (v : 𝟙_ C ⟶ Z) (h : p.Transparent v) :
    (throughUnit X).Relates p v := by
  unfold Relates
  unfold Transparent at h
  simp only [throughUnit]
  calc X ◁ v ≫ p.map = (ρ_ X).hom ≫ ((ρ_ X).inv ≫ X ◁ v ≫ p.map) := by simp
    _ = _ := by rw [h]; simp

/-- A passage related to the passage through the unit by a state is transparent to that state. -/
theorem transparent_of_relates {X Z : C} (p : Passage d X Z) (v : 𝟙_ C ⟶ Z)
    (h : (throughUnit X).Relates p v) : p.Transparent v := by
  unfold Relates at h
  unfold Transparent
  simp only [throughUnit] at h
  rw [h]; simp

/-- An intertwining carries literally passed states to literally passed states. -/
theorem Relates.transparent {X A B : C} {p : Passage d X A} {q : Passage d X B} {g : A ⟶ B}
    (h : p.Relates q g) {v : 𝟙_ C ⟶ A} (hv : p.Transparent v) : q.Transparent (v ≫ g) :=
  transparent_of_relates _ _ ((relates_of_transparent p v hv).comp h)

/-- A product of literally passed states is passed literally by the cable. -/
theorem transparent_cable {X Z₁ Z₂ : C} {p : Passage d X Z₁} {q : Passage d X Z₂} {v : 𝟙_ C ⟶ Z₁}
    {w : 𝟙_ C ⟶ Z₂} (hv : p.Transparent v) (hw : q.Transparent w) :
    (p.cable q).Transparent ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ w)) :=
  transparent_of_relates _ _ ((relates_unit_left (throughUnit X)).comp
    (relates_cable (relates_of_transparent p v hv) (relates_of_transparent q w hw)))

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The comparison of the word `T T'` with the product of the words `T` and `T'`. -/
def appendHom : ∀ T T' : List Bool, D.wordObj (T ++ T') ⟶ D.wordObj T ⊗ D.wordObj T'
  | [], T' => (λ_ (D.wordObj T')).inv
  | b :: T, T' => (D.letter b ◁ appendHom T T') ≫ (α_ (D.letter b) (D.wordObj T) (D.wordObj T')).inv

/-- The inverse comparison. -/
def appendInv : ∀ T T' : List Bool, D.wordObj T ⊗ D.wordObj T' ⟶ D.wordObj (T ++ T')
  | [], T' => (λ_ (D.wordObj T')).hom
  | b :: T, T' => (α_ (D.letter b) (D.wordObj T) (D.wordObj T')).hom ≫ (D.letter b ◁ appendInv T T')

/-- The append map followed by its inverse is the identity. -/
theorem appendHom_inv : ∀ T T' : List Bool, D.appendHom T T' ≫ D.appendInv T T' = 𝟙 _
  | [], T' => Iso.inv_hom_id _
  | b :: T, T' => by
    change ((D.letter b ◁ D.appendHom T T') ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).hom ≫
      (D.letter b ◁ D.appendInv T T') = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, appendHom_inv T T',
      MonoidalCategory.whiskerLeft_id]

/-- The inverse append map followed by the append map is the identity. -/
theorem appendInv_hom : ∀ T T' : List Bool, D.appendInv T T' ≫ D.appendHom T T' = 𝟙 _
  | [], T' => Iso.hom_inv_id _
  | b :: T, T' => by
    change ((α_ _ _ _).hom ≫ (D.letter b ◁ D.appendInv T T')) ≫ (D.letter b ◁ D.appendHom T T') ≫
      (α_ _ _ _).inv = 𝟙 _
    rw [Category.assoc, ← Category.assoc (D.letter b ◁ _), ← MonoidalCategory.whiskerLeft_comp,
      appendInv_hom T T', MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- **The word `T T'` is the product of the words `T` and `T'`.** -/
def appendIso (T T' : List Bool) : D.wordObj (T ++ T') ≅ D.wordObj T ⊗ D.wordObj T' where
  hom := D.appendHom T T'
  inv := D.appendInv T T'
  hom_inv_id := D.appendHom_inv T T'
  inv_hom_id := D.appendInv_hom T T'

/-- The adjoint of the append map is its inverse. -/
theorem appendHom_adjoint : ∀ T T' : List Bool, d.adjoint (D.appendHom T T') = D.appendInv T T'
  | [], T' => adjoint_leftUnitor_inv d _
  | b :: T, T' => by
    change d.adjoint ((D.letter b ◁ D.appendHom T T') ≫ (α_ _ _ _).inv) =
      (α_ _ _ _).hom ≫ (D.letter b ◁ D.appendInv T T')
    rw [adjoint_comp', adjoint_associator_inv, adjoint_whiskerLeft', appendHom_adjoint T T']

/-- The adjoint of the append comparison of wire words is its inverse. -/
theorem appendIso_adjoint (T T' : List Bool) :
    d.adjoint (D.appendIso T T').hom = (D.appendIso T T').inv := D.appendHom_adjoint T T'

/-- The adjoint of the inverse append comparison is the comparison. -/
theorem appendIso_adjoint_inv (T T' : List Bool) :
    d.adjoint (D.appendIso T T').inv = (D.appendIso T T').hom := by
  rw [← D.appendIso_adjoint, adjoint_adjoint']

/-- Inverse left unitors are actual. -/
theorem leftUnitor_inv_actual (Y : C) : (λ_ Y).inv ∈ act.actual := by
  have := act.adjoint_mem (act.leftUnitor_mem Y); rwa [d.adjoint_leftUnitor] at this

/-- Inverse associators are actual. -/
theorem associator_inv_actual (X Y Z : C) : (α_ X Y Z).inv ∈ act.actual := by
  have := act.adjoint_mem (act.associator_mem X Y Z); rwa [d.adjoint_associator] at this

/-- The append comparisons of wire words are actual. -/
theorem appendIso_hom_actual : ∀ T T' : List Bool, (D.appendIso T T').hom ∈ act.actual
  | [], _ => leftUnitor_inv_actual (act := act) _
  | _ :: T, T' => act.comp_mem (act.whiskerLeft_mem _ (appendIso_hom_actual T T'))
      (associator_inv_actual (act := act) _ _ _)

/-- The inverse append comparisons of wire words are actual. -/
theorem appendIso_inv_actual (T T' : List Bool) : (D.appendIso T T').inv ∈ act.actual := by
  rw [← appendIso_adjoint]; exact act.adjoint_mem (D.appendIso_hom_actual T T')

/-- **The cabled passage through `T T'` is the cable of the passages through `T` and `T'`.** -/
theorem relates_append {X : C} (q : ∀ b, Passage d X (D.letter b)) : ∀ T T' : List Bool,
    (D.cablePassage q (T ++ T')).Relates ((D.cablePassage q T).cable (D.cablePassage q T'))
      (D.appendIso T T').hom
  | [], _ => Passage.relates_unit_left _
  | b :: T, T' =>
    (Passage.relates_cable_right (q b) (relates_append q T T')).comp
      (Passage.relates_cable_assoc_inv _ _ _)

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
open SymPlGH.Decision.Spaces.Pair (ract)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- **An alphabet realized in words of `W` and `Wᵛ`** (Section 15): each letter has an actual isometric
inclusion into a word in `W`, `Wᵛ` and a state with a left inverse. -/
structure Realized (D : ChainData d act) (L : Type) where
  obj : L → C
  word : L → List Bool
  ι : ∀ l, obj l ⟶ D.wordObj (word l)
  ι_actual : ∀ l, ι l ∈ act.actual
  ι_iso : ∀ l, ι l ≫ d.adjoint (ι l) = 𝟙 _
  σ : ∀ l, 𝟙_ C ⟶ obj l
  ρ : ∀ l, obj l ⟶ 𝟙_ C
  σ_ρ : ∀ l, σ l ≫ ρ l = 𝟙 _

/-- **The anchor rule** (Lemma 15.16 on the block of each position, with anchors from the unit): an actual map
`f` of words supported on the block of a position `z` (`f (· z) = f`), carrying a state `g` to a state `h`, both
satisfying the naturality equation, with a map carrying `h` to `z`, satisfies the naturality
equation. At `z = 1` it is Lemma 15.16 for an anchor
with a left inverse (`AnchorLaw.of_retraction`); its case `g = h`, `f` an actual projection fixing `g`, is the
projection rule Lemma 15.16. -/
def AnchorLaw {D : ChainData d act} {X : C} (r : ∀ T, Passage d X (D.wordObj T)) : Prop :=
  ∀ (T T' : List Bool) (f : D.wordObj T ⟶ D.wordObj T'), f ∈ act.actual →
    ∀ (g : D.wordObj [] ⟶ D.wordObj T) (h : D.wordObj [] ⟶ D.wordObj T') (z : 𝟙_ C ⟶ 𝟙_ C)
      (ρ : D.wordObj T' ⟶ 𝟙_ C), g ≫ f = h → WordNatural r g → WordNatural r h → h ≫ ρ = z →
      f ≫ ract z (D.wordObj T') = f → WordNatural r f

/-- **The anchor rule for an anchor with a left inverse** (Lemma 15.16): the anchor law at the unit position. -/
theorem AnchorLaw.of_retraction {D : ChainData d act} {X : C} {r : ∀ T, Passage d X (D.wordObj T)}
    (law : AnchorLaw r) {T T' : List Bool} {f : D.wordObj T ⟶ D.wordObj T'} (hf : f ∈ act.actual)
    {g : D.wordObj [] ⟶ D.wordObj T} {h : D.wordObj [] ⟶ D.wordObj T'} (e : g ≫ f = h) (hg : WordNatural r g)
    (hh : WordNatural r h) {ρ : D.wordObj T' ⟶ 𝟙_ C} (hρ : h ≫ ρ = 𝟙 _) : WordNatural r f :=
  law T T' f hf g h (𝟙 _) ρ e hg hh hρ (by rw [ract_one, Category.comp_id])

/-- A state of a word passed literally by a cabled passage satisfies the naturality equation for it. -/
theorem wordNatural_of_transparent {D : ChainData d act} {X : C} (q : ∀ b, Passage d X (D.letter b))
    {T : List Bool} (y : D.wordObj [] ⟶ D.wordObj T) (h : (D.cablePassage q T).Transparent y) :
    WordNatural (D.cablePassage q) y :=
  Passage.relates_of_transparent _ y h

namespace Realized

variable {D : ChainData d act} {L : Type} (A : Realized D L)

/-- The realization word of a word in the alphabet: the concatenation. -/
def rword : FreeMonoidalCategory L → List Bool
  | .of l => A.word l
  | .unit => []
  | .tensor U V => rword U ++ rword V

/-- The realization of a word: the products of the inclusions of its letters. -/
def rincl : ∀ w, aread A.obj w ⟶ D.wordObj (A.rword w)
  | .of l => A.ι l
  | .unit => 𝟙 _
  | .tensor U V => (rincl U ⊗ₘ rincl V) ≫ (D.appendIso _ _).inv

/-- The realized inclusions of words are isometries. -/
theorem rincl_iso : ∀ w, A.rincl w ≫ d.adjoint (A.rincl w) = 𝟙 _
  | .of l => A.ι_iso l
  | .unit => by
    change 𝟙 (𝟙_ C) ≫ d.adjoint (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
    rw [d.adjoint_id, Category.comp_id]
  | .tensor U V => by
    change ((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) ≫
      d.adjoint ((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) = 𝟙 (aread A.obj U ⊗ aread A.obj V)
    rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom',
      Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom, rincl_iso U, rincl_iso V,
      id_tensorHom_id]

/-- The realized inclusions of words are actual. -/
theorem rincl_actual : ∀ w, A.rincl w ∈ act.actual
  | .of l => A.ι_actual l
  | .unit => act.id_mem _
  | .tensor U V => by
    refine act.comp_mem ?_ (D.appendIso_inv_actual _ _)
    rw [tensorHom_def]
    exact act.comp_mem (act.whiskerRight_mem _ (rincl_actual U)) (act.whiskerLeft_mem _ (rincl_actual V))

/-- The product state of a word. -/
def rstate : ∀ w, 𝟙_ C ⟶ aread A.obj w
  | .of l => A.σ l
  | .unit => 𝟙 _
  | .tensor U V => (λ_ (𝟙_ C)).inv ≫ (rstate U ⊗ₘ rstate V)

/-- The left inverse of the product state. -/
def rretr : ∀ w, aread A.obj w ⟶ 𝟙_ C
  | .of l => A.ρ l
  | .unit => 𝟙 _
  | .tensor U V => (rretr U ⊗ₘ rretr V) ≫ (λ_ (𝟙_ C)).hom

/-- The realized state of a word followed by its realized retraction is the identity. -/
theorem rstate_rretr : ∀ w, A.rstate w ≫ A.rretr w = 𝟙 _
  | .of l => A.σ_ρ l
  | .unit => Category.id_comp _
  | .tensor U V => by
    change ((λ_ (𝟙_ C)).inv ≫ (A.rstate U ⊗ₘ A.rstate V)) ≫ (A.rretr U ⊗ₘ A.rretr V) ≫ (λ_ (𝟙_ C)).hom = _
    rw [Category.assoc, ← Category.assoc (A.rstate U ⊗ₘ A.rstate V), tensorHom_comp_tensorHom,
      rstate_rretr U, rstate_rretr V, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

/-- The included state of a letter is fixed by the range of the inclusion. -/
theorem state_fix (l : L) : (A.σ l ≫ A.ι l) ≫ d.adjoint (A.ι l) ≫ A.ι l = A.σ l ≫ A.ι l := by
  simp only [Category.assoc, reassoc_of% (A.ι_iso l)]

/-- The state of a letter, included and retracted, is the identity. -/
theorem state_retract (l : L) : (A.σ l ≫ A.ι l) ≫ d.adjoint (A.ι l) ≫ A.ρ l = 𝟙 _ := by
  simp only [Category.assoc, reassoc_of% (A.ι_iso l), A.σ_ρ]

/-- The realized state of a word, included and retracted, is the identity. -/
theorem rstate_retract (w : FreeMonoidalCategory L) :
    (A.rstate w ≫ A.rincl w) ≫ d.adjoint (A.rincl w) ≫ A.rretr w = 𝟙 _ := by
  simp only [Category.assoc, reassoc_of% (A.rincl_iso w), A.rstate_rretr]

/-- A map fixing the realized states, conjugated by the inclusions, still sends state to state. -/
theorem rstate_realize {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V)
    (hg : A.rstate U ≫ g = A.rstate V) :
    (A.rstate U ≫ A.rincl U) ≫ d.adjoint (A.rincl U) ≫ g ≫ A.rincl V = A.rstate V ≫ A.rincl V := by
  simp only [Category.assoc, reassoc_of% (A.rincl_iso U)]
  rw [← Category.assoc, hg]

/-! ### The passages of an object through the letters -/

variable {X : C} (q : ∀ b, Passage d X (D.letter b))

/-- The range projection of a realization passes the cabled passage (Lemma 15.16 at the realization). -/
def Rule : Prop := ∀ l, (X ◁ (d.adjoint (A.ι l) ≫ A.ι l)) ≫ (D.cablePassage q (A.word l)).map =
  (D.cablePassage q (A.word l)).map ≫ ((d.adjoint (A.ι l) ≫ A.ι l) ▷ X)

/-- The cabled passage passes every realized letter state literally. -/
def StatesPass : Prop := ∀ l, (D.cablePassage q (A.word l)).Transparent (A.σ l ≫ A.ι l)

/-- **(Lemma 15.16) at the realizations**: the range projection of each realization fixes the realized state,
which the cable passes literally and whose tensor factor is faithful, so it passes the cable. -/
theorem rule_of_law (law : AnchorLaw (D.cablePassage q)) (states : A.StatesPass q) : A.Rule q :=
  fun l => law.of_retraction (act.comp_mem (act.adjoint_mem (A.ι_actual l)) (A.ι_actual l))
    (A.state_fix l) (wordNatural_of_transparent q _ (states l))
    (wordNatural_of_transparent q _ (states l)) (A.state_retract l)

variable {q}

/-- **The passages through the letters**: the cabled passages compressed to the realizations. -/
def rLetters (rule : A.Rule q) : ALetters d A.obj X := fun l =>
  (D.cablePassage q (A.word l)).restrictCarrier (A.ι l) (A.ι_iso l) (rule l)

/-- **The realization of a word intertwines** the cable of the compressed letter passages with the cabled
passage through its realization word. -/
theorem relates_rincl (rule : A.Rule q) : ∀ w,
    ((A.rLetters rule).word w).Relates (D.cablePassage q (A.rword w)) (A.rincl w)
  | .of l => Passage.restrictCarrier_intertwines _ (A.ι l) (A.ι_iso l) (rule l)
  | .unit => Passage.relates_id _
  | .tensor U V =>
    (Passage.relates_cable (relates_rincl rule U) (relates_rincl rule V)).comp
      (D.relates_append q (A.rword U) (A.rword V)).inv

/-- The passage through a word is the compression of the cabled passage through its realization word. -/
theorem word_map (rule : A.Rule q) (w : FreeMonoidalCategory L) :
    ((A.rLetters rule).word w).map =
      (X ◁ A.rincl w) ≫ (D.cablePassage q (A.rword w)).map ≫ (d.adjoint (A.rincl w) ▷ X) := by
  have h := A.relates_rincl rule w
  unfold Passage.Relates at h
  rw [← Category.assoc, h, Category.assoc, ← comp_whiskerRight, A.rincl_iso, id_whiskerRight,
    Category.comp_id]

/-- The realized map of a map of words. -/
def realize {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V) :
    D.wordObj (A.rword U) ⟶ D.wordObj (A.rword V) :=
  d.adjoint (A.rincl U) ≫ g ≫ A.rincl V

/-- **Transfer of naturality**: a map of words whose realization satisfies the naturality equation for the cabled
passages is natural for the compressed passages. -/
theorem relates_of_realize (rule : A.Rule q) {U V : FreeMonoidalCategory L}
    (g : aread A.obj U ⟶ aread A.obj V) (h : WordNatural (D.cablePassage q) (A.realize g)) :
    (X ◁ g) ≫ ((A.rLetters rule).word V).map = ((A.rLetters rule).word U).map ≫ (g ▷ X) := by
  unfold WordNatural at h
  have eg : g ≫ A.rincl V = A.rincl U ≫ A.realize g := by
    unfold realize
    rw [← Category.assoc (A.rincl U), A.rincl_iso, Category.id_comp]
  rw [A.word_map rule V, A.word_map rule U]
  calc X ◁ g ≫ X ◁ A.rincl V ≫ (D.cablePassage q (A.rword V)).map ≫ d.adjoint (A.rincl V) ▷ X
      = X ◁ (g ≫ A.rincl V) ≫ (D.cablePassage q (A.rword V)).map ≫ d.adjoint (A.rincl V) ▷ X := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = X ◁ A.rincl U ≫ (X ◁ A.realize g ≫ (D.cablePassage q (A.rword V)).map) ≫
          d.adjoint (A.rincl V) ▷ X := by
        rw [eg, MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]
    _ = X ◁ A.rincl U ≫ (D.cablePassage q (A.rword U)).map ≫ (A.realize g ≫ d.adjoint (A.rincl V)) ▷ X := by
        rw [h]; simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by
        unfold realize
        simp only [Category.assoc, A.rincl_iso, Category.comp_id, comp_whiskerRight]

/-- The product state of a word is passed literally by the compressed letter passages. -/
theorem transparent_rstate (rule : A.Rule q) (states : A.StatesPass q) :
    ∀ w, ((A.rLetters rule).word w).Transparent (A.rstate w)
  | .of l => transparent_restrictCarrier _ (A.ι l) (A.ι_iso l) (rule l) _ (states l)
  | .unit => by
    unfold Passage.Transparent
    change (ρ_ X).inv ≫ X ◁ 𝟙 _ ≫ (ρ_ X).hom ≫ (λ_ X).inv = (λ_ X).inv ≫ 𝟙 _ ▷ X
    simp
  | .tensor U V => Passage.transparent_cable (transparent_rstate rule states U)
      (transparent_rstate rule states V)

/-- The realized product state is passed literally by the cabled passage. -/
theorem transparent_realized (rule : A.Rule q) (states : A.StatesPass q) (w : FreeMonoidalCategory L) :
    (D.cablePassage q (A.rword w)).Transparent (A.rstate w ≫ A.rincl w) :=
  (A.relates_rincl rule w).transparent (A.transparent_rstate rule states w)

/-- **The anchor rule of Lemma 15.16, with the unit anchor**: a map of words carrying the product state to the
product state, whose realization is actual, is natural for the compressed passages. The anchor is the realized
product state, passed literally, with a left inverse. -/
theorem natural_of_state (law : AnchorLaw (D.cablePassage q)) (rule : A.Rule q)
    (states : A.StatesPass q) {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V)
    (hg : A.rstate U ≫ g = A.rstate V) (actual : A.realize g ∈ act.actual) :
    (X ◁ g) ≫ ((A.rLetters rule).word V).map = ((A.rLetters rule).word U).map ≫ (g ▷ X) :=
  A.relates_of_realize rule g (law.of_retraction actual (A.rstate_realize g hg)
    (wordNatural_of_transparent q _ (A.transparent_realized rule states U))
    (wordNatural_of_transparent q _ (A.transparent_realized rule states V)) (A.rstate_retract V))

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
