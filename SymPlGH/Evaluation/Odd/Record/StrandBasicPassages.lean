module

public import SymPlGH.Evaluation.Odd.Record.OpeningWords
public import SymPlGH.Evaluation.Odd.Detectors.Supported
public import SymPlGH.Evaluation.Odd.Detectors.LetterFlip
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDualPass

/-!
# The passages of the two strands of a host through the letters of a record (Lemma 15.16)

Lemma 15.16 (the chains `R : P W → W P` and `S : Q W → W Q`, natural for the product, the
unit and the dagger Frobenius structure of the probe, with unitary genuine mates), Lemma 15.16 (for every independent
word `T` in `W` and `Wᵛ` the passages of `P_p` through `pTp` and of `Q_l` through `lTl` are defined by `R` and `S`;
the crossing `C` of the two probes, natural through `W`, `Wᵛ` and every independent
word; the passage of such a word through `C` is the cable of the fine passages).

* `basicWord Y`, `basicCable r`: the word of a family of objects `Y : ω → C`, and the passage of an object through it
  cabled letter after letter from its passages `r x` through the letters; maps of passing objects natural through
  every letter are natural through every word (`basicCable_objNatural`, `basicCable_objNatural_tensorLeft`,
  `basicCable_objNatural_ofUnit`).
* `basicWordPass r T u`: the passage through an object `L` identified with a word `T` by a unitary `u : L → basicWord Y T`,
  the cable through the word compressed along `u`, with the same laws (`basicWordPass_objNatural`,
  `basicWordPass_objNatural_tensorLeft`, `basicWordPass_objNatural_ofUnit`) and the transparency of states
  (`basicWordPass_cable_transparent`).
* `OpeningWireFamily.StrandLetterPassages Wf ic X v τ κ`: the passages of the two strands `X true`, `X false` of a
  host through the chain word of every letter, natural for the vacuum projections, the products and the units of
  the strands and for the passage `τ` of `X false` through `X true`, with the cups `κ` of the pairs passing the
  cables.
* `OpeningWireFamily.StrandBasicPassages X v τ Y`: the same passages through a family of objects, and
  `StrandBasicPassages.toLetters`: when the chain word of every letter is a word in the objects up to a unitary,
  the passages through the letters (Lemma 15.16).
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
variable {d : MonoidalDagger C}

/-- **A map of products natural through two carriers is natural through their cable.** -/
theorem ObjNatural.cable_tensorLeft {A B E Z₁ Z₂ : C} {p₁ : Passage d A Z₁} {p₂ : Passage d B Z₁}
    {q₁ : Passage d A Z₂} {q₂ : Passage d B Z₂} {t₁ : Passage d E Z₁} {t₂ : Passage d E Z₂} {g : A ⊗ B ⟶ E}
    (hp : ObjNatural (p₁.tensorLeft p₂) t₁ g) (hq : ObjNatural (q₁.tensorLeft q₂) t₂ g) :
    ObjNatural ((p₁.cable q₁).tensorLeft (p₂.cable q₂)) (t₁.cable t₂) g :=
  ObjNatural.congr (tensorLeft_cable_map p₁ q₁ p₂ q₂).symm rfl (ObjNatural.cable hp hq)

/-- **A map out of the unit natural through two carriers is natural through their cable.** -/
theorem ObjNatural.cable_ofUnit {B Z₁ Z₂ : C} {p : Passage d B Z₁} {q : Passage d B Z₂} {g : 𝟙_ C ⟶ B}
    (hp : ObjNatural (Passage.ofUnit Z₁) p g) (hq : ObjNatural (Passage.ofUnit Z₂) q g) :
    ObjNatural (Passage.ofUnit (Z₁ ⊗ Z₂)) (p.cable q) g :=
  ObjNatural.congr (ofUnit_cable_map Z₁ Z₂) rfl (ObjNatural.cable hp hq)

/-- Every map is natural for the passages through the unit. -/
theorem ObjNatural.throughUnit {A B : C} (g : A ⟶ B) :
    ObjNatural (Passage.throughUnit (d := d) A) (Passage.throughUnit B) g := by
  unfold ObjNatural Passage.throughUnit
  simp only
  rw [rightUnitor_naturality_assoc, leftUnitor_inv_naturality, Category.assoc]

/-- The passage of a product through the unit is the passage of the product. -/
theorem tensorLeft_throughUnit_map (A B : C) :
    ((Passage.throughUnit (d := d) A).tensorLeft (Passage.throughUnit B)).map =
      (Passage.throughUnit (d := d) (A ⊗ B)).map := by
  simp only [Passage.tensorLeft, Passage.throughUnit]
  monoidal

/-- A map out of the unit is natural for the passages through the unit. -/
theorem ObjNatural.ofUnit_throughUnit {B : C} (g : 𝟙_ C ⟶ B) :
    ObjNatural (Passage.ofUnit (d := d) (𝟙_ C)) (Passage.throughUnit B) g := by
  unfold ObjNatural
  simp only [Passage.ofUnit, Passage.throughUnit]
  monoidal

/-- **The compression of a cable to the sources of two isometries** is the cable of the compressions. -/
theorem restrictCarrier_cable_map {X T₁ T₂ L₁ L₂ : C} (p : Passage d X T₁) (q : Passage d X T₂)
    (u₁ : L₁ ⟶ T₁) (u₂ : L₂ ⟶ T₂) (iso₁ : u₁ ≫ d.adjoint u₁ = 𝟙 L₁) (iso₂ : u₂ ≫ d.adjoint u₂ = 𝟙 L₂)
    (iso : (u₁ ⊗ₘ u₂) ≫ d.adjoint (u₁ ⊗ₘ u₂) = 𝟙 (L₁ ⊗ L₂))
    (r₁ : (X ◁ (d.adjoint u₁ ≫ u₁)) ≫ p.map = p.map ≫ ((d.adjoint u₁ ≫ u₁) ▷ X))
    (r₂ : (X ◁ (d.adjoint u₂ ≫ u₂)) ≫ q.map = q.map ≫ ((d.adjoint u₂ ≫ u₂) ▷ X))
    (r : (X ◁ (d.adjoint (u₁ ⊗ₘ u₂) ≫ (u₁ ⊗ₘ u₂))) ≫ (p.cable q).map =
      (p.cable q).map ≫ ((d.adjoint (u₁ ⊗ₘ u₂) ≫ (u₁ ⊗ₘ u₂)) ▷ X)) :
    ((p.restrictCarrier u₁ iso₁ r₁).cable (q.restrictCarrier u₂ iso₂ r₂)).map =
      ((p.cable q).restrictCarrier (u₁ ⊗ₘ u₂) iso r).map := by
  have hc := Passage.relates_cable (Passage.restrictCarrier_intertwines p u₁ iso₁ r₁)
    (Passage.restrictCarrier_intertwines q u₂ iso₂ r₂)
  unfold Passage.Relates at hc
  show _ = (X ◁ (u₁ ⊗ₘ u₂)) ≫ (p.cable q).map ≫ (d.adjoint (u₁ ⊗ₘ u₂) ▷ X)
  rw [← Category.assoc, hc, Category.assoc, ← MonoidalCategory.comp_whiskerRight, iso,
    MonoidalCategory.id_whiskerRight, Category.comp_id]

/-- The projection rule along a unitary holds for every passage. -/
theorem rule_of_coiso {X T L : C} (p : Passage d X T) (u : L ⟶ T) (coiso : d.adjoint u ≫ u = 𝟙 T) :
    (X ◁ (d.adjoint u ≫ u)) ≫ p.map = p.map ≫ ((d.adjoint u ≫ u) ▷ X) := by
  rw [coiso, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Category.comp_id]

/-- The tensor product of two isometries is an isometry. -/
theorem tensorHom_iso_of {L₁ L₂ T₁ T₂ : C} {u₁ : L₁ ⟶ T₁} {u₂ : L₂ ⟶ T₂} (h₁ : u₁ ≫ d.adjoint u₁ = 𝟙 L₁)
    (h₂ : u₂ ≫ d.adjoint u₂ = 𝟙 L₂) : (u₁ ⊗ₘ u₂) ≫ d.adjoint (u₁ ⊗ₘ u₂) = 𝟙 (L₁ ⊗ L₂) := by
  rw [MonoidalCategory.tensorHom_def, adjoint_comp', adjoint_whiskerRight', adjoint_whiskerLeft']
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₂, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← MonoidalCategory.comp_whiskerRight, h₁, MonoidalCategory.id_whiskerRight]

/-- The tensor product of two coisometries is a coisometry. -/
theorem tensorHom_coiso_of {L₁ L₂ T₁ T₂ : C} {u₁ : L₁ ⟶ T₁} {u₂ : L₂ ⟶ T₂} (h₁ : d.adjoint u₁ ≫ u₁ = 𝟙 T₁)
    (h₂ : d.adjoint u₂ ≫ u₂ = 𝟙 T₂) : d.adjoint (u₁ ⊗ₘ u₂) ≫ (u₁ ⊗ₘ u₂) = 𝟙 (T₁ ⊗ T₂) := by
  rw [MonoidalCategory.tensorHom_def, adjoint_comp', adjoint_whiskerRight', adjoint_whiskerLeft']
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, h₁, MonoidalCategory.id_whiskerRight, Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp, h₂, MonoidalCategory.whiskerLeft_id]

section Word

variable {ω : Type*} (Y : ω → C)

/-- **The word of a family of objects**, the empty word the unit. -/
def basicWord : List ω → C
  | [] => 𝟙_ C
  | x :: T => Y x ⊗ basicWord T

/-- The basic word of the empty list is the unit. -/
@[simp] theorem basicWord_nil : basicWord Y [] = 𝟙_ C := rfl

/-- The basic word of `x :: T` is `Y x` tensored with the basic word of `T`. -/
@[simp] theorem basicWord_cons (x : ω) (T : List ω) : basicWord Y (x :: T) = Y x ⊗ basicWord Y T := rfl

variable {Y} {X : C}

/-- **The passage through a word**, cabled letter after letter (for Theorem 15.20). -/
def basicCable (r : ∀ x, Passage d X (Y x)) : ∀ T, Passage d X (basicWord Y T)
  | [] => Passage.throughUnit X
  | x :: T => (r x).cable (basicCable r T)

/-- The basic cable of the empty list is the passage through the unit. -/
@[simp] theorem basicCable_nil (r : ∀ x, Passage d X (Y x)) : basicCable r [] = Passage.throughUnit X := rfl

/-- The basic cable of `x :: T` is the cable of the passage of `x` with that of `T`. -/
@[simp] theorem basicCable_cons (r : ∀ x, Passage d X (Y x)) (x : ω) (T : List ω) :
    basicCable r (x :: T) = (r x).cable (basicCable r T) := rfl

/-- **A map natural for the passages through every letter is natural for the passages through every word.** -/
theorem basicCable_objNatural {A B : C} {r : ∀ x, Passage d A (Y x)} {s : ∀ x, Passage d B (Y x)} {g : A ⟶ B}
    (h : ∀ x, ObjNatural (r x) (s x) g) : ∀ T, ObjNatural (basicCable r T) (basicCable s T) g
  | [] => ObjNatural.throughUnit g
  | x :: T => ObjNatural.cable (h x) (basicCable_objNatural h T)

/-- **A map of products natural through every letter is natural through every word.** -/
theorem basicCable_objNatural_tensorLeft {A B E : C} {r : ∀ x, Passage d A (Y x)}
    {s : ∀ x, Passage d B (Y x)} {t : ∀ x, Passage d E (Y x)} {g : A ⊗ B ⟶ E}
    (h : ∀ x, ObjNatural ((r x).tensorLeft (s x)) (t x) g) :
    ∀ T, ObjNatural ((basicCable r T).tensorLeft (basicCable s T)) (basicCable t T) g
  | [] => ObjNatural.congr (tensorLeft_throughUnit_map A B).symm rfl (ObjNatural.throughUnit g)
  | x :: T => ObjNatural.cable_tensorLeft (h x) (basicCable_objNatural_tensorLeft h T)

/-- **The passage of a product through a word** is the cable of the passages of the product through its letters. -/
theorem basicCable_tensorLeft_map {A B : C} (r : ∀ x, Passage d A (Y x)) (s : ∀ x, Passage d B (Y x)) :
    ∀ T, ((basicCable r T).tensorLeft (basicCable s T)).map =
      (basicCable (fun x => (r x).tensorLeft (s x)) T).map
  | [] => tensorLeft_throughUnit_map A B
  | x :: T => (tensorLeft_cable_map (r x) (basicCable r T) (s x) (basicCable s T)).trans
      (cable_map_congr rfl (basicCable_tensorLeft_map r s T))

/-- **A map out of the unit natural through every letter is natural through every word.** -/
theorem basicCable_objNatural_ofUnit {B : C} {s : ∀ x, Passage d B (Y x)} {g : 𝟙_ C ⟶ B}
    (h : ∀ x, ObjNatural (Passage.ofUnit (Y x)) (s x) g) :
    ∀ T, ObjNatural (Passage.ofUnit (basicWord Y T)) (basicCable s T) g
  | [] => ObjNatural.ofUnit_throughUnit g
  | x :: T => ObjNatural.cable_ofUnit (h x) (basicCable_objNatural_ofUnit h T)

variable {L : C}

/-- **The passage through an object identified with a word by a unitary**: the cable through the word, compressed
along the unitary. -/
def basicWordPass (r : ∀ x, Passage d X (Y x)) (T : List ω) (u : L ⟶ basicWord Y T) (iso : u ≫ d.adjoint u = 𝟙 L)
    (coiso : d.adjoint u ≫ u = 𝟙 (basicWord Y T)) : Passage d X L :=
  (basicCable r T).restrictCarrier u iso (rule_of_coiso _ _ coiso)

variable {T : List ω} {u : L ⟶ basicWord Y T} (iso : u ≫ d.adjoint u = 𝟙 L)
  (coiso : d.adjoint u ≫ u = 𝟙 (basicWord Y T))

/-- A map natural through every letter is natural through the compressed word. -/
theorem basicWordPass_objNatural {A B : C} {r : ∀ x, Passage d A (Y x)} {s : ∀ x, Passage d B (Y x)} {g : A ⟶ B}
    (h : ∀ x, ObjNatural (r x) (s x) g) : ObjNatural (basicWordPass r T u iso coiso) (basicWordPass s T u iso coiso) g :=
  ObjNatural.restrictCarrier u iso _ _ (basicCable_objNatural h T)

/-- The passage of a product through the compressed word is the compression of the cable of its passages. -/
theorem basicWordPass_tensorLeft_map {A B : C} (r : ∀ x, Passage d A (Y x)) (s : ∀ x, Passage d B (Y x)) :
    ((basicWordPass r T u iso coiso).tensorLeft (basicWordPass s T u iso coiso)).map =
      (basicWordPass (fun x => (r x).tensorLeft (s x)) T u iso coiso).map := by
  unfold basicWordPass
  rw [← Passage.restrictCarrier_tensorLeft _ _ u iso _ _ (rule_of_coiso _ _ coiso)]
  show (A ⊗ B) ◁ u ≫ ((basicCable r T).tensorLeft (basicCable s T)).map ≫ d.adjoint u ▷ (A ⊗ B) =
    (A ⊗ B) ◁ u ≫ (basicCable (fun x => (r x).tensorLeft (s x)) T).map ≫ d.adjoint u ▷ (A ⊗ B)
  rw [basicCable_tensorLeft_map]

/-- A map of products natural through every letter is natural through the compressed word. -/
theorem basicWordPass_objNatural_tensorLeft {A B E : C} {r : ∀ x, Passage d A (Y x)} {s : ∀ x, Passage d B (Y x)}
    {t : ∀ x, Passage d E (Y x)} {g : A ⊗ B ⟶ E} (h : ∀ x, ObjNatural ((r x).tensorLeft (s x)) (t x) g) :
    ObjNatural ((basicWordPass r T u iso coiso).tensorLeft (basicWordPass s T u iso coiso)) (basicWordPass t T u iso coiso) g :=
  ObjNatural.congr (Passage.restrictCarrier_tensorLeft _ _ u iso _ _ (rule_of_coiso _ _ coiso)) rfl
    (ObjNatural.restrictCarrier u iso _ _ (basicCable_objNatural_tensorLeft h T))

/-- A map out of the unit natural through every letter is natural through the compressed word. -/
theorem basicWordPass_objNatural_ofUnit {B : C} {s : ∀ x, Passage d B (Y x)} {g : 𝟙_ C ⟶ B}
    (h : ∀ x, ObjNatural (Passage.ofUnit (Y x)) (s x) g) :
    ObjNatural (Passage.ofUnit L) (basicWordPass s T u iso coiso) g :=
  ObjNatural.congr (Passage.ofUnit_restrictCarrier_map u iso) rfl
    (ObjNatural.restrictCarrier u iso (Passage.rule_ofUnit u) _ (basicCable_objNatural_ofUnit h T))

/-- **A state passing the cable of two words passes the cable of their compressions.** -/
theorem basicWordPass_cable_transparent {L₂ : C} {T₂ : List ω} {u₂ : L₂ ⟶ basicWord Y T₂}
    (iso₂ : u₂ ≫ d.adjoint u₂ = 𝟙 L₂) (coiso₂ : d.adjoint u₂ ≫ u₂ = 𝟙 (basicWord Y T₂))
    (r : ∀ x, Passage d X (Y x)) (κ : 𝟙_ C ⟶ L ⊗ L₂)
    (h : ((basicCable r T).cable (basicCable r T₂)).Transparent (κ ≫ (u ⊗ₘ u₂))) :
    ((basicWordPass r T u iso coiso).cable (basicWordPass r T₂ u₂ iso₂ coiso₂)).Transparent κ := by
  have hiso := tensorHom_iso_of iso iso₂
  have hcoiso := tensorHom_coiso_of coiso coiso₂
  have e := restrictCarrier_cable_map (basicCable r T) (basicCable r T₂) u u₂ iso iso₂ hiso
    (rule_of_coiso _ _ coiso) (rule_of_coiso _ _ coiso₂) (rule_of_coiso _ _ hcoiso)
  have ht := transparent_restrictCarrier _ _ hiso (rule_of_coiso _ _ hcoiso) κ h
  unfold Passage.Transparent at ht ⊢
  unfold basicWordPass
  rw [e]
  exact ht

end Word

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {Ps : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π Ps) {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)

/-- **The passages of the two strands of a host through every letter** (for Theorem 15.20): the
passages of the strands `X true` and `X false` of the host `X true ⊗ X false` through
the chain word of every letter, natural for the vacuum projections `v q`, the products and the units of the strands
and for the passage `τ` of `X false` through `X true`, the exchange of the host product, with the cups `κ` of the pairs
passing the cables through the two letters of a pair. -/
structure StrandLetterPassages (X : Bool → FrobeniusAlgebra (bimMonoidalDagger (F := Fo)))
    (v : ∀ q, (X q).obj ⟶ (X q).obj) (τ : (X false).obj ⊗ (X true).obj ⟶ (X true).obj ⊗ (X false).obj)
    (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))]) where
  /-- The passage of the strand `q` through the chain word of the letter `c`. -/
  pass : ∀ (q : Bool) (c : Fin R.letters), Structure.Passage bimMonoidalDagger (X q).obj (Wf.chainWord [ic c])
  /-- The passages are natural for the vacuum projection of the strand. -/
  vac_natural : ∀ q c, ObjNatural (pass q c) (pass q c) (v q)
  /-- The passages are natural for the product of the strand. -/
  mul_natural : ∀ q c, ObjNatural ((pass q c).tensorLeft (pass q c)) (pass q c) (X q).mul
  /-- The passages are natural for the unit of the strand. -/
  unit_natural : ∀ q c, ObjNatural (Structure.Passage.ofUnit (Wf.chainWord [ic c])) (pass q c) (X q).unit
  /-- The passages are natural for the passage `τ` of `X false` through `X true`, the exchange of the host
  product. -/
  twist_natural : ∀ c, ObjNatural ((pass false c).tensorLeft (pass true c)) ((pass true c).tensorLeft (pass false c)) τ
  /-- The cups of the pairs pass the cables of the passages through the two letters of a pair. -/
  cup_transparent : ∀ q (c : Fin p), ((pass q (base c)).cable (pass q (R.dual (base c)))).Transparent (κ c)

/-- **The passages of the two strands of a host through a family of objects** (Lemma 15.16): the passages of the strands
`X q` through every object, natural for the vacuum projections, the products and the units of the strands, and for the
passage `τ` of `X false` through `X true`. -/
structure StrandBasicPassages (X : Bool → FrobeniusAlgebra (bimMonoidalDagger (F := Fo)))
    (v : ∀ q, (X q).obj ⟶ (X q).obj) (τ : (X false).obj ⊗ (X true).obj ⟶ (X true).obj ⊗ (X false).obj)
    {ω : Type} (Y : ω → BimCat Fo) where
  /-- The passage of the strand `q` through an object. -/
  pass : ∀ (q : Bool) (x : ω), Structure.Passage bimMonoidalDagger (X q).obj (Y x)
  /-- The passages are natural for the vacuum projection of the strand. -/
  vac_natural : ∀ q x, ObjNatural (pass q x) (pass q x) (v q)
  /-- The passages are natural for the product of the strand. -/
  mul_natural : ∀ q x, ObjNatural ((pass q x).tensorLeft (pass q x)) (pass q x) (X q).mul
  /-- The passages are natural for the unit of the strand. -/
  unit_natural : ∀ q x, ObjNatural (Structure.Passage.ofUnit (Y x)) (pass q x) (X q).unit
  /-- The passages are natural for the passage `τ` of `X false` through `X true`. -/
  twist_natural : ∀ x, ObjNatural ((pass false x).tensorLeft (pass true x)) ((pass true x).tensorLeft (pass false x)) τ

namespace StrandBasicPassages

variable {Wf ic} {X : Bool → FrobeniusAlgebra (bimMonoidalDagger (F := Fo))} {v : ∀ q, (X q).obj ⟶ (X q).obj}
  {τ : (X false).obj ⊗ (X true).obj ⟶ (X true).obj ⊗ (X false).obj} {ω : Type} {Y : ω → BimCat Fo}
  (S : StrandBasicPassages X v τ Y)
  (word : Fin R.letters → List ω) (φ : ∀ c, Wf.chainWord [ic c] ⟶ basicWord Y (word c))
  (hφ : ∀ c, φ c ≫ bimMonoidalDagger.adjoint (φ c) = 𝟙 _)
  (hφ' : ∀ c, bimMonoidalDagger.adjoint (φ c) ≫ φ c = 𝟙 _)
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])

/-- **The passages of the strands through every letter from their passages through a family of objects**
(for Theorem 15.20): when the chain word of every letter is a word in the objects up to a unitary `φ`, the
cables through the words read through the unitaries, the cups of the pairs passing the cables of the words. -/
def toLetters
    (hcup : ∀ q (c : Fin p), ((basicCable (S.pass q) (word (base c))).cable
      (basicCable (S.pass q) (word (R.dual (base c))))).Transparent (κ c ≫ (φ (base c) ⊗ₘ φ (R.dual (base c))))) :
    StrandLetterPassages Wf ic X v τ κ where
  pass q c := basicWordPass (S.pass q) (word c) (φ c) (hφ c) (hφ' c)
  vac_natural q c := basicWordPass_objNatural (hφ c) (hφ' c) (S.vac_natural q)
  mul_natural q c := basicWordPass_objNatural_tensorLeft (hφ c) (hφ' c) (S.mul_natural q)
  unit_natural q c := basicWordPass_objNatural_ofUnit (hφ c) (hφ' c) (S.unit_natural q)
  twist_natural c := ObjNatural.congr rfl (basicWordPass_tensorLeft_map (hφ c) (hφ' c) (S.pass true) (S.pass false)).symm
    (basicWordPass_objNatural_tensorLeft (hφ c) (hφ' c) S.twist_natural)
  cup_transparent q c := basicWordPass_cable_transparent (hφ (base c)) (hφ' (base c)) (hφ (R.dual (base c)))
    (hφ' (R.dual (base c))) (S.pass q) (κ c) (hcup q c)

end StrandBasicPassages

end SymPlGH.Evaluation.Odd.Record.RecordDatum.OpeningWireFamily
