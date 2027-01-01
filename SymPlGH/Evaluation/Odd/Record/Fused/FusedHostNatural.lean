module

public import SymPlGH.Evaluation.Odd.Detectors.PaddedHost
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaRecord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of vacua through a product of letters and along a unitary (Lemma 15.16)

Lemma 15.17 (the bundles have actual half-passages through V and V^v, with the source
identification), Lemma 15.16 (the structural maps lift naturally for the passages through `W` and `Wᵛ`);
Section 15 (the coordinates of the fused letter of a shore and of the wire word `[V^∨, V]` are one type,
and its passage is that of the wire word letter by letter; the fused letters are identified with
`[V^∨, V]` by unitaries; the passage of the host through a letter is the tensor product of the two strand
passages).

In a monoidal dagger category, the laws of the passages of vacua through an object `K` (`VacPassLaws`) are: supported
on the vacuum projection and unitary on its range, natural for the product and the unit of each vacuum, passed by the
crossings of two vacua, and passing the block cuts. They are kept

* by the cable through a product `K₁ ⊗ K₂` of the passages through `K₁` and through `K₂` (`VacPassLaws.cable`), and
* by the transport `(1 ⊗ φ) P (φ^* ⊗ 1)` of a passage through `K` along a unitary `φ : K' → K`
  (`VacPassLaws.along`).

On the opened words of a record datum, the passage of a word `h` through a letter `c` read through a unitary bimodule
map `φ : [c] → [x, y]` is the cable of its passages through `x` and `y` transported along `φ`
(`RecordDatum.fusedPassO`), read as that transport (`RecordDatum.wordRd_fusedPassO`); for realized vacua the laws of
its reading at `c` follow from the laws at `x` and `y` (`RecordDatum.RecordVacua.vacPassLaws_fusedPassO`). This is the
passage of the host through a fused letter of Section 15: the cable of its passages through the two letters of
the wire word of the fused letter.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Detectors.LiftDagger
open SymPlGH.Evaluation.Odd.Detectors (passCableMap tensorLeftMap tensorLeftMap_passCableMap passCableMap_unitors)

/-! ### Cables and transports of passages in a monoidal dagger category -/

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A map of passing objects natural for two passages through `K₁` and through `K₂` is natural for their cables.** -/
theorem natural_passCableMap {A B K₁ K₂ : C} {P₁ : A ⊗ K₁ ⟶ K₁ ⊗ A} {P₂ : A ⊗ K₂ ⟶ K₂ ⊗ A}
    {Q₁ : B ⊗ K₁ ⟶ K₁ ⊗ B} {Q₂ : B ⊗ K₂ ⟶ K₂ ⊗ B} {g : A ⟶ B}
    (h₁ : (g ▷ K₁) ≫ Q₁ = P₁ ≫ (K₁ ◁ g)) (h₂ : (g ▷ K₂) ≫ Q₂ = P₂ ≫ (K₂ ◁ g)) :
    (g ▷ (K₁ ⊗ K₂)) ≫ passCableMap Q₁ Q₂ = passCableMap P₁ P₂ ≫ ((K₁ ⊗ K₂) ◁ g) := by
  simp only [passCableMap, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h₂,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]

variable (d : MonoidalDagger C)

/-- **A passage carried along a map of the passed objects**: `(1 ⊗ φ) P (φ^* ⊗ 1)`, the passage through `K'` of a
passage through `K` read along `φ : K' → K`. -/
def passAlong {A K K' : C} (P : A ⊗ K ⟶ K ⊗ A) (φ : K' ⟶ K) : A ⊗ K' ⟶ K' ⊗ A :=
  (A ◁ φ) ≫ P ≫ (d.adjoint φ ▷ A)

/-- **A map of passing objects natural for two passages is natural for their transports.** -/
theorem natural_passAlong {A B K K' : C} {P : A ⊗ K ⟶ K ⊗ A} {Q : B ⊗ K ⟶ K ⊗ B} {g : A ⟶ B}
    (h : (g ▷ K) ≫ Q = P ≫ (K ◁ g)) (φ : K' ⟶ K) :
    (g ▷ K') ≫ passAlong d Q φ = passAlong d P φ ≫ (K' ◁ g) := by
  simp only [passAlong, Category.assoc]
  rw [← whisker_exchange_assoc, reassoc_of% h, whisker_exchange]

/-- **The transport of the passage of a product is the passage of the product of the transports**, along a
coisometry. -/
theorem passAlong_tensorLeftMap {A B K K' : C} (P : A ⊗ K ⟶ K ⊗ A) (Q : B ⊗ K ⟶ K ⊗ B) (φ : K' ⟶ K)
    (hφ' : d.adjoint φ ≫ φ = 𝟙 K) :
    passAlong d (tensorLeftMap P Q) φ = tensorLeftMap (passAlong d P φ) (passAlong d Q φ) := by
  simp only [passAlong, tensorLeftMap]
  calc _ = 𝟙 _ ⊗≫ A ◁ B ◁ φ ⊗≫ A ◁ Q ⊗≫ P ▷ B ⊗≫ (d.adjoint φ ▷ A) ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ B ◁ φ ⊗≫ A ◁ Q ⊗≫ (A ◁ (d.adjoint φ ≫ φ)) ▷ B ⊗≫ P ▷ B ⊗≫ (d.adjoint φ ▷ A) ▷ B ⊗≫
        𝟙 _ := by rw [hφ', MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]; monoidal
    _ = _ := by monoidal

/-- **The transport of the passage of the unit object is its passage**, along an isometry. -/
theorem passAlong_unitors {K K' : C} (φ : K' ⟶ K) (hφ : φ ≫ d.adjoint φ = 𝟙 K') :
    passAlong d ((λ_ K).hom ≫ (ρ_ K).inv) φ = (λ_ K').hom ≫ (ρ_ K').inv := by
  simp only [passAlong]
  calc _ = (λ_ K').hom ≫ (φ ≫ d.adjoint φ) ≫ (ρ_ K').inv := by monoidal
    _ = _ := by rw [hφ, Category.id_comp]

variable {V : Type} (H : V → C) (E : ∀ v, H v ⟶ H v) (M : ∀ v, H v ⊗ H v ⟶ H v) (U : ∀ v, 𝟙_ C ⟶ H v)
  (X : ∀ v w, H v ⊗ H w ⟶ H w ⊗ H v) {ι : V → Type} (Q : ∀ v, ι v → (H v ⟶ H v))

/-- **The laws of the passages of vacua through an object** (Lemma 15.16): the passage of each vacuum
through `K` is supported on its projection and unitary on its range, natural for its product and its unit, passed by
the crossings of two vacua, and passes the block cuts. -/
structure VacPassLaws (K : C) (P : ∀ v, H v ⊗ K ⟶ K ⊗ H v) : Prop where
  supp : ∀ v, (E v ▷ K) ≫ P v ≫ (K ◁ E v) = P v
  unitary : ∀ v, P v ≫ d.adjoint (P v) = E v ▷ K
  unitary' : ∀ v, d.adjoint (P v) ≫ P v = K ◁ E v
  mul : ∀ v, (M v ▷ K) ≫ P v = (α_ (H v) (H v) K).hom ≫ (H v ◁ P v) ≫ (α_ (H v) K (H v)).inv ≫ (P v ▷ H v) ≫
    (α_ K (H v) (H v)).hom ≫ (K ◁ M v)
  unit : ∀ v, (U v ▷ K) ≫ P v = (λ_ K).hom ≫ (ρ_ K).inv ≫ (K ◁ U v)
  braid : ∀ v w, (X v w ▷ K) ≫ ((α_ (H w) (H v) K).hom ≫ (H w ◁ P v) ≫ (α_ (H w) K (H v)).inv ≫ (P w ▷ H v) ≫
      (α_ K (H w) (H v)).hom) =
    ((α_ (H v) (H w) K).hom ≫ (H v ◁ P w) ≫ (α_ (H v) K (H w)).inv ≫ (P v ▷ H w) ≫ (α_ K (H v) (H w)).hom) ≫
      (K ◁ X v w)
  cut : ∀ v i, (Q v i ▷ K) ≫ P v = P v ≫ (K ◁ Q v i)

variable {d H E M U X Q}

namespace VacPassLaws

variable {K : C} {P : ∀ v, H v ⊗ K ⟶ K ⊗ H v} (h : VacPassLaws d H E M U X Q K P)
include h

/-- The passage of a vacuum through its product, with the passage of the product written as the tensor of two
passages. -/
theorem mul' (v : V) : (M v ▷ K) ≫ P v = tensorLeftMap (P v) (P v) ≫ (K ◁ M v) := by
  rw [h.mul v]
  simp only [tensorLeftMap, Category.assoc]

/-- The passage of a vacuum through its unit, with the unitors grouped. -/
theorem unit' (v : V) : (U v ▷ K) ≫ P v = ((λ_ K).hom ≫ (ρ_ K).inv) ≫ (K ◁ U v) := by
  rw [h.unit v, Category.assoc]

/-- The passage of two vacua through their braiding, with the passages of the products written as tensors of passages.
-/
theorem braid' (v w : V) : (X v w ▷ K) ≫ tensorLeftMap (P w) (P v) = tensorLeftMap (P v) (P w) ≫ (K ◁ X v w) :=
  h.braid v w

variable (he : ∀ v, E v ≫ E v = E v)
include he

/-- The passage is fixed by the projection of the vacuum on its input. -/
theorem supp_left (v : V) : (E v ▷ K) ≫ P v = P v := by
  conv_lhs => rw [← h.supp v]
  rw [← comp_whiskerRight_assoc, he v]
  exact h.supp v

/-- The passage is fixed by the projection of the vacuum on its output. -/
theorem supp_right (v : V) : P v ≫ (K ◁ E v) = P v := by
  conv_lhs => rw [← h.supp v]
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, he v]
  exact h.supp v

/-- The projection of the vacuum is natural for the passage. -/
theorem e_natural (v : V) : (E v ▷ K) ≫ P v = P v ≫ (K ◁ E v) := by
  rw [h.supp_left he v, h.supp_right he v]

end VacPassLaws

/-- **The laws of the passages of vacua are kept by the cable through a product of two objects** (Lemma 15.17: the
passage of a word is the cable of the passages through its letters). -/
theorem VacPassLaws.cable (he : ∀ v, E v ≫ E v = E v) {K₁ K₂ : C} {P₁ : ∀ v, H v ⊗ K₁ ⟶ K₁ ⊗ H v}
    {P₂ : ∀ v, H v ⊗ K₂ ⟶ K₂ ⊗ H v} (h₁ : VacPassLaws d H E M U X Q K₁ P₁)
    (h₂ : VacPassLaws d H E M U X Q K₂ P₂) :
    VacPassLaws d H E M U X Q (K₁ ⊗ K₂) (fun v => passCableMap (P₁ v) (P₂ v)) where
  supp v := by
    have hn := natural_passCableMap (h₁.e_natural he v) (h₂.e_natural he v)
    have e : passCableMap (P₁ v) (P₂ v) ≫ ((K₁ ⊗ K₂) ◁ E v) = passCableMap (P₁ v) (P₂ v) := by
      simp only [passCableMap, Category.assoc]
      rw [← associator_inv_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc, h₂.supp_right he v]
    rw [reassoc_of% hn, ← MonoidalCategory.whiskerLeft_comp, he v, e]
  unitary v := by
    simp only [passCableMap, adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_hom,
      adjoint_associator_inv, Category.assoc]
    calc _ = 𝟙 _ ⊗≫ P₁ v ▷ K₂ ⊗≫ K₁ ◁ (P₂ v ≫ d.adjoint (P₂ v)) ⊗≫ d.adjoint (P₁ v) ▷ K₂ ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (P₁ v ≫ K₁ ◁ E v ≫ d.adjoint (P₁ v)) ▷ K₂ ⊗≫ 𝟙 _ := by rw [h₂.unitary v]; monoidal
      _ = 𝟙 _ ⊗≫ (E v ▷ K₁) ▷ K₂ ⊗≫ 𝟙 _ := by rw [reassoc_of% (h₁.supp_right he v), h₁.unitary v]
      _ = _ := by monoidal
  unitary' v := by
    simp only [passCableMap, adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_hom,
      adjoint_associator_inv, Category.assoc]
    calc _ = 𝟙 _ ⊗≫ K₁ ◁ d.adjoint (P₂ v) ⊗≫ (d.adjoint (P₁ v) ≫ P₁ v) ▷ K₂ ⊗≫ K₁ ◁ P₂ v ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ K₁ ◁ (d.adjoint (P₂ v) ≫ E v ▷ K₂ ≫ P₂ v) ⊗≫ 𝟙 _ := by rw [h₁.unitary' v]; monoidal
      _ = 𝟙 _ ⊗≫ K₁ ◁ K₂ ◁ E v ⊗≫ 𝟙 _ := by rw [h₂.supp_left he v, h₂.unitary' v]
      _ = _ := by monoidal
  mul v := by
    have e := natural_passCableMap (h₁.mul' v) (h₂.mul' v)
    rw [← tensorLeftMap_passCableMap] at e
    rw [e]
    simp only [tensorLeftMap, Category.assoc]
  unit v := by
    have e := natural_passCableMap (h₁.unit' v) (h₂.unit' v)
    rw [passCableMap_unitors] at e
    rw [e, Category.assoc]
  braid v w := by
    have e := natural_passCableMap (h₁.braid' v w) (h₂.braid' v w)
    rw [← tensorLeftMap_passCableMap, ← tensorLeftMap_passCableMap] at e
    exact e
  cut v i := natural_passCableMap (h₁.cut v i) (h₂.cut v i)

/-- **The laws of the passages of vacua are kept by the transport along a unitary** (Section 15: the fused letters are
identified with the wire words by unitaries). -/
theorem VacPassLaws.along (he : ∀ v, E v ≫ E v = E v) {K K' : C} {P : ∀ v, H v ⊗ K ⟶ K ⊗ H v}
    (h : VacPassLaws d H E M U X Q K P) (φ : K' ⟶ K) (hφ : φ ≫ d.adjoint φ = 𝟙 K')
    (hφ' : d.adjoint φ ≫ φ = 𝟙 K) :
    VacPassLaws d H E M U X Q K' (fun v => passAlong d (P v) φ) where
  supp v := by
    have hn := natural_passAlong d (h.e_natural he v) φ
    have hr : passAlong d (P v) φ ≫ (K' ◁ E v) = passAlong d (P v) φ := by
      simp only [passAlong, Category.assoc]
      rw [← whisker_exchange, reassoc_of% (h.supp_right he v)]
    rw [reassoc_of% hn, ← MonoidalCategory.whiskerLeft_comp, he v, hr]
  unitary v := by
    simp only [passAlong, adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint',
      Category.assoc]
    rw [← comp_whiskerRight_assoc, hφ', MonoidalCategory.id_whiskerRight, Category.id_comp,
      reassoc_of% (h.unitary v), whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, hφ,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  unitary' v := by
    simp only [passAlong, adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint',
      Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hφ', MonoidalCategory.whiskerLeft_id, Category.id_comp,
      reassoc_of% (h.unitary' v), ← whisker_exchange_assoc, ← comp_whiskerRight, hφ,
      MonoidalCategory.id_whiskerRight, Category.comp_id]
  mul v := by
    have e := natural_passAlong d (h.mul' v) φ
    rw [passAlong_tensorLeftMap d _ _ φ hφ'] at e
    rw [e]
    simp only [tensorLeftMap, Category.assoc]
  unit v := by
    have e := natural_passAlong d (h.unit' v) φ
    rw [passAlong_unitors d φ hφ] at e
    rw [e, Category.assoc]
  braid v w := by
    have e := natural_passAlong d (h.braid' v w) φ
    rw [passAlong_tensorLeftMap d _ _ φ hφ', passAlong_tensorLeftMap d _ _ φ hφ'] at e
    exact e
  cut v i := natural_passAlong d (h.cut v i) φ

end Generic

/-! ### The passage through a letter read on a word of two letters, on the opened words of a record -/

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The cable of the passages of a word through two letters**, on the opened words: through `x`, then through `y`
(Lemma 15.17). -/
def passCableO {h : List (Fin R.letters)} {x y : Fin R.letters} (px : R.OMap (h ++ [x]) ([x] ++ h))
    (py : R.OMap (h ++ [y]) ([y] ++ h)) : R.OMap (h ++ [x, y]) ([x, y] ++ h) :=
  ocast R (u := (h ++ [x]) ++ [y]) (v := [x] ++ ([y] ++ h)) (List.append_assoc h [x] [y]) rfl
    (ocomp laws (otensor laws (u := [x]) (v := [x]) (u' := h ++ [y]) (v' := [y] ++ h) (oid laws [x]) py)
      (ocast R (u' := (h ++ [x]) ++ [y]) (v' := [x] ++ (h ++ [y])) rfl (List.append_assoc [x] h [y])
        (otensor laws px (oid laws [y]))))

/-- The cable of two bimodule passages is a bimodule map. -/
theorem obimod_passCableO {h : List (Fin R.letters)} {x y : Fin R.letters} {px : R.OMap (h ++ [x]) ([x] ++ h)}
    {py : R.OMap (h ++ [y]) ([y] ++ h)} (hpx : R.OBimod laws px) (hpy : R.OBimod laws py) :
    R.OBimod laws (passCableO laws px py) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws [x]) hpy)
    (obimod_ocast _ _ (obimod_otensor hpx (obimod_oid laws [y]))))

/-- **The cable on the opened words reads as the cable of the readings.** -/
theorem wordRd_passCableO {h : List (Fin R.letters)} {x y : Fin R.letters} {px : R.OMap (h ++ [x]) ([x] ++ h)}
    {py : R.OMap (h ++ [y]) ([y] ++ h)} (hpx : R.OBimod laws px) (hpy : R.OBimod laws py) :
    wordRd laws (passCableO laws px py) =
      passCableMap (B := (⟨h⟩ : WordCat laws)) (Z₁ := ⟨[x]⟩) (Z₂ := ⟨[y]⟩) (wordRd laws px) (wordRd laws py) := by
  have e1 : (α_ (⟨[x]⟩ : WordCat laws) ⟨h⟩ ⟨[y]⟩).hom = eqToHom (congrArg (WordCat.mk (laws := laws))
      (List.append_assoc [x] h [y] : ([x] ++ h) ++ [y] = [x] ++ (h ++ [y]))) := rfl
  have e2 : (α_ (⟨[x]⟩ : WordCat laws) ⟨[y]⟩ ⟨h⟩).inv = 𝟙 _ := rfl
  have e3 : (α_ (⟨h⟩ : WordCat laws) ⟨[x]⟩ ⟨[y]⟩).inv = eqToHom (congrArg (WordCat.mk (laws := laws))
      ((List.append_assoc h [x] [y]).symm : h ++ [x, y] = (h ++ [x]) ++ [y])) := rfl
  have e4 : eqToHom (congrArg (WordCat.mk (laws := laws)) (rfl : [x] ++ ([y] ++ h) = [x, y] ++ h)) = 𝟙 _ := rfl
  have e5 : eqToHom (congrArg (WordCat.mk (laws := laws))
      (rfl : (h ++ [x]) ++ [y] = (h ++ [x]) ++ [y]).symm) = 𝟙 _ := rfl
  unfold passCableO
  rw [wordRd_ocast, wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor hpx (obimod_oid laws [y])))
    (obimod_otensor (obimod_oid laws [x]) hpy), wordRd_ocast, wordRd_otensor laws hpx (obimod_oid laws [y]),
    wordRd_otensor laws (obimod_oid laws [x]) hpy, wordRd_oid, wordRd_oid, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom, e4, e5]
  simp only [passCableMap, e1, e2, e3, Category.id_comp, Category.comp_id, Category.assoc]

/-- **The passage of a word through a letter read through a unitary onto a word of two letters** (Section 15): the
cable of its passages through the two letters, transported along `φ: [c] → [x, y]`. -/
def fusedPassO {h : List (Fin R.letters)} {x y c : Fin R.letters} (px : R.OMap (h ++ [x]) ([x] ++ h))
    (py : R.OMap (h ++ [y]) ([y] ++ h)) (φ : R.OMap [c] [x, y]) : R.OMap (h ++ [c]) ([c] ++ h) :=
  ocomp laws (otensor laws (oadj laws φ) (oid laws h))
    (ocomp laws (passCableO laws px py) (otensor laws (oid laws h) φ))

/-- The passage of a fused letter built from bimodule passages and a bimodule map `φ` is a bimodule map. -/
theorem obimod_fusedPassO {h : List (Fin R.letters)} {x y c : Fin R.letters} {px : R.OMap (h ++ [x]) ([x] ++ h)}
    {py : R.OMap (h ++ [y]) ([y] ++ h)} {φ : R.OMap [c] [x, y]} (hpx : R.OBimod laws px) (hpy : R.OBimod laws py)
    (hφ : R.OBimod laws φ) : R.OBimod laws (fusedPassO laws px py φ) :=
  obimod_ocomp (obimod_otensor (obimod_oadj laws hφ) (obimod_oid laws _))
    (obimod_ocomp (obimod_passCableO laws hpx hpy) (obimod_otensor (obimod_oid laws _) hφ))

/-- **The passage through a letter read on a word of two letters reads as the transport of the cable.** -/
theorem wordRd_fusedPassO {h : List (Fin R.letters)} {x y c : Fin R.letters} {px : R.OMap (h ++ [x]) ([x] ++ h)}
    {py : R.OMap (h ++ [y]) ([y] ++ h)} {φ : R.OMap [c] [x, y]} (hpx : R.OBimod laws px) (hpy : R.OBimod laws py)
    (hφ : R.OBimod laws φ) :
    wordRd laws (fusedPassO laws px py φ) =
      passAlong (wordDagger laws) (A := (⟨h⟩ : WordCat laws)) (K := (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩)
        (K' := ⟨[c]⟩)
        (passCableMap (B := (⟨h⟩ : WordCat laws)) (Z₁ := ⟨[x]⟩) (Z₂ := ⟨[y]⟩) (wordRd laws px) (wordRd laws py))
        (wordRd laws φ) := by
  unfold fusedPassO passAlong
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_passCableO laws hpx hpy) (obimod_otensor (obimod_oid laws _) hφ))
      (obimod_otensor (obimod_oadj laws hφ) (obimod_oid laws _)),
    wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hφ) (obimod_passCableO laws hpx hpy),
    wordRd_otensor laws (obimod_oid laws _) hφ, wordRd_otensor laws (obimod_oadj laws hφ) (obimod_oid laws _),
    wordRd_oid, wordRd_oadj laws hφ, wordRd_passCableO laws hpx hpy, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom, Category.assoc]

namespace RecordVacua

variable {laws} (X : RecordVacua laws)

/-- **The laws of the passage of realized vacua through a letter read through a unitary onto two letters follow from
the laws at the two letters** (Lemma 15.16): the cable of the passages through `x` and `y`, transported along a unitary
bimodule map `φ: [c] → [x, y]`, is supported and unitary on the range of each vacuum,
natural for its product and its unit, passed by the crossings, and passes the block cuts. -/
theorem vacPassLaws_fusedPassO (he : ∀ v, X.rE v ≫ X.rE v = X.rE v) {x y c : Fin R.letters}
    (px : ∀ v, R.OMap (X.host v ++ [x]) ([x] ++ X.host v)) (py : ∀ v, R.OMap (X.host v ++ [y]) ([y] ++ X.host v))
    (hpx : ∀ v, R.OBimod laws (px v)) (hpy : ∀ v, R.OBimod laws (py v))
    (hx : VacPassLaws (wordDagger laws) X.rH X.rE X.rM X.rU X.rX X.rQ ⟨[x]⟩ fun v => wordRd laws (px v))
    (hy : VacPassLaws (wordDagger laws) X.rH X.rE X.rM X.rU X.rX X.rQ ⟨[y]⟩ fun v => wordRd laws (py v))
    (φ : R.OMap [c] [x, y]) (hφ : R.OBimod laws φ) (hφu : ocomp laws (oadj laws φ) φ = oid laws [c])
    (hφu' : ocomp laws φ (oadj laws φ) = oid laws [x, y]) :
    VacPassLaws (wordDagger laws) X.rH X.rE X.rM X.rU X.rX X.rQ ⟨[c]⟩
      fun v => wordRd laws (fusedPassO laws (px v) (py v) φ) := by
  have hφ1 : wordRd laws φ ≫ (wordDagger laws).adjoint (wordRd laws φ) = 𝟙 _ := by
    rw [← wordRd_oadj laws hφ, ← wordRd_ocomp laws hφ (obimod_oadj laws hφ), hφu, wordRd_oid]
  have hφ2 : (wordDagger laws).adjoint (wordRd laws φ) ≫ wordRd laws φ = 𝟙 _ := by
    rw [← wordRd_oadj laws hφ, ← wordRd_ocomp laws (obimod_oadj laws hφ) hφ, hφu', wordRd_oid]
  have hfun : (fun v => wordRd laws (fusedPassO laws (px v) (py v) φ)) = fun v =>
      passAlong (wordDagger laws) (A := X.rH v) (K := (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩) (K' := ⟨[c]⟩)
        (passCableMap (B := X.rH v) (Z₁ := ⟨[x]⟩) (Z₂ := ⟨[y]⟩) (wordRd laws (px v)) (wordRd laws (py v)))
        (wordRd laws φ) :=
    funext fun v => wordRd_fusedPassO laws (hpx v) (hpy v) hφ
  rw [hfun]
  exact (hx.cable he hy).along he (wordRd laws φ) hφ1 hφ2

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
