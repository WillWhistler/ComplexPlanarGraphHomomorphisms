module

public import SymPlGH.Evaluation.Odd.Fine.TwistPadding
public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation

/-!
# The padding of a probe letter on the words with more letters (Lemma 15.16)

Lemma 15.16 and its padding (the ordinary passage of the probe through the padded words; the words with the
letters of the actual orthogonal projections): a word in the letters of the
shores and its image among the words with more letters have the same coordinates up to the unitary `realIso`, and the
padded presentations of a probe letter in the two word categories are related by it.

* `BimCat.TwistIso.ofUnitary`, `BimCat.TwistIso.toHom`: unitary maps of bimodules as unitaries twisted by the
  identity of the reference, and back;
* `wordPadding_ordinaryPassage_iso`: **the ordinary passages of the padding of a probe letter on the larger words
  and on the words of the letters, at two words identified by a unitary map intertwining the two passages, reduce to
  each other along the identification of the padded words** (`padPresentL_natural`, `padPresentR_natural`,
  `reduce_of_twists`);
* `wordPadding_padMap_iso`: the padded maps of two maps intertwined by unitary identifications are intertwined by the
  identifications of the padded words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat.TwistIso

open CategoryTheory MonoidalCategory Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A unitary map of bimodules is a unitary twisted by the identity of the reference.** -/
def ofUnitary {X Y : BimCat F} (f : X ⟶ Y) (h₁ : f ≫ adj f = 𝟙 X) (h₂ : adj f ≫ f = 𝟙 Y) :
    TwistIso (StarAlgEquiv.refl ℂ K) X Y where
  U := mat f
  adj_mul := by
    have e := congrArg mat h₁
    rwa [mat_comp, mat_adj, mat_id] at e
  mul_adj := by
    have e := congrArg mat h₂
    rwa [mat_comp, mat_adj, mat_id] at e
  left_comm k := f.left_comm k
  right_comm k := f.right_comm (MulOpposite.op k)

/-- **A unitary twisted by the identity of the reference is a map of bimodules.** -/
def toHom {X Y : BimCat F} (u : TwistIso (StarAlgEquiv.refl ℂ K) X Y) : X ⟶ Y :=
  ofMat u.U (fun a => u.left_comm a) (fun b => u.right_comm (MulOpposite.unop b))

/-- The map of a twisted isomorphism along the identity automorphism is an isometry. -/
theorem toHom_iso {X Y : BimCat F} (u : TwistIso (StarAlgEquiv.refl ℂ K) X Y) :
    u.toHom ≫ adj u.toHom = 𝟙 X :=
  BimHom.ext u.adj_mul

/-- The map of a twisted isomorphism along the identity automorphism is a coisometry. -/
theorem toHom_coiso {X Y : BimCat F} (u : TwistIso (StarAlgEquiv.refl ℂ K) X Y) :
    adj u.toHom ≫ u.toHom = 𝟙 Y :=
  BimHom.ext u.mul_adj

end SymPlGH.Evaluation.Odd.Chains.BimCat.TwistIso

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

section Unitary

variable {R hV}

/-- Whiskering on the left keeps unitary maps of bimodules unitary. -/
theorem whiskerLeft_unitary (A : BimCat (cornerRefFrobenius hV)) {X X' : BimCat (cornerRefFrobenius hV)}
    {u : X ⟶ X'} (h₁ : u ≫ BimCat.adj u = 𝟙 X) (h₂ : BimCat.adj u ≫ u = 𝟙 X') :
    (A ◁ u) ≫ BimCat.adj (A ◁ u) = 𝟙 _ ∧ BimCat.adj (A ◁ u) ≫ (A ◁ u) = 𝟙 _ := by
  have e : BimCat.adj (A ◁ u) = A ◁ BimCat.adj u := by
    change BimCat.bimMonoidalDagger.adjoint _ = _
    rw [BimCat.bimMonoidalDagger.adjoint_whiskerLeft]
    rfl
  rw [e]
  exact ⟨by rw [← MonoidalCategory.whiskerLeft_comp, h₁, MonoidalCategory.whiskerLeft_id],
    by rw [← MonoidalCategory.whiskerLeft_comp, h₂, MonoidalCategory.whiskerLeft_id]⟩

/-- Whiskering on the right keeps unitary maps of bimodules unitary. -/
theorem whiskerRight_unitary (B : BimCat (cornerRefFrobenius hV)) {X X' : BimCat (cornerRefFrobenius hV)}
    {u : X ⟶ X'} (h₁ : u ≫ BimCat.adj u = 𝟙 X) (h₂ : BimCat.adj u ≫ u = 𝟙 X') :
    (u ▷ B) ≫ BimCat.adj (u ▷ B) = 𝟙 _ ∧ BimCat.adj (u ▷ B) ≫ (u ▷ B) = 𝟙 _ := by
  have e : BimCat.adj (u ▷ B) = BimCat.adj u ▷ B := by
    change BimCat.bimMonoidalDagger.adjoint _ = _
    rw [BimCat.bimMonoidalDagger.adjoint_whiskerRight]
    rfl
  rw [e]
  exact ⟨by rw [← comp_whiskerRight, h₁, MonoidalCategory.id_whiskerRight],
    by rw [← comp_whiskerRight, h₂, MonoidalCategory.id_whiskerRight]⟩

/-- **Whiskering keeps unitary maps of bimodules unitary.** -/
theorem whisker_unitary (A B : BimCat (cornerRefFrobenius hV)) {X X' : BimCat (cornerRefFrobenius hV)}
    {u : X ⟶ X'} (h₁ : u ≫ BimCat.adj u = 𝟙 X) (h₂ : BimCat.adj u ≫ u = 𝟙 X') :
    ((A ◁ u) ▷ B) ≫ BimCat.adj ((A ◁ u) ▷ B) = 𝟙 _ ∧ BimCat.adj ((A ◁ u) ▷ B) ≫ ((A ◁ u) ▷ B) = 𝟙 _ := by
  have e : BimCat.adj ((A ◁ u) ▷ B) = (A ◁ BimCat.adj u) ▷ B := by
    change BimCat.bimMonoidalDagger.adjoint _ = _
    rw [BimCat.bimMonoidalDagger.adjoint_whiskerRight, BimCat.bimMonoidalDagger.adjoint_whiskerLeft]
    rfl
  rw [e]
  constructor
  · rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, h₁, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_whiskerRight]
  · rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, h₂, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_whiskerRight]

/-- The matrix of a unitary map of bimodules is unitary. -/
theorem mat_unitary_of {X X' : BimCat (cornerRefFrobenius hV)} {f : X ⟶ X'}
    (h : f ≫ BimCat.adj f = 𝟙 _ ∧ BimCat.adj f ≫ f = 𝟙 _) :
    (BimCat.mat f)ᴴ * BimCat.mat f = 1 ∧ BimCat.mat f * (BimCat.mat f)ᴴ = 1 := by
  have m1 := congrArg BimCat.mat h.1
  have m2 := congrArg BimCat.mat h.2
  rw [BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_id] at m1 m2
  exact ⟨m1, m2⟩

end Unitary

section WordPaddingIso

open ReadWords

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  {L Ξ : Type} {read : L → BimCat (cornerRefFrobenius hV)} {B' : Ξ → BimCat (cornerRefFrobenius hV)} {m h x : L}
  (χ : D ⊗ read m ⟶ read m ⊗ read x) (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _)
  (χ' : read h ⊗ D ⟶ read x ⊗ read h) (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _)
  (iso : ι ≫ BimCat.adj ι = 𝟙 D) (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
  (pF : UnitCommutes z (FO R hV hp P pP)) (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
  (lc₁ : ∀ {A B : Words (Sum.elim read B')} {f g : A ⟶ B}, .letter (Sum.inl m) ◁ f = .letter (Sum.inl m) ◁ g → f = g)
  (rc₁ : ∀ {A B : Words (Sum.elim read B')} {f g : A ⟶ B}, f ▷ .letter (Sum.inl h) = g ▷ .letter (Sum.inl h) → f = g)
  (lc₂ : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
  (rc₂ : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g)

/-- The padding of the probe letter on the words with more letters. -/
abbrev wordPaddingInl :=
  wordPadding R hV hp P pP ι (read := Sum.elim read B') (m := Sum.inl m) (h := Sum.inl h) (x := Sum.inl x) χ hχ χ'
    hχ' iso range pF hM hH lc₁ rc₁

/-- The padding of the probe letter on the words of the letters. -/
abbrev wordPaddingBase :=
  wordPadding R hV hp P pP ι (read := read) (m := m) (h := h) (x := x) χ hχ χ' hχ' iso range pF hM hH lc₂ rc₂

/-- **The ordinary passages of the two paddings reduce to each other** (Lemma 15.16): at words
`A₁` of the larger letters and `A₂` of the letters identified by a unitary `u` intertwining the passages `r₁`, `r₂`
of the probe letter, the ordinary passage of `r₁` reduces to that of `r₂` along the identification `M u H` of the
padded words. -/
theorem wordPadding_ordinaryPassage_iso {A₁ : Words (Sum.elim read B')} {A₂ : Words read}
    (u : SymPlGH.Decision.Spaces.Words.real (Sum.elim read B') A₁ ⟶ SymPlGH.Decision.Spaces.Words.real read A₂)
    (hu₁ : u ≫ BimCat.adj u = 𝟙 _) (hu₂ : BimCat.adj u ≫ u = 𝟙 _)
    (r₁ : Passage (dagger (Sum.elim read B') BimCat.bimMonoidalDagger) (.letter (Sum.inl x)) A₁)
    (r₂ : Passage (dagger read BimCat.bimMonoidalDagger) (.letter x) A₂)
    (hr : (read x ◁ u) ≫ r₂.map.hom = r₁.map.hom ≫ (u ▷ read x)) :
    CarrierReduces
      ((wordPaddingInl R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc₁ rc₁).toPaddingData.ordinaryPassage r₁).map
      ((wordPaddingBase R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc₂ rc₂).toPaddingData.ordinaryPassage r₂).map
      (Coord.dagger.adjoint (Coord.ofMat
        (X := (wordPaddingInl R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc₁ rc₁).toPaddingData.padObj A₁)
        (Y := (wordPaddingBase R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc₂ rc₂).toPaddingData.padObj A₂)
        (BimCat.mat ((read m ◁ u) ▷ read h)))) := by
  have hL := padPresentL_natural R hV hp P pP ι χ u (read h)
  have hR := padPresentR_natural R hV hp P pP ι χ' (read m) u
  have hM'' : ((read m ◁ (read x ◁ u)) ▷ read h) ≫ ((read m ◁ r₂.map.hom) ▷ read h) =
      ((read m ◁ r₁.map.hom) ▷ read h) ≫ ((read m ◁ (u ▷ read x)) ▷ read h) :=
    (comp_whiskerRight _ _ _).symm.trans ((congrArg (fun f => f ▷ read h)
      ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans ((congrArg (fun f => read m ◁ f) hr).trans
        (MonoidalCategory.whiskerLeft_comp _ _ _)))).trans (comp_whiskerRight _ _ _))
  have hM' := congrArg BimCat.mat hM''
  have u0 := mat_unitary_of (whisker_unitary (read m) (read h) hu₁ hu₂)
  have uL := mat_unitary_of (whisker_unitary (read m) (read h) (whiskerLeft_unitary (read x) hu₁ hu₂).1
    (whiskerLeft_unitary (read x) hu₁ hu₂).2)
  have uR := mat_unitary_of (whisker_unitary (read m) (read h) (whiskerRight_unitary (read x) hu₁ hu₂).1
    (whiskerRight_unitary (read x) hu₁ hu₂).2)
  unfold CarrierReduces
  ext1
  exact reduce_of_twists _ _ _ _ _ _ (BimCat.mat ((read m ◁ u) ▷ read h))
    (BimCat.mat ((read m ◁ (read x ◁ u)) ▷ read h)) (BimCat.mat ((read m ◁ (u ▷ read x)) ▷ read h)) u0.1 uL.2
    uR.1 uR.2 hL hM' hR

/-- **The padded maps of two maps intertwined by unitary identifications are intertwined by the identifications of
the padded words.** -/
theorem wordPadding_padMap_iso {A₁ A₁' : Words (Sum.elim read B')} {A₂ A₂' : Words read}
    (u : SymPlGH.Decision.Spaces.Words.real (Sum.elim read B') A₁ ⟶ SymPlGH.Decision.Spaces.Words.real read A₂)
    (u' : SymPlGH.Decision.Spaces.Words.real (Sum.elim read B') A₁' ⟶ SymPlGH.Decision.Spaces.Words.real read A₂')
    (f₁ : A₁ ⟶ A₁') (f₂ : A₂ ⟶ A₂') (hf : u ≫ f₂.hom = f₁.hom ≫ u') :
    Coord.ofMat (X := (wordPaddingInl R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc₁ rc₁).toPaddingData.padObj A₁)
        (Y := (wordPaddingBase R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc₂ rc₂).toPaddingData.padObj A₂)
        (BimCat.mat ((read m ◁ u) ▷ read h)) ≫
      (wordPaddingBase R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc₂ rc₂).toPaddingData.padMap f₂ =
    (wordPaddingInl R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc₁ rc₁).toPaddingData.padMap f₁ ≫
      Coord.ofMat (X := (wordPaddingInl R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc₁ rc₁).toPaddingData.padObj A₁')
        (Y := (wordPaddingBase R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc₂ rc₂).toPaddingData.padObj A₂')
        (BimCat.mat ((read m ◁ u') ▷ read h)) := by
  ext1
  change BimCat.mat ((read m ◁ f₂.hom) ▷ read h) * BimCat.mat ((read m ◁ u) ▷ read h) =
    BimCat.mat ((read m ◁ u') ▷ read h) * BimCat.mat ((read m ◁ f₁.hom) ▷ read h)
  rw [← BimCat.mat_comp, ← BimCat.mat_comp, ← comp_whiskerRight, ← comp_whiskerRight,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hf]

end WordPaddingIso

end SymPlGH.Evaluation.Odd.Fine
