module

public import SymPlGH.Tensor.Symmetry.ClosedValues
public import SymPlGH.Decision.Spaces.Diagram
public import SymPlGH.Tensor.Symmetry.Changed

/-!
# Closed matching diagrams take the same value in two categories

Theorem 13.32: in a diagram made of the cups, adjoint caps and
swaps, each closed oriented component contributes `n` for its label.

A matching diagram is a typed diagram (`Decision.Spaces.Diagram`) over the cups, caps and swaps
of the letters `I × Bool` (`MatchGen`). It is evaluated in a symmetric category with exchanged
duals and an adjoint (`evalD`). Bracketed words are flattened (`wflat`, `wIso`), and a map is
read on flat words (`flatMor`) and placed on top of any word below it (`bctx`).

The maps that keep matched pairs of states (`Elem2`: permutations, cups and caps on top,
transports, composites and multiples) are closed under right whiskering (`Elem2.whisker`), so
under contexts on both sides. Every diagram and its adjoint, read in a context, is such a map
(`good_evalD`); the tensor product splits into two shifted contexts by the coherence of the
concatenation. Therefore a closed diagram takes one scalar in both categories
(`evalD_closed`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Equiv
open SymPlGH.Decision.Spaces (Word Diagram)

universe u₁ v₁ u₂ v₂ u v

variable {I : Type}

/-- The generators of matching diagrams: the cup of a letter with its conjugate, the cap of the
conjugate with the letter, and the swap of two letters. -/
inductive MatchGen (I : Type) : Word (I × Bool) → Word (I × Bool) → Type
  | cup (a : I × Bool) : MatchGen I .empty (.tensor (.letter a) (.letter (bar a)))
  | cap (a : I × Bool) : MatchGen I (.tensor (.letter (bar a)) (.letter a)) .empty
  | flip (a b : I × Bool) :
      MatchGen I (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a))

/-! ## Bracketed words in one category -/

section One

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : I × Bool → C)

/-- The object of a bracketed word. -/
@[reducible] def wordObj : Word (I × Bool) → C
  | .empty => 𝟙_ C
  | .letter a => V a
  | .tensor X Y => wordObj X ⊗ wordObj Y

/-- The number of letters of a bracketed word. -/
@[reducible] def wlen : Word (I × Bool) → ℕ
  | .empty => 0
  | .letter _ => 1
  | .tensor X Y => wlen X + wlen Y

/-- The flat word of a bracketed word. -/
@[reducible] def wflat : (X : Word (I × Bool)) → Wd (I × Bool) (wlen X)
  | .empty => PUnit.unit
  | .letter a => (PUnit.unit, a)
  | .tensor X Y => Wd.app (wlen Y) (wflat X) (wflat Y)

/-- The comparison of a bracketed word with its flat word. -/
def wIso : (X : Word (I × Bool)) → (wordObj V X ≅ word V (wlen X) (wflat X))
  | .empty => Iso.refl _
  | .letter a => (λ_ (V a)).symm
  | .tensor X Y => tensorIso (wIso X) (wIso Y) ≪≫ catIso V (wflat X) (wlen Y) (wflat Y)

/-- A map between bracketed words, read on the flat words. -/
def flatMor {X Y : Word (I × Bool)} (f : wordObj V X ⟶ wordObj V Y) :
    word V (wlen X) (wflat X) ⟶ word V (wlen Y) (wflat Y) :=
  (wIso V X).inv ≫ f ≫ (wIso V Y).hom

/-- Flattening respects composition. -/
theorem flatMor_comp {X Y Z : Word (I × Bool)} (f : wordObj V X ⟶ wordObj V Y)
    (g : wordObj V Y ⟶ wordObj V Z) : flatMor V (f ≫ g) = flatMor V f ≫ flatMor V g := by
  simp [flatMor]

/-- Flattening respects identities. -/
theorem flatMor_id (X : Word (I × Bool)) : flatMor V (𝟙 (wordObj V X)) = 𝟙 _ := by
  simp [flatMor]

/-- Flattening a tensor product conjugates by concatenation isomorphisms. -/
theorem flatMor_tensor {X₁ Y₁ X₂ Y₂ : Word (I × Bool)} (f : wordObj V X₁ ⟶ wordObj V Y₁)
    (g : wordObj V X₂ ⟶ wordObj V Y₂) :
    flatMor V (X := .tensor X₁ X₂) (Y := .tensor Y₁ Y₂) (f ⊗ₘ g) =
      ((catIso V (wflat X₁) (wlen X₂) (wflat X₂)).inv ≫ (flatMor V f ▷ _) ≫
        (catIso V (wflat Y₁) (wlen X₂) (wflat X₂)).hom) ≫
      ((catIso V (wflat Y₁) (wlen X₂) (wflat X₂)).inv ≫ (_ ◁ flatMor V g) ≫
        (catIso V (wflat Y₁) (wlen Y₂) (wflat Y₂)).hom) := by
  simp only [flatMor, wIso, Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc]
  rw [tensorHom_def_assoc]

/-- Bottom contexts commute with casts. -/
theorem bctx_sigCast {p : ℕ} (u : Wd (I × Bool) p) {n n' : ℕ} {x : Wd (I × Bool) n}
    {y : Wd (I × Bool) n'} (h : (⟨n, x⟩ : Σ n, Wd (I × Bool) n) = ⟨n', y⟩) :
    bctx V u (sigCast V h) = sigCast V (by cases h; rfl :
      (⟨p + n, Wd.app n u x⟩ : Σ n, Wd (I × Bool) n) = ⟨p + n', Wd.app n' u y⟩) := by
  cases h
  simp [bctx_id]

/-- The bottom context of the empty word is trivial. -/
theorem bctx_nil_zero (g : 𝟙_ C ⟶ 𝟙_ C) :
    bctx V (p := 0) (n := 0) (n' := 0) PUnit.unit (x := PUnit.unit) (y := PUnit.unit) g = g := by
  simp only [bctx, catIso_zero_hom]
  change (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom = g
  rw [← unitors_equal, ← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id,
    Category.comp_id]

private theorem assoc_core {A A' B B' E E' K M : C} (e : A ≅ A') (f : B ≅ B') (g : E ≅ E')
    (k : A' ⊗ B' ≅ K) (l : B' ⊗ E' ≅ M) :
    ((k.inv ≫ (e.inv ⊗ₘ f.inv)) ⊗ₘ g.inv) ≫ (α_ A B E).hom ≫
      (e.hom ⊗ₘ ((f.hom ⊗ₘ g.hom) ≫ l.hom)) ≫ (A' ◁ l.inv) ≫ (α_ A' B' E').inv ≫
      (k.hom ▷ E') = 𝟙 _ := by
  have h1 : e.hom ⊗ₘ ((f.hom ⊗ₘ g.hom) ≫ l.hom) = (e.hom ⊗ₘ (f.hom ⊗ₘ g.hom)) ≫ (A' ◁ l.hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h1]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp]
  rw [← associator_naturality_assoc, Iso.hom_inv_id_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
  simp

/-- Flattening the associator is a cast. -/
theorem flatMor_assoc (X Y Z : Word (I × Bool)) :
    flatMor V (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z)) (α_ _ _ _).hom =
      sigCast V (Wd.app_assoc (wflat X) (wflat Y) (wlen Z) (wflat Z)).symm := by
  have key := assoc_core (wIso V X) (wIso V Y) (wIso V Z) (catIso V (wflat X) _ (wflat Y))
    (catIso V (wflat Y) _ (wflat Z))
  simp only [flatMor, wIso, Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom,
    Category.assoc]
  rw [catIso_hom_eq V (wflat X) (wflat Y) (wlen Z) (wflat Z)]
  simp only [Category.assoc] at key ⊢
  rw [reassoc_of% key, Iso.inv_hom_id_assoc]

/-- Flattening the left unitor is a cast. -/
theorem flatMor_unitL (X : Word (I × Bool)) :
    flatMor V (X := .tensor .empty X) (Y := X) (λ_ _).hom =
      sigCast V (Wd.app_nil (wlen X) (wflat X)) := by
  simp only [flatMor, wIso, Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom,
    Category.assoc, Iso.refl_inv]
  rw [catIso_nil_inv]
  simp [id_tensorHom]

/-- Flattening the right unitor is the identity. -/
theorem flatMor_unitR (X : Word (I × Bool)) :
    flatMor V (X := .tensor X .empty) (Y := X) (ρ_ _).hom = 𝟙 _ := by
  simp only [flatMor, wIso, Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom,
    Category.assoc, Iso.refl_inv, catIso_zero_inv]
  simp [tensorHom_id]

end One

/-! ## The generators read on flat words -/

section Gen

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {V : I × Bool → C} (D : ExchangedDuals V)

/-- The bottom context of a cup is a top cup. -/
theorem bctx_cup {p : ℕ} (u : Wd (I × Bool) p) (a : I × Bool) :
    bctx V u (flatMor V (X := .empty) (Y := .tensor (.letter a) (.letter (bar a))) (D.cup a)) =
      D.cupTop u a := by
  simp only [bctx, flatMor, wIso, Iso.trans_inv, Iso.trans_hom, tensorIso_hom, Iso.refl_inv,
    Iso.symm_hom, catIso_zero_inv, catIso_succ_hom, catIso_zero_hom, ExchangedDuals.cupTop,
    Category.id_comp]
  monoidal

/-- The bottom context of a cap is a top cap. -/
theorem bctx_cap {p : ℕ} (u : Wd (I × Bool) p) (a : I × Bool) :
    bctx V u (flatMor V (X := .tensor (.letter (bar a)) (.letter a)) (Y := .empty) (D.cap a)) =
      D.capTop u a := by
  simp only [bctx, flatMor, wIso, Iso.trans_inv, Iso.trans_hom, tensorIso_inv, Iso.refl_hom,
    Iso.symm_inv, catIso_zero_hom, catIso_succ_inv, catIso_zero_inv, ExchangedDuals.capTop,
    Category.comp_id]
  monoidal

/-- The bottom context of a braiding is a swap. -/
theorem bctx_flip {p : ℕ} (u : Wd (I × Bool) p) (a b : I × Bool) :
    bctx V u (flatMor V (X := .tensor (.letter a) (.letter b)) (Y := .tensor (.letter b) (.letter a))
      (β_ (V a) (V b)).hom) = swap D.S (word V p u) a b := by
  simp only [bctx, flatMor, wIso, Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom,
    Iso.symm_inv, Iso.symm_hom, catIso_zero_hom, catIso_succ_inv, catIso_succ_hom,
    catIso_zero_inv, swap, ExchangedDuals.S, LetterSymmetry.ofSymmetric]
  monoidal

/-- A swap is the permutation morphism of the top swap. -/
theorem swap_eq_permMor {p : ℕ} (u : Wd (I × Bool) p) (a b : I × Bool) :
    swap D.S (word V p u) a b = permMor D.S (p + 2) (((u, a), b) : Wd (I × Bool) (p + 2)) topSwap ≫
      castW V (n := p + 2) (tgt_topSwap p (((u, a), b) : Wd (I × Bool) (p + 2))).symm := by
  rw [permMor_topSwap]; simp

/-- The value of a generator. -/
def MatchGen.eval : {X Y : Word (I × Bool)} → MatchGen I X Y → (wordObj V X ⟶ wordObj V Y)
  | _, _, .cup a => D.cup a
  | _, _, .cap a => D.cap a
  | _, _, .flip a b => (β_ (V a) (V b)).hom

/-- **The value of a matching diagram**, the adjoint read by `d`. -/
def evalD (d : MonoidalDagger C) :
    {X Y : Word (I × Bool)} → Diagram (MatchGen I) X Y → (wordObj V X ⟶ wordObj V Y)
  | _, _, .gen g => MatchGen.eval D g
  | _, _, .id _ => 𝟙 _
  | _, _, .assoc _ _ _ => (α_ _ _ _).hom
  | _, _, .unitL _ => (λ_ _).hom
  | _, _, .unitR _ => (ρ_ _).hom
  | _, _, .comp g h => evalD d g ≫ evalD d h
  | _, _, .tensor g h => evalD d g ⊗ₘ evalD d h
  | _, _, .adjoint g => d.adjoint (evalD d g)

/-- The adjoint of a cap is a cup followed by the braiding. -/
theorem adjoint_cap (d : MonoidalDagger C)
    (hβ : ∀ a b : I × Bool, d.adjoint (β_ (V a) (V b)).hom = (β_ (V b) (V a)).hom)
    (hc : ∀ a : I × Bool, d.adjoint (D.cup a) = (β_ (V a) (V (bar a))).hom ≫ D.cap a)
    (a : I × Bool) : d.adjoint (D.cap a) = D.cup a ≫ (β_ (V a) (V (bar a))).hom := by
  have h := congrArg d.adjoint (hc a)
  rw [d.adjoint_adjoint, d.adjoint_comp, hβ] at h
  rw [h, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]

end Gen

/-! ## Maps that keep matched pairs -/

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁] [SymmetricCategory C₁]
  [Preadditive C₁] [Linear ℂ C₁] [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂] [SymmetricCategory C₂]
  [Preadditive C₂] [Linear ℂ C₂] [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂]
variable {V₁ : I × Bool → C₁} {V₂ : I × Bool → C₂}
variable (D₁ : ExchangedDuals V₁) (D₂ : ExchangedDuals V₂)

/-- Pairs of maps between words made of permutations of the legs, cups and caps on top,
transports, composites and multiples. -/
inductive Elem2 : {n n' : ℕ} → {w : Wd (I × Bool) n} → {w' : Wd (I × Bool) n'} →
    (word V₁ n w ⟶ word V₁ n' w') → (word V₂ n w ⟶ word V₂ n' w') → Prop
  | perm (n : ℕ) (w : Wd (I × Bool) n) (τ : Perm (Fin n)) :
      Elem2 (permMor D₁.S n w τ) (permMor D₂.S n w τ)
  | cupTop {n : ℕ} (w : Wd (I × Bool) n) (a : I × Bool) :
      Elem2 (D₁.cupTop w a) (D₂.cupTop w a)
  | capW (n : ℕ) (W : Wd (I × Bool) (n + 2)) (h : W.1.2 = bar W.2) :
      Elem2 (D₁.capW n W h) (D₂.capW n W h)
  | cast {p q : Σ n, Wd (I × Bool) n} (h : p = q) : Elem2 (sigCast V₁ h) (sigCast V₂ h)
  | comp {n n' n'' : ℕ} {w : Wd (I × Bool) n} {w' : Wd (I × Bool) n'} {w'' : Wd (I × Bool) n''}
      {F₁ : word V₁ n w ⟶ word V₁ n' w'} {F₂ : word V₂ n w ⟶ word V₂ n' w'}
      {G₁ : word V₁ n' w' ⟶ word V₁ n'' w''} {G₂ : word V₂ n' w' ⟶ word V₂ n'' w''} :
      Elem2 F₁ F₂ → Elem2 G₁ G₂ → Elem2 (F₁ ≫ G₁) (F₂ ≫ G₂)
  | smul {n n' : ℕ} {w : Wd (I × Bool) n} {w' : Wd (I × Bool) n'}
      {F₁ : word V₁ n w ⟶ word V₁ n' w'} {F₂ : word V₂ n w ⟶ word V₂ n' w'} (c : ℂ) :
      Elem2 F₁ F₂ → Elem2 (c • F₁) (c • F₂)

variable {D₁ D₂}

namespace Elem2

/-- **Such maps keep matched pairs of states.** -/
theorem matched (hloop : D₁.loop = D₂.loop) {n n' : ℕ} {w : Wd (I × Bool) n}
    {w' : Wd (I × Bool) n'} {F₁ : word V₁ n w ⟶ word V₁ n' w'} {F₂ : word V₂ n w ⟶ word V₂ n' w'}
    (hE : Elem2 D₁ D₂ F₁ F₂) :
    ∀ (f₁ : 𝟙_ C₁ ⟶ word V₁ n w) (f₂ : 𝟙_ C₂ ⟶ word V₂ n w), Matched2 D₁ D₂ w f₁ f₂ →
      Matched2 D₁ D₂ w' (f₁ ≫ F₁) (f₂ ≫ F₂) := by
  induction hE with
  | perm n w τ => exact fun f₁ f₂ hm => hm.perm τ
  | cupTop w a => exact fun f₁ f₂ hm => hm.cupTop a
  | capW n W h => exact fun f₁ f₂ hm => hm.capW hloop h
  | cast h => exact fun f₁ f₂ hm => hm.sigma h
  | comp _ _ ihF ihG =>
    intro f₁ f₂ hm
    simpa only [Category.assoc] using ihG _ _ (ihF _ _ hm)
  | smul c _ ih =>
    intro f₁ f₂ hm
    simpa only [Linear.comp_smul] using (ih _ _ hm).smul c

/-- The two casts along the same word equality form an elementary matched pair. -/
theorem castW {n : ℕ} {w w' : Wd (I × Bool) n} (h : w = w') :
    Elem2 D₁ D₂ (castW V₁ h) (castW V₂ h) := by
  rw [castW_eq_sigCast, castW_eq_sigCast]
  exact cast _

/-- The two top insertions at the same position form a related pair of morphisms. -/
theorem bubble (n k : ℕ) (hk : k ≤ n) (w : Wd (I × Bool) n) (a : I × Bool) :
    Elem2 D₁ D₂ (n := n + 1) (w := ((w, a) : Wd (I × Bool) (n + 1))) (n' := n + 1)
      (w' := Wd.insTop n k a w) (insertTop D₁.S n k w a) (insertTop D₂.S n k w a) := by
  rw [insertTop_eq_permMor D₁.S n k hk, insertTop_eq_permMor D₂.S n k hk]
  exact comp (perm _ _ _) (castW _)

/-- The two categories agree on word permutations. -/
theorem perm_w (n : ℕ) (w : Wd (I × Bool) n) (τ : Perm (Fin n)) (b : I × Bool) :
    Elem2 D₁ D₂ (n := n + 1) (w := ((w, b) : Wd (I × Bool) (n + 1))) (n' := n + 1)
      (w' := ((Wd.tgt n w τ, b) : Wd (I × Bool) (n + 1)))
      (permMor D₁.S n w τ ▷ V₁ b) (permMor D₂.S n w τ ▷ V₂ b) := by
  have e₁ : permMor D₁.S n w τ ▷ V₁ b = permMor D₁.S (n + 1) ((w, b) : Wd (I × Bool) (n + 1))
      (extPerm τ) ≫ Symmetry.castW V₁ (tgt_extPerm n ((w, b) : Wd (I × Bool) (n + 1)) τ).symm := by
    rw [permMor_extPerm]; simp
  have e₂ : permMor D₂.S n w τ ▷ V₂ b = permMor D₂.S (n + 1) ((w, b) : Wd (I × Bool) (n + 1))
      (extPerm τ) ≫ Symmetry.castW V₂ (tgt_extPerm n ((w, b) : Wd (I × Bool) (n + 1)) τ).symm := by
    rw [permMor_extPerm]; simp
  rw [e₁, e₂]
  exact comp (perm _ _ _) (castW _)

/-- The two categories agree on bubbled word permutations. -/
theorem bubble_w (n k : ℕ) (hk : k ≤ n) (w : Wd (I × Bool) n) (a b : I × Bool) :
    Elem2 D₁ D₂ (n := n + 2) (w := (((w, a), b) : Wd (I × Bool) (n + 2))) (n' := n + 2)
      (w' := ((Wd.insTop n k a w, b) : Wd (I × Bool) (n + 2)))
      (insertTop D₁.S n k w a ▷ V₁ b) (insertTop D₂.S n k w a ▷ V₂ b) := by
  rw [insertTop_eq_permMor D₁.S n k hk, insertTop_eq_permMor D₂.S n k hk, comp_whiskerRight,
    comp_whiskerRight, castW_whiskerRight, castW_whiskerRight]
  exact comp (perm_w _ _ _ _) (castW _)

/-- The two double-insertion morphisms with the same data form an elementary matched pair. -/
theorem ins2 (n : ℕ) (P : Wd (I × Bool) n) (a : I × Bool) (k1 k2 : ℕ) (hk1 : k1 ≤ n + 1)
    (hk2 : k2 ≤ n) : Elem2 D₁ D₂ (D₁.ins2 n P a k1 k2) (D₂.ins2 n P a k1 k2) :=
  comp (cupTop _ _) (comp (bubble_w _ _ hk2 _ _ _) (bubble _ _ hk1 _ _))

/-- **Right whiskering by a letter keeps such maps.** -/
theorem whisker {n n' : ℕ} {w : Wd (I × Bool) n} {w' : Wd (I × Bool) n'}
    {F₁ : word V₁ n w ⟶ word V₁ n' w'} {F₂ : word V₂ n w ⟶ word V₂ n' w'}
    (hE : Elem2 D₁ D₂ F₁ F₂) (b : I × Bool) :
    Elem2 D₁ D₂ (n := n + 1) (w := ((w, b) : Wd (I × Bool) (n + 1))) (n' := n' + 1)
      (w' := ((w', b) : Wd (I × Bool) (n' + 1))) (F₁ ▷ V₁ b) (F₂ ▷ V₂ b) := by
  induction hE with
  | perm n w τ => exact perm_w n w τ b
  | cupTop w a =>
    rw [D₁.cupTop_whiskerRight, D₂.cupTop_whiskerRight]
    exact ins2 _ _ _ _ _ (by omega) (by omega)
  | capW n W h =>
    rw [D₁.capW_whiskerRight, D₂.capW_whiskerRight]
    exact comp (bubble _ _ (by omega) _ _) (capW _ _ _)
  | cast h =>
    rename_i p q
    obtain ⟨n, w⟩ := p
    obtain ⟨n', w'⟩ := q
    rw [sigCast_whiskerRight, sigCast_whiskerRight]
    exact cast _
  | comp _ _ ihF ihG =>
    rw [comp_whiskerRight, comp_whiskerRight]
    exact comp ihF ihG
  | smul c _ ih =>
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.smul_whiskerRight]
    exact smul c ih

/-- Related pairs of morphisms stay related after placing them on top of a common word. -/
theorem topW {a a' : ℕ} {X : Wd (I × Bool) a} {Y : Wd (I × Bool) a'}
    {F₁ : word V₁ a X ⟶ word V₁ a' Y} {F₂ : word V₂ a X ⟶ word V₂ a' Y}
    (hE : Elem2 D₁ D₂ F₁ F₂) : ∀ (q : ℕ) (v : Wd (I × Bool) q),
      Elem2 D₁ D₂ (Symmetry.topW V₁ F₁ q v) (Symmetry.topW V₂ F₂ q v)
  | 0, _ => hE
  | q + 1, v => (topW hE q v.1).whisker v.2

end Elem2

/-! ## Diagrams read in context -/

/-- The flattening of an inverse is the inverse cast. -/
theorem flatMor_inv {C : Type u} [Category.{v} C] [MonoidalCategory C] {V : I × Bool → C}
    {X Y : Word (I × Bool)} (e : wordObj V X ≅ wordObj V Y)
    {h : (⟨wlen X, wflat X⟩ : Σ n, Wd (I × Bool) n) = ⟨wlen Y, wflat Y⟩}
    (he : flatMor V e.hom = sigCast V h) : flatMor V e.inv = sigCast V h.symm := by
  have k := flatMor_comp V e.hom e.inv
  rw [e.hom_inv_id, flatMor_id, he] at k
  calc flatMor V e.inv = sigCast V h.symm ≫ sigCast V h ≫ flatMor V e.inv := by simp
    _ = sigCast V h.symm := by rw [← k]; simp

variable (D₁ D₂) in
/-- A pair of maps between bracketed words which, read on flat words and placed on top of any
word, keeps matched pairs. -/
def Good {X Y : Word (I × Bool)} (f₁ : wordObj V₁ X ⟶ wordObj V₁ Y)
    (f₂ : wordObj V₂ X ⟶ wordObj V₂ Y) : Prop :=
  ∀ (p : ℕ) (u : Wd (I × Bool) p),
    Elem2 D₁ D₂ (bctx V₁ u (flatMor V₁ f₁)) (bctx V₂ u (flatMor V₂ f₂))

namespace Good

variable {X Y Z : Word (I × Bool)}

/-- Composites of good pairs are good. -/
theorem comp {f₁ : wordObj V₁ X ⟶ wordObj V₁ Y} {f₂ : wordObj V₂ X ⟶ wordObj V₂ Y}
    {g₁ : wordObj V₁ Y ⟶ wordObj V₁ Z} {g₂ : wordObj V₂ Y ⟶ wordObj V₂ Z}
    (hf : Good D₁ D₂ f₁ f₂) (hg : Good D₁ D₂ g₁ g₂) : Good D₁ D₂ (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  fun p u => by
    rw [flatMor_comp, flatMor_comp, bctx_comp, bctx_comp]
    exact Elem2.comp (hf p u) (hg p u)

/-- Tensor products of good pairs are good. -/
theorem tensor {X₁ Y₁ X₂ Y₂ : Word (I × Bool)}
    {f₁ : wordObj V₁ X₁ ⟶ wordObj V₁ Y₁} {f₂ : wordObj V₂ X₁ ⟶ wordObj V₂ Y₁}
    {g₁ : wordObj V₁ X₂ ⟶ wordObj V₁ Y₂} {g₂ : wordObj V₂ X₂ ⟶ wordObj V₂ Y₂}
    (hf : Good D₁ D₂ f₁ f₂) (hg : Good D₁ D₂ g₁ g₂) :
    Good D₁ D₂ (X := .tensor X₁ X₂) (Y := .tensor Y₁ Y₂) (f₁ ⊗ₘ g₁) (f₂ ⊗ₘ g₂) := fun p u => by
  rw [flatMor_tensor, flatMor_tensor, bctx_comp, bctx_comp, bctx_absorb_right, bctx_absorb_right,
    bctx_absorb_left, bctx_absorb_left]
  exact Elem2.comp (Elem2.comp (Elem2.cast _) (Elem2.comp (Elem2.topW (hf p u) _ _)
    (Elem2.cast _))) (Elem2.comp (Elem2.cast _) (Elem2.comp (hg _ _) (Elem2.cast _)))

/-- A cast-valued flattening in both categories gives a good pair. -/
theorem of_sig {f₁ : wordObj V₁ X ⟶ wordObj V₁ Y} {f₂ : wordObj V₂ X ⟶ wordObj V₂ Y}
    (h : (⟨wlen X, wflat X⟩ : Σ n, Wd (I × Bool) n) = ⟨wlen Y, wflat Y⟩)
    (h₁ : flatMor V₁ f₁ = sigCast V₁ h) (h₂ : flatMor V₂ f₂ = sigCast V₂ h) :
    Good D₁ D₂ f₁ f₂ := fun p u => by
  rw [h₁, h₂, bctx_sigCast, bctx_sigCast]
  exact Elem2.cast _

/-- The two identity morphisms on the same word form a good pair. -/
theorem id : Good D₁ D₂ (𝟙 (wordObj V₁ X)) (𝟙 (wordObj V₂ X)) :=
  of_sig rfl (by rw [flatMor_id, sigCast_rfl]) (by rw [flatMor_id, sigCast_rfl])

/-- The two cups on the same letter form a good pair. -/
theorem cup (a : I × Bool) : Good D₁ D₂ (X := .empty) (Y := .tensor (.letter a) (.letter (bar a)))
    (D₁.cup a) (D₂.cup a) := fun p u => by
  rw [bctx_cup, bctx_cup]
  exact Elem2.cupTop _ _

/-- The two caps on the same letter form a good pair. -/
theorem cap (a : I × Bool) : Good D₁ D₂ (X := .tensor (.letter (bar a)) (.letter a)) (Y := .empty)
    (D₁.cap a) (D₂.cap a) := fun p u => by
  rw [bctx_cap, bctx_cap, D₁.capTop_eq_capW, D₂.capTop_eq_capW]
  exact Elem2.capW _ _ _

/-- The two flips of the same pair of letters form a good pair. -/
theorem flip (a b : I × Bool) :
    Good D₁ D₂ (X := .tensor (.letter a) (.letter b)) (Y := .tensor (.letter b) (.letter a))
      (β_ (V₁ a) (V₁ b)).hom (β_ (V₂ a) (V₂ b)).hom := fun p u => by
  rw [bctx_flip D₁, bctx_flip D₂, swap_eq_permMor, swap_eq_permMor]
  exact Elem2.comp (Elem2.perm _ _ _) (Elem2.castW _)

end Good

/-- **Every matching diagram and its adjoint keep matched pairs in every context.** -/
theorem good_evalD (d₁ : MonoidalDagger C₁) (d₂ : MonoidalDagger C₂)
    (hβ₁ : ∀ a b : I × Bool, d₁.adjoint (β_ (V₁ a) (V₁ b)).hom = (β_ (V₁ b) (V₁ a)).hom)
    (hβ₂ : ∀ a b : I × Bool, d₂.adjoint (β_ (V₂ a) (V₂ b)).hom = (β_ (V₂ b) (V₂ a)).hom)
    (hc₁ : ∀ a : I × Bool, d₁.adjoint (D₁.cup a) = (β_ (V₁ a) (V₁ (bar a))).hom ≫ D₁.cap a)
    (hc₂ : ∀ a : I × Bool, d₂.adjoint (D₂.cup a) = (β_ (V₂ a) (V₂ (bar a))).hom ≫ D₂.cap a) :
    ∀ {X Y : Word (I × Bool)} (E : Diagram (MatchGen I) X Y),
      Good D₁ D₂ (evalD D₁ d₁ E) (evalD D₂ d₂ E) ∧
        Good D₁ D₂ (d₁.adjoint (evalD D₁ d₁ E)) (d₂.adjoint (evalD D₂ d₂ E)) := by
  intro X Y E
  induction E with
  | gen g =>
    cases g with
    | cup a =>
      simp only [evalD, MatchGen.eval]
      refine ⟨Good.cup a, ?_⟩
      rw [hc₁, hc₂]
      exact (Good.flip a (bar a)).comp (Good.cap a)
    | cap a =>
      simp only [evalD, MatchGen.eval]
      refine ⟨Good.cap a, ?_⟩
      rw [adjoint_cap D₁ d₁ hβ₁ hc₁, adjoint_cap D₂ d₂ hβ₂ hc₂]
      exact (Good.cup a).comp (Good.flip a (bar a))
    | flip a b =>
      simp only [evalD, MatchGen.eval]
      refine ⟨Good.flip a b, ?_⟩
      rw [hβ₁, hβ₂]
      exact Good.flip b a
  | id X =>
    simp only [evalD, d₁.adjoint_id, d₂.adjoint_id]
    exact ⟨Good.id, Good.id⟩
  | assoc X Y Z =>
    simp only [evalD, d₁.adjoint_associator, d₂.adjoint_associator]
    exact ⟨Good.of_sig _ (flatMor_assoc V₁ X Y Z) (flatMor_assoc V₂ X Y Z),
      Good.of_sig _
        (flatMor_inv (V := V₁) (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
          (α_ _ _ _) (flatMor_assoc V₁ X Y Z))
        (flatMor_inv (V := V₂) (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
          (α_ _ _ _) (flatMor_assoc V₂ X Y Z))⟩
  | unitL X =>
    simp only [evalD, d₁.adjoint_leftUnitor, d₂.adjoint_leftUnitor]
    exact ⟨Good.of_sig _ (flatMor_unitL V₁ X) (flatMor_unitL V₂ X),
      Good.of_sig _
        (flatMor_inv (V := V₁) (X := .tensor .empty X) (Y := X) (λ_ _) (flatMor_unitL V₁ X))
        (flatMor_inv (V := V₂) (X := .tensor .empty X) (Y := X) (λ_ _) (flatMor_unitL V₂ X))⟩
  | unitR X =>
    simp only [evalD, d₁.adjoint_rightUnitor, d₂.adjoint_rightUnitor]
    have h₁ : flatMor V₁ (X := .tensor X .empty) (Y := X) (ρ_ _).hom = sigCast V₁
        (p := ⟨wlen (.tensor X .empty), wflat (.tensor X .empty)⟩) (q := ⟨wlen X, wflat X⟩) rfl := by
      rw [flatMor_unitR, sigCast_rfl]
    have h₂ : flatMor V₂ (X := .tensor X .empty) (Y := X) (ρ_ _).hom = sigCast V₂
        (p := ⟨wlen (.tensor X .empty), wflat (.tensor X .empty)⟩) (q := ⟨wlen X, wflat X⟩) rfl := by
      rw [flatMor_unitR, sigCast_rfl]
    exact ⟨Good.of_sig _ h₁ h₂, Good.of_sig _
      (flatMor_inv (V := V₁) (X := .tensor X .empty) (Y := X) (ρ_ _) h₁)
      (flatMor_inv (V := V₂) (X := .tensor X .empty) (Y := X) (ρ_ _) h₂)⟩
  | comp g h ihg ihh =>
    simp only [evalD, d₁.adjoint_comp, d₂.adjoint_comp]
    exact ⟨ihg.1.comp ihh.1, ihh.2.comp ihg.2⟩
  | tensor g h ihg ihh =>
    simp only [evalD, adjoint_tensorHom]
    exact ⟨ihg.1.tensor ihh.1, ihg.2.tensor ihh.2⟩
  | adjoint g ih =>
    simp only [evalD, d₁.adjoint_adjoint, d₂.adjoint_adjoint]
    exact ⟨ih.2, ih.1⟩

/-- **Closed matching diagrams take one scalar in both categories** (Theorem 13.32: each closed
component contributes its loop value, whatever the category). -/
theorem evalD_closed (hloop : D₁.loop = D₂.loop) (d₁ : MonoidalDagger C₁)
    (d₂ : MonoidalDagger C₂)
    (hβ₁ : ∀ a b : I × Bool, d₁.adjoint (β_ (V₁ a) (V₁ b)).hom = (β_ (V₁ b) (V₁ a)).hom)
    (hβ₂ : ∀ a b : I × Bool, d₂.adjoint (β_ (V₂ a) (V₂ b)).hom = (β_ (V₂ b) (V₂ a)).hom)
    (hc₁ : ∀ a : I × Bool, d₁.adjoint (D₁.cup a) = (β_ (V₁ a) (V₁ (bar a))).hom ≫ D₁.cap a)
    (hc₂ : ∀ a : I × Bool, d₂.adjoint (D₂.cup a) = (β_ (V₂ a) (V₂ (bar a))).hom ≫ D₂.cap a)
    (E : Diagram (MatchGen I) .empty .empty) :
    ∃ c : ℂ, evalD D₁ d₁ E = c • 𝟙 _ ∧ evalD D₂ d₂ E = c • 𝟙 _ := by
  have h := (good_evalD d₁ d₂ hβ₁ hβ₂ hc₁ hc₂ E).1 0 PUnit.unit
  have e₁ : flatMor V₁ (X := .empty) (Y := .empty) (evalD D₁ d₁ E) = evalD D₁ d₁ E := by
    simp [flatMor, wIso]
  have e₂ : flatMor V₂ (X := .empty) (Y := .empty) (evalD D₂ d₂ E) = evalD D₂ d₂ E := by
    simp [flatMor, wIso]
  rw [e₁, e₂, bctx_nil_zero, bctx_nil_zero] at h
  have m := h.matched hloop (𝟙 _) (𝟙 _) (by
    simpa [ExchangedDuals.stateMor, ExchangedDuals.cupWord, permMor] using
      (Matched2.state (D₁ := D₁) (D₂ := D₂) 0 PUnit.unit 1))
  simpa using m.closed

end SymPlGH.Tensor.Symmetry
