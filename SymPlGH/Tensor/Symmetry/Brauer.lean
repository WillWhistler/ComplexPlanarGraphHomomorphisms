module

public import SymPlGH.Tensor.Symmetry.ColoredPerm
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Matched states of exchanged duals

Theorem 13.32, matching calculations: in a diagram made of the cups, adjoint caps and swaps, each closed
oriented component contributes `n` for its label. The reduction bends inputs to outputs and treats a cup as
one matched pair; swaps permute the legs by the adjacent-transposition relations; a cap joining two pairs is
moved next to those pairs by naturality, and the snake then joins the two remaining legs into one pair; a cap
on a single pair gives its squared norm.

Letters are pairs `(i, b)`: `(i, true)` stands for a generator `V_i`, `(i, false)` for its
conjugate (`bar` exchanges them). `ExchangedDuals` records cups `s i : 𝟙 ⟶ V_i ⊗ V̄_i`,
`r i : 𝟙 ⟶ V̄_i ⊗ V_i` and caps `cs i`, `cr i` with the two snakes, the exchanged-cup and
exchanged-cap identities and the loop value `λ i`.

A *matched state* (`stateMor`) is the product of cups of a list of pairs (`cupWord`) followed by
a permutation of the legs (`permMor`). Appending a cup at the top keeps matched states
(`stateMor_cupTop`) and a permutation of the legs keeps them by functoriality (`stateMor_perm`).
By the recursion of `permMor` a matched state is a smaller matched state, a cup, and the
bubbling of its two legs (`stateMor_peel`). According to where the two legs are bubbled, a cap on
the two top legs closes a loop (`step00`, `step10`), joins two pairs by a snake (`step0k`,
`step1k`, `stepk0`, `stepk1`), or passes below both legs to the smaller state (`stepkk`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Equiv

universe u v w

variable {I : Type w}

/-- The conjugate letter. -/
@[reducible] def bar (a : I × Bool) : I × Bool := (a.1, !a.2)

/-- Barring a label twice returns it. -/
@[simp] theorem bar_bar (a : I × Bool) : bar (bar a) = a := by
  obtain ⟨i, b⟩ := a; cases b <;> rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **Exchanged duals** for a family of letters: cups, caps, snakes, exchanged cups and loop
values (Theorem 13.32). -/
structure ExchangedDuals (V : I × Bool → C) where
  s : ∀ i, 𝟙_ C ⟶ V (i, true) ⊗ V (i, false)
  r : ∀ i, 𝟙_ C ⟶ V (i, false) ⊗ V (i, true)
  cs : ∀ i, V (i, true) ⊗ V (i, false) ⟶ 𝟙_ C
  cr : ∀ i, V (i, false) ⊗ V (i, true) ⟶ 𝟙_ C
  loop : I → ℂ
  exch_cup : ∀ i, r i ≫ (β_ _ _).hom = s i
  exch_cap : ∀ i, (β_ _ _).hom ≫ cr i = cs i
  zag_s : ∀ i, s i ▷ V (i, true) ≫ (α_ _ _ _).hom ≫ V (i, true) ◁ cr i = (λ_ _).hom ≫ (ρ_ _).inv
  zag_r : ∀ i, r i ▷ V (i, false) ≫ (α_ _ _ _).hom ≫ V (i, false) ◁ cs i =
    (λ_ _).hom ≫ (ρ_ _).inv
  zig_s : ∀ i, V (i, false) ◁ s i ≫ (α_ _ _ _).inv ≫ cr i ▷ V (i, false) =
    (ρ_ _).hom ≫ (λ_ _).inv
  zig_r : ∀ i, V (i, true) ◁ r i ≫ (α_ _ _ _).inv ≫ cs i ▷ V (i, true) =
    (ρ_ _).hom ≫ (λ_ _).inv
  loop_s : ∀ i, s i ≫ cs i = loop i • 𝟙 _

namespace ExchangedDuals

variable {V : I × Bool → C} (D : ExchangedDuals V)

/-- The exchanged cap is the braiding followed by the cap. -/
theorem exch_cap' (i : I) : (β_ _ _).hom ≫ D.cs i = D.cr i := by
  rw [← D.exch_cap, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-- The cup of a letter with its conjugate. -/
def cup : (a : I × Bool) → (𝟙_ C ⟶ V a ⊗ V (bar a))
  | (i, true) => D.s i
  | (i, false) => D.r i

/-- The cap of the conjugate of a letter with the letter. -/
def cap : (a : I × Bool) → (V (bar a) ⊗ V a ⟶ 𝟙_ C)
  | (i, true) => D.cr i
  | (i, false) => D.cs i

/-- The cup on top of a word. -/
def cupTop {n : ℕ} (w : Wd (I × Bool) n) (a : I × Bool) :
    word V n w ⟶ word V (n + 2) (((w, a), bar a) : Wd (I × Bool) (n + 2)) :=
  (ρ_ _).inv ≫ word V n w ◁ D.cup a ≫ (α_ _ _ _).inv

/-- The cap on the two top legs of a word. -/
def capTop {n : ℕ} (w : Wd (I × Bool) n) (x : I × Bool) :
    word V (n + 2) (((w, bar x), x) : Wd (I × Bool) (n + 2)) ⟶ word V n w :=
  (α_ _ _ _).hom ≫ word V n w ◁ D.cap x ≫ (ρ_ _).hom

/-- Top cups are natural. -/
@[reassoc]
theorem cupTop_natural {n : ℕ} {w w' : Wd (I × Bool) n} (f : word V n w ⟶ word V n w')
    (a : I × Bool) :
    f ≫ D.cupTop w' a = D.cupTop w a ≫ ((f ▷ V a) ▷ V (bar a)) := by
  simp only [cupTop, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

end ExchangedDuals

/-- Twice a number, by a recursion that unfolds reducibly. -/
@[reducible] def dbl : ℕ → ℕ
  | 0 => 0
  | m + 1 => dbl m + 2

/-- The word of a list of pairs: each letter followed by its conjugate. -/
@[reducible] def std : (m : ℕ) → Wd (I × Bool) m → Wd (I × Bool) (dbl m)
  | 0, _ => PUnit.unit
  | m + 1, ps => ((std m ps.1, ps.2), bar ps.2)

/-- The top cycle inserts the top letter at the given position. -/
theorem tgt_topCycle {L : Type w} (n k : ℕ) (hk : k ≤ n) (w : Wd L n) (a : L) :
    Wd.tgt (n + 1) ((w, a) : Wd L (n + 1)) (topCycle (⟨n - k, by omega⟩ : Fin (n + 1))) =
      Wd.insTop n k a w := by
  show Wd.insTop n (n - (topImage (topCycle (⟨n - k, by omega⟩ : Fin (n + 1))) : ℕ)) a
    (Wd.tgt n w (restPerm (topCycle (⟨n - k, by omega⟩ : Fin (n + 1))))) = _
  rw [topImage_topCycle, restPerm_topCycle, Wd.tgt_one]
  congr 1
  simp only
  omega

/-- **A bubbling is a permutation**: the cycle carrying the top slot down `k` places. -/
theorem insertTop_eq_permMor {L : Type w} {V : L → C} (S : LetterSymmetry V) (n k : ℕ)
    (hk : k ≤ n) (w : Wd L n) (a : L) :
    insertTop S n k w a = permMor S (n + 1) ((w, a) : Wd L (n + 1))
      (topCycle (⟨n - k, by omega⟩ : Fin (n + 1))) ≫ castW V (tgt_topCycle n k hk w a) := by
  rw [permMor_succ_eq S n ((w, a) : Wd L (n + 1)) _ 1 (restPerm_topCycle _) k
    (by rw [topImage_topCycle]; simp only; omega), permMor_one,
    insertTop_congr_word S n k (Wd.tgt_one n w) a]
  simp only [castW_whiskerRight, castW_trans_assoc, castW_trans, Category.assoc, castW_self,
    Category.id_comp, Category.comp_id]

namespace ExchangedDuals

variable {V : I × Bool → C} (D : ExchangedDuals V)

/-- The crossings of the symmetric category on the letters. -/
abbrev S (_ : ExchangedDuals V) : LetterSymmetry V := LetterSymmetry.ofSymmetric V

/-- The product of the cups of a list of pairs. -/
def cupWord : (m : ℕ) → (ps : Wd (I × Bool) m) → (𝟙_ C ⟶ word V (dbl m) (std m ps))
  | 0, _ => 𝟙 _
  | m + 1, ps => cupWord m ps.1 ≫ D.cupTop (std m ps.1) ps.2

/-- **A matched state**: the cups of a list of pairs followed by a permutation of the legs. -/
def stateMor (m : ℕ) (ps : Wd (I × Bool) m) (σ : Perm (Fin (dbl m))) :
    𝟙_ C ⟶ word V (dbl m) (Wd.tgt (dbl m) (std m ps) σ) :=
  D.cupWord m ps ≫ permMor D.S (dbl m) (std m ps) σ

/-- A permutation of the legs keeps matched states. -/
theorem stateMor_perm (m : ℕ) (ps : Wd (I × Bool) m) (σ τ : Perm (Fin (dbl m))) :
    D.stateMor m ps σ ≫ permMor D.S (dbl m) (Wd.tgt (dbl m) (std m ps) σ) τ =
      D.stateMor m ps (τ * σ) ≫ castW V (Wd.tgt_mul (dbl m) (std m ps) τ σ).symm := by
  simp only [stateMor, Category.assoc, permMor_mul D.S (dbl m) (std m ps) τ σ, castW_trans,
    castW_self, Category.comp_id]

/-- Extending twice by a pair gives the standard word of the next size. -/
theorem tgt_extext (m : ℕ) (ps : Wd (I × Bool) m) (σ : Perm (Fin (dbl m))) (a : I × Bool) :
    (((Wd.tgt (dbl m) (std m ps) σ, a), bar a) : Wd (I × Bool) (dbl m + 2)) =
      Wd.tgt (dbl (m + 1)) (std (m + 1) (ps, a)) (extPerm (extPerm σ)) := by
  rw [← tgt_extPerm (dbl m + 1) (std (m + 1) (ps, a)) (extPerm σ)]
  change ((Wd.tgt (dbl m) (std m ps) σ, a), bar a) =
    (Wd.tgt (dbl m + 1) ((std m ps, a) : Wd (I × Bool) (dbl m + 1)) (extPerm σ), bar a)
  rw [← tgt_extPerm (dbl m) ((std m ps, a) : Wd (I × Bool) (dbl m + 1)) σ]

/-- A cup on top keeps matched states. -/
theorem stateMor_cupTop (m : ℕ) (ps : Wd (I × Bool) m) (σ : Perm (Fin (dbl m))) (a : I × Bool) :
    D.stateMor m ps σ ≫ D.cupTop (Wd.tgt (dbl m) (std m ps) σ) a =
      D.stateMor (m + 1) (ps, a) (extPerm (extPerm σ)) ≫
        castW V (tgt_extext m ps σ a).symm := by
  simp only [stateMor, Category.assoc]
  rw [D.cupTop_natural]
  change D.cupWord m ps ≫ D.cupTop (std m ps) a ≫ _ =
    (D.cupWord m ps ≫ D.cupTop (std m ps) a) ≫ permMor D.S (dbl m + 2)
      (((std m ps, a), bar a) : Wd (I × Bool) (dbl m + 2)) (extPerm (extPerm σ)) ≫ _
  rw [permMor_extPerm, permMor_extPerm]
  simp only [comp_whiskerRight, Category.assoc, castW_whiskerRight, castW_trans, castW_self,
    Category.comp_id]

/-! ## Local calculations -/

/-- The cup and cap of a letter satisfy the snake. -/
theorem zag (a : I × Bool) :
    D.cup a ▷ V a ≫ (α_ _ _ _).hom ≫ V a ◁ D.cap a = (λ_ _).hom ≫ (ρ_ _).inv := by
  obtain ⟨i, b⟩ := a; cases b
  · exact D.zag_r i
  · exact D.zag_s i

/-- The other snake of a letter. -/
theorem zig (a : I × Bool) :
    V (bar a) ◁ D.cup a ≫ (α_ _ _ _).inv ≫ D.cap a ▷ V (bar a) = (ρ_ _).hom ≫ (λ_ _).inv := by
  obtain ⟨i, b⟩ := a; cases b
  · exact D.zig_r i
  · exact D.zig_s i

/-- A state slides through a crossing strand (naturality and the hexagon). -/
theorem state_slide (Y : C) {A B : C} (η : 𝟙_ C ⟶ A ⊗ B) :
    Y ◁ η ≫ (α_ _ _ _).inv ≫ (β_ Y A).hom ▷ B ≫ (α_ _ _ _).hom ≫ A ◁ (β_ Y B).hom =
      (ρ_ Y).hom ≫ (λ_ Y).inv ≫ η ▷ Y ≫ (α_ _ _ _).hom := by
  have hex := BraidedCategory.braiding_tensor_right_hom Y A B
  have nat := BraidedCategory.braiding_naturality_right Y η
  rw [braiding_tensorUnit_right] at nat
  calc _ = (Y ◁ η ≫ (β_ Y (A ⊗ B)).hom) ≫ (α_ _ _ _).hom := by
        rw [hex]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by rw [nat]; simp only [Category.assoc]

/-- The snake of the exchanged pair `(c ∘ cup, cap ∘ c)` on the conjugate letter. -/
theorem rev_zag (a : I × Bool) :
    (D.cup a ≫ (β_ _ _).hom) ▷ V (bar a) ≫ (α_ _ _ _).hom ≫
        V (bar a) ◁ ((β_ _ _).hom ≫ D.cap a) = (λ_ _).hom ≫ (ρ_ _).inv := by
  let P : ExactPairing (V a) (V (bar a)) :=
    { coevaluation' := D.cup a
      evaluation' := D.cap a
      coevaluation_evaluation' := D.zig a
      evaluation_coevaluation' := D.zag a }
  have h := (@BraidedCategory.exactPairing_swap C _ _ _ (V a) (V (bar a)) P).evaluation_coevaluation'
  change (D.cup a ≫ (β_ (V (bar a)) (V a)).inv) ▷ V (bar a) ≫ _ ≫
    V (bar a) ◁ ((β_ (V a) (V (bar a))).hom ≫ D.cap a) = _ at h
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding] at h
  exact h

/-- The crossed cap `V a ⊗ V ā ⟶ 𝟙`. -/
def capX (a : I × Bool) : V a ⊗ V (bar a) ⟶ 𝟙_ C := (β_ _ _).hom ≫ D.cap a

/-- The cup followed by the exchanged cap is the loop scalar. -/
theorem cup_capX (a : I × Bool) : D.cup a ≫ D.capX a = D.loop a.1 • 𝟙 _ := by
  obtain ⟨i, b⟩ := a; cases b
  · change D.r i ≫ (β_ _ _).hom ≫ D.cs i = _
    rw [← Category.assoc, D.exch_cup, D.loop_s]
  · change D.s i ≫ (β_ _ _).hom ≫ D.cr i = _
    rw [D.exch_cap, D.loop_s]

/-- The cap of the conjugate letter is the crossed cap. -/
theorem cap_bar (a : I × Bool) :
    (eqToHom (by rw [bar_bar]) : V a ⊗ V (bar a) ⟶ V (bar (bar a)) ⊗ V (bar a)) ≫
      D.cap (bar a) = D.capX a := by
  obtain ⟨i, b⟩ := a; cases b
  · simp only [capX, eqToHom_refl, Category.id_comp]
    exact (D.exch_cap' i).symm
  · simp only [capX, eqToHom_refl, Category.id_comp]
    exact (D.exch_cap i).symm

/-- A costate slides under a crossing strand (naturality and the hexagon). -/
theorem costate_slide {A B : C} (ε : A ⊗ B ⟶ 𝟙_ C) (Z : C) :
    (α_ _ _ _).hom ≫ A ◁ (β_ B Z).hom ≫ (α_ _ _ _).inv ≫ (β_ A Z).hom ▷ B ≫ (α_ _ _ _).hom ≫
        Z ◁ ε = ε ▷ Z ≫ (λ_ Z).hom ≫ (ρ_ Z).inv := by
  have hex := BraidedCategory.braiding_tensor_left_hom A B Z
  have nat := BraidedCategory.braiding_naturality_left ε Z
  rw [braiding_tensorUnit_left] at nat
  calc _ = (β_ (A ⊗ B) Z).hom ≫ Z ◁ ε := by
        rw [hex]; simp only [Category.assoc]
    _ = _ := by rw [← nat]

/-- The cup of a letter on top of an object. -/
def cupT (P : C) (a : I × Bool) : P ⟶ (P ⊗ V a) ⊗ V (bar a) :=
  (ρ_ P).inv ≫ P ◁ D.cup a ≫ (α_ _ _ _).inv

/-- The cap of a letter on top of an object. -/
def capT (P : C) (x : I × Bool) : (P ⊗ V (bar x)) ⊗ V x ⟶ P :=
  (α_ _ _ _).hom ≫ P ◁ D.cap x ≫ (ρ_ P).hom

/-- The crossed cap on top of an object. -/
def capXT (P : C) (a : I × Bool) : (P ⊗ V a) ⊗ V (bar a) ⟶ P :=
  (α_ _ _ _).hom ≫ P ◁ D.capX a ≫ (ρ_ P).hom

/-- The top cup is the cup at the word. -/
theorem cupTop_eq {n : ℕ} (w : Wd (I × Bool) n) (a : I × Bool) :
    D.cupTop w a = D.cupT (word V n w) a := rfl

/-- The top cap is the cap at the word. -/
theorem capTop_eq {n : ℕ} (w : Wd (I × Bool) n) (x : I × Bool) :
    D.capTop w x = D.capT (word V n w) x := rfl

/-- The cup is natural in the passive object. -/
theorem cupT_natural {P P' : C} (f : P ⟶ P') (a : I × Bool) :
    f ≫ D.cupT P' a = D.cupT P a ≫ ((f ▷ V a) ▷ V (bar a)) := by
  simp only [cupT, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

/-- Caps at words are natural. -/
theorem capT_natural {P P' : C} (f : P ⟶ P') (x : I × Bool) :
    ((f ▷ V (bar x)) ▷ V x) ≫ D.capT P' x = D.capT P x ≫ f := by
  simp only [capT]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

/-- A cup followed by a cap is the loop value of the label. -/
theorem cupT_capXT (P : C) (a : I × Bool) : D.cupT P a ≫ D.capXT P a = D.loop a.1 • 𝟙 P := by
  simp only [cupT, capXT, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, D.cup_capX, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- A cup, a swap and a cap give the loop scalar. -/
theorem cupT_swap_capT (P : C) (a : I × Bool) :
    D.cupT P a ≫ swap D.S P a (bar a) ≫ D.capT P a = D.loop a.1 • 𝟙 P := by
  rw [← D.cupT_capXT P a]
  simp only [cupT, capT, capXT, swap, capX, LetterSymmetry.ofSymmetric, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_comp]

/-- The first core snake identity holds. -/
theorem core_one (a : I × Bool) :
    (ρ_ (V a)).inv ≫ V a ◁ D.cup a ≫ (α_ _ _ _).inv ≫ (β_ (V a) (V a)).hom ▷ V (bar a) ≫
      (α_ _ _ _).hom ≫ V a ◁ D.capX a ≫ (ρ_ _).hom = 𝟙 _ := by
  have sl := state_slide (V a) (D.cup a)
  simp only [capX, whiskerLeft_comp]
  calc _ = (ρ_ (V a)).inv ≫ (V a ◁ D.cup a ≫ (α_ _ _ _).inv ≫ (β_ (V a) (V a)).hom ▷ V (bar a) ≫
        (α_ _ _ _).hom ≫ V a ◁ (β_ (V a) (V (bar a))).hom) ≫ V a ◁ D.cap a ≫ (ρ_ _).hom := by
        simp only [Category.assoc]
    _ = (λ_ _).inv ≫ (D.cup a ▷ V a ≫ (α_ _ _ _).hom ≫ V a ◁ D.cap a) ≫ (ρ_ _).hom := by
        rw [sl]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by rw [D.zag]; simp

/-- **Snake through a crossing**, first form: a cup on top whose first leg crosses the letter
below it, capped with that letter. -/
@[reassoc]
theorem snake_one (P : C) (a : I × Bool) :
    D.cupT (P ⊗ V a) a ≫ (swap D.S P a a ▷ V (bar a)) ≫ D.capXT (P ⊗ V a) a = 𝟙 _ := by
  have core := D.core_one a
  simp only [cupT, capXT, swap, LetterSymmetry.ofSymmetric]
  calc _ = 𝟙 _ ⊗≫ P ◁ ((ρ_ (V a)).inv ≫ V a ◁ D.cup a ≫ (α_ _ _ _).inv ≫
        (β_ (V a) (V a)).hom ▷ V (bar a) ≫ (α_ _ _ _).hom ≫ V a ◁ D.capX a ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [core]; monoidal

/-- The third core snake identity holds. -/
theorem core_three (a : I × Bool) :
    (ρ_ (V (bar a))).inv ≫ V (bar a) ◁ D.cup a ≫ V (bar a) ◁ (β_ (V a) (V (bar a))).hom ≫
      (α_ _ _ _).inv ≫ (β_ (V (bar a)) (V (bar a))).hom ▷ V a ≫ (α_ _ _ _).hom ≫
      V (bar a) ◁ D.cap a ≫ (ρ_ _).hom = 𝟙 _ := by
  have sl := state_slide (V (bar a)) (D.cup a ≫ (β_ (V a) (V (bar a))).hom)
  have rz := D.rev_zag a
  have inv : V (bar a) ◁ D.cap a = V (bar a) ◁ (β_ (V (bar a)) (V a)).hom ≫
      V (bar a) ◁ ((β_ (V a) (V (bar a))).hom ≫ D.cap a) := by
    rw [← whiskerLeft_comp, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  rw [inv]
  calc _ = (ρ_ _).inv ≫ (V (bar a) ◁ (D.cup a ≫ (β_ (V a) (V (bar a))).hom) ≫ (α_ _ _ _).inv ≫
        (β_ (V (bar a)) (V (bar a))).hom ▷ V a ≫ (α_ _ _ _).hom ≫
        V (bar a) ◁ (β_ (V (bar a)) (V a)).hom) ≫
        V (bar a) ◁ ((β_ (V a) (V (bar a))).hom ≫ D.cap a) ≫ (ρ_ _).hom := by
        simp only [whiskerLeft_comp, Category.assoc]
    _ = (λ_ _).inv ≫ ((D.cup a ≫ (β_ _ _).hom) ▷ V (bar a) ≫ (α_ _ _ _).hom ≫
        V (bar a) ◁ ((β_ _ _).hom ≫ D.cap a)) ≫ (ρ_ _).hom := by
        rw [sl]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by rw [rz]; simp

/-- **Snake through a crossing**, second form. -/
@[reassoc]
theorem snake_three (P : C) (a : I × Bool) :
    D.cupT (P ⊗ V (bar a)) a ≫ swap D.S (P ⊗ V (bar a)) a (bar a) ≫
      (swap D.S P (bar a) (bar a) ▷ V a) ≫ D.capT (P ⊗ V (bar a)) a = 𝟙 _ := by
  have core := D.core_three a
  simp only [cupT, capT, swap, LetterSymmetry.ofSymmetric]
  calc _ = 𝟙 _ ⊗≫ P ◁ ((ρ_ (V (bar a))).inv ≫ V (bar a) ◁ D.cup a ≫
        V (bar a) ◁ (β_ (V a) (V (bar a))).hom ≫
        (α_ _ _ _).inv ≫ (β_ (V (bar a)) (V (bar a))).hom ▷ V a ≫ (α_ _ _ _).hom ≫
        V (bar a) ◁ D.cap a ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [core]; monoidal

/-- **A strand passes a cap**: a letter crossing both legs of a capped pair. -/
@[reassoc]
theorem pass_cap (Q : C) (y z : I × Bool) :
    swap D.S (Q ⊗ V (bar y)) y z ≫ (swap D.S Q (bar y) z ▷ V y) ≫ D.capT (Q ⊗ V z) y =
      D.capT Q y ▷ V z := by
  have sl := costate_slide (D.cap y) (V z)
  simp only [capT, swap, LetterSymmetry.ofSymmetric]
  calc _ = 𝟙 _ ⊗≫ Q ◁ ((α_ _ _ _).hom ≫ V (bar y) ◁ (β_ (V y) (V z)).hom ≫ (α_ _ _ _).inv ≫
        (β_ (V (bar y)) (V z)).hom ▷ V y ≫ (α_ _ _ _).hom ≫ V z ◁ D.cap y) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [sl]; monoidal

/-- A swap followed by a cap is the exchanged cap. -/
@[reassoc]
theorem swap_capT (P : C) (a : I × Bool) :
    swap D.S P a (bar a) ≫ D.capT P a = D.capXT P a := by
  simp only [capT, capXT, swap, capX, LetterSymmetry.ofSymmetric, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_comp]

/-- A swap followed by the exchanged cap is the cap. -/
@[reassoc]
theorem swap_capXT (P : C) (a : I × Bool) :
    swap D.S P (bar a) a ≫ D.capXT P a = D.capT P a := by
  simp only [capT, capXT, swap, capX, LetterSymmetry.ofSymmetric, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, SymmetricCategory.symmetry_assoc]

/-- The cap is natural in the passive object. -/
theorem capXT_natural {P P' : C} (f : P ⟶ P') (a : I × Bool) :
    ((f ▷ V a) ▷ V (bar a)) ≫ D.capXT P' a = D.capXT P a ≫ f := by
  simp only [capXT]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

/-- The cap at the dual letter is the exchanged cap. -/
theorem capT_bar (P : C) (a : I × Bool) :
    D.capT P (bar a) = (eqToHom (by rw [bar_bar])) ≫ D.capXT P a := by
  have h := D.cap_bar a
  obtain ⟨i, b⟩ := a; cases b
  · simp only [eqToHom_refl, Category.id_comp] at h ⊢
    simp only [capT, capXT, h]
    rfl
  · simp only [eqToHom_refl, Category.id_comp] at h ⊢
    simp only [capT, capXT, h]
    rfl

/-- The cap on the two top letters of an object, given that the lower letter is the conjugate
of the upper one. -/
def capG (P : C) (y x : I × Bool) (h : y = bar x) : (P ⊗ V y) ⊗ V x ⟶ P :=
  (eqToHom (by rw [h]) ▷ V x) ≫ D.capT P x

/-- The general cap at a matching pair is the cap. -/
theorem capG_rfl (P : C) (x : I × Bool) : D.capG P (bar x) x rfl = D.capT P x := by
  simp [capG]

/-- General caps are natural. -/
theorem capG_natural {P P' : C} (f : P ⟶ P') (y x : I × Bool) (h : y = bar x) :
    ((f ▷ V y) ▷ V x) ≫ D.capG P' y x h = D.capG P y x h ≫ f := by
  subst h; rw [capG_rfl, capG_rfl, capT_natural]

/-- The general cap at a double dual is the exchanged cap. -/
theorem capG_bar (P : C) (a : I × Bool) (h : a = bar (bar a)) :
    D.capG P a (bar a) h = D.capXT P a := by
  rw [capG, capT_bar, eqToHom_whiskerRight, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-! ### The cap on the top two legs after a cup and two insertions -/

/-- A cup followed by the matching general cap is the loop scalar. -/
theorem cap_case00 (P : C) (a : I × Bool) (h : a = bar (bar a)) :
    D.cupT P a ≫ D.capG P a (bar a) h = D.loop a.1 • 𝟙 P := by
  rw [capG_bar, cupT_capXT]

/-- A cup, a swap and the matching general cap give the loop scalar. -/
theorem cap_case10 (P : C) (a : I × Bool) (h : bar a = bar a) :
    D.cupT P a ≫ swap D.S P a (bar a) ≫ D.capG P (bar a) a h = D.loop a.1 • 𝟙 P := by
  rw [capG_rfl, cupT_swap_capT]

/-- Capping after a cup recovers the inner morphism. -/
theorem cap_case0k {Q Q' : C} (a : I × Bool) (F : Q ⊗ V a ⟶ Q') (h : a = bar (bar a)) :
    D.cupT (Q ⊗ V a) a ≫ ((swap D.S Q a a ≫ (F ▷ V a)) ▷ V (bar a)) ≫
      D.capG Q' a (bar a) h = F := by
  rw [comp_whiskerRight, Category.assoc, capG_natural, capG_bar, snake_one_assoc]

/-- Capping after a cup and swap recovers the inner morphism. -/
theorem cap_case1k {Q Q' : C} (a : I × Bool) (F : Q ⊗ V a ⟶ Q') (h : bar a = bar a) :
    D.cupT (Q ⊗ V a) a ≫ ((swap D.S Q a a ≫ (F ▷ V a)) ▷ V (bar a)) ≫
      swap D.S Q' a (bar a) ≫ D.capG Q' (bar a) a h = F := by
  rw [capG_rfl, comp_whiskerRight, Category.assoc, ← Category.assoc ((F ▷ V a) ▷ V (bar a)),
    swap_natural, Category.assoc, capT_natural, swap_capT_assoc, snake_one_assoc]

/-- Capping a dual letter after a cup recovers the inner morphism. -/
theorem cap_casek0 {Q Q' : C} (a : I × Bool) (G : Q ⊗ V (bar a) ⟶ Q') (h : bar a = bar a) :
    D.cupT (Q ⊗ V (bar a)) a ≫ swap D.S (Q ⊗ V (bar a)) a (bar a) ≫
      ((swap D.S Q (bar a) (bar a) ≫ (G ▷ V (bar a))) ▷ V a) ≫ D.capG Q' (bar a) a h = G := by
  rw [capG_rfl, comp_whiskerRight, Category.assoc, capT_natural, snake_three_assoc]

/-- Capping a dual letter after a cup and swaps recovers the inner morphism. -/
theorem cap_casek1 {Q Q' : C} (a : I × Bool) (G : Q ⊗ V (bar a) ⟶ Q') (h : a = bar (bar a)) :
    D.cupT (Q ⊗ V (bar a)) a ≫ (swap D.S Q (bar a) a ▷ V (bar a)) ≫
      swap D.S (Q ⊗ V a) (bar a) (bar a) ≫ ((swap D.S Q a (bar a) ≫ (G ▷ V a)) ▷ V (bar a)) ≫
      D.capG Q' a (bar a) h = G := by
  have br := swap_braid D.S Q (bar a) a (bar a)
  rw [comp_whiskerRight, Category.assoc, capG_natural, capG_bar]
  calc _ = D.cupT (Q ⊗ V (bar a)) a ≫ ((swap D.S Q (bar a) a ▷ V (bar a)) ≫
        swap D.S (Q ⊗ V a) (bar a) (bar a) ≫ (swap D.S Q a (bar a) ▷ V (bar a))) ≫
        D.capXT (Q ⊗ V (bar a)) a ≫ G := by simp only [Category.assoc]
    _ = G := by
      rw [← br]
      simp only [Category.assoc]
      rw [swap_capXT_assoc, snake_three_assoc]

/-- Capping deeper letters after a cup recovers the inner morphism. -/
theorem cap_casekk {R R' R'' : C} (y a : I × Bool) (F : R ⊗ V a ⟶ R')
    (G : R' ⊗ V (bar a) ⟶ R'') :
    D.cupT ((R ⊗ V (bar y)) ⊗ V y) a ≫
      ((swap D.S (R ⊗ V (bar y)) y a ≫ ((swap D.S R (bar y) a ≫ (F ▷ V (bar y))) ▷ V y)) ▷
        V (bar a)) ≫
      swap D.S (R' ⊗ V (bar y)) y (bar a) ≫
      ((swap D.S R' (bar y) (bar a) ≫ (G ▷ V (bar y))) ▷ V y) ≫ D.capT R'' y =
      D.capT R y ≫ D.cupT R a ≫ (F ▷ V (bar a)) ≫ G := by
  calc _ = D.cupT ((R ⊗ V (bar y)) ⊗ V y) a ≫ ((swap D.S (R ⊗ V (bar y)) y a ≫
        (swap D.S R (bar y) a ▷ V y) ≫ ((F ▷ V (bar y)) ▷ V y)) ▷ V (bar a)) ≫
        (swap D.S (R' ⊗ V (bar y)) y (bar a) ≫ (swap D.S R' (bar y) (bar a) ▷ V y) ≫
        ((G ▷ V (bar y)) ▷ V y) ≫ D.capT R'' y) := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = D.cupT ((R ⊗ V (bar y)) ⊗ V y) a ≫ ((swap D.S (R ⊗ V (bar y)) y a ≫
        (swap D.S R (bar y) a ▷ V y) ≫ ((F ▷ V (bar y)) ▷ V y)) ▷ V (bar a)) ≫
        ((D.capT R' y ▷ V (bar a)) ≫ G) := by rw [capT_natural, pass_cap_assoc]
    _ = D.cupT ((R ⊗ V (bar y)) ⊗ V y) a ≫ ((swap D.S (R ⊗ V (bar y)) y a ≫
        (swap D.S R (bar y) a ▷ V y) ≫ ((F ▷ V (bar y)) ▷ V y) ≫ D.capT R' y) ▷ V (bar a)) ≫
        G := by simp only [comp_whiskerRight, Category.assoc]
    _ = D.cupT ((R ⊗ V (bar y)) ⊗ V y) a ≫ (((D.capT R y ▷ V a) ≫ F) ▷ V (bar a)) ≫ G := by
        rw [capT_natural, pass_cap_assoc]
    _ = _ := by
        rw [← Category.assoc (D.capT R y), cupT_natural]
        simp only [comp_whiskerRight, Category.assoc]

/-! ### Capping after a cup and two insertions, on words -/

/-- The cap on the two top letters of a word. -/
def capW (n : ℕ) (W : Wd (I × Bool) (n + 2)) (h : W.1.2 = bar W.2) :
    word V (n + 2) W ⟶ word V n W.1.1 :=
  D.capG (word V n W.1.1) W.1.2 W.2 h

/-- A cup on top of a word whose two legs are then bubbled down. -/
abbrev ins2 (n : ℕ) (P : Wd (I × Bool) n) (a : I × Bool) (k1 k2 : ℕ) :
    word V n P ⟶ word V (n + 2) (Wd.insTop (n + 1) k1 (bar a) (Wd.insTop n k2 a P)) :=
  D.cupTop P a ≫ (insertTop D.S n k2 P a ▷ V (bar a)) ≫
    insertTop D.S (n + 1) k1 (Wd.insTop n k2 a P) (bar a)

/-- Inserting a pair at positions `0, 0` and capping it gives the loop value. -/
theorem step00 (n : ℕ) (P : Wd (I × Bool) n) (a : I × Bool) (h : a = bar (bar a)) :
    D.ins2 n P a 0 0 ≫ D.capW n _ h = D.loop a.1 • 𝟙 _ := by
  simp only [ins2, capW, insertTop_zero, insertTop_succ, id_whiskerRight, Category.id_comp,
    Category.comp_id, Category.assoc, cupTop_eq, capTop_eq]
  exact D.cap_case00 _ a h

/-- Inserting a pair at positions `1, 0` and capping it gives the loop value. -/
theorem step10 (n : ℕ) (P : Wd (I × Bool) n) (a : I × Bool) (h : bar a = bar a) :
    D.ins2 n P a 1 0 ≫ D.capW n _ h = D.loop a.1 • 𝟙 _ := by
  simp only [ins2, capW, insertTop_zero, insertTop_succ, id_whiskerRight, Category.id_comp,
    Category.comp_id, Category.assoc, cupTop_eq, capTop_eq]
  exact D.cap_case10 _ a h

/-- Inserting a pair at positions `0, k + 1` and capping it moves the top letter to position `k`. -/
theorem step0k (n : ℕ) (Q : Wd (I × Bool) n) (a : I × Bool) (k : ℕ) (h : a = bar (bar a)) :
    D.ins2 (n + 1) ((Q, a) : Wd (I × Bool) (n + 1)) a 0 (k + 1) ≫ D.capW (n + 1) _ h =
      insertTop D.S n k Q a := by
  simp only [ins2, capW, insertTop_zero, insertTop_succ, id_whiskerRight, Category.id_comp,
    Category.comp_id, Category.assoc, cupTop_eq, capTop_eq]
  exact D.cap_case0k a _ h

/-- Inserting a pair at positions `1, k + 1` and capping it moves the top letter to position `k`. -/
theorem step1k (n : ℕ) (Q : Wd (I × Bool) n) (a : I × Bool) (k : ℕ) (h : bar a = bar a) :
    D.ins2 (n + 1) ((Q, a) : Wd (I × Bool) (n + 1)) a 1 (k + 1) ≫ D.capW (n + 1) _ h =
      insertTop D.S n k Q a := by
  simp only [ins2, capW, insertTop_zero, insertTop_succ, id_whiskerRight, Category.id_comp,
    Category.comp_id, Category.assoc, cupTop_eq, capTop_eq]
  exact D.cap_case1k a _ h

/-- Inserting a pair at positions `k + 2, 0` and capping it moves the top letter to position `k`. -/
theorem stepk0 (n : ℕ) (Q : Wd (I × Bool) n) (a : I × Bool) (k : ℕ) (h : bar a = bar a) :
    D.ins2 (n + 1) ((Q, bar a) : Wd (I × Bool) (n + 1)) a (k + 2) 0 ≫ D.capW (n + 1) _ h =
      insertTop D.S n k Q (bar a) := by
  simp only [ins2, capW, insertTop_zero, insertTop_succ, id_whiskerRight, Category.id_comp,
    Category.comp_id, Category.assoc, cupTop_eq, capTop_eq]
  exact D.cap_casek0 a _ h

/-- Inserting a pair at positions `k + 2, 1` and capping it moves the top letter to position `k`. -/
theorem stepk1 (n : ℕ) (Q : Wd (I × Bool) n) (a : I × Bool) (k : ℕ) (h : a = bar (bar a)) :
    D.ins2 (n + 1) ((Q, bar a) : Wd (I × Bool) (n + 1)) a (k + 2) 1 ≫ D.capW (n + 1) _ h =
      insertTop D.S n k Q (bar a) := by
  simp only [ins2, capW, insertTop_zero, insertTop_succ, id_whiskerRight, Category.id_comp,
    Category.comp_id, Category.assoc, cupTop_eq, capTop_eq]
  exact D.cap_casek1 a _ h

/-- Inserting a pair below a capped top pair commutes with the top cap. -/
theorem stepkk (n : ℕ) (R : Wd (I × Bool) n) (y a : I × Bool) (k k' : ℕ) (h : bar y = bar y) :
    D.ins2 (n + 2) (((R, bar y), y) : Wd (I × Bool) (n + 2)) a (k + 2) (k' + 2) ≫
        D.capW (n + 2) _ h = D.capTop R y ≫ D.ins2 n R a k k' := by
  simp only [ins2, capW, insertTop_zero, insertTop_succ, id_whiskerRight, Category.id_comp,
    Category.comp_id, Category.assoc, cupTop_eq, capTop_eq, capG_rfl]
  exact D.cap_casekk y a _ _

/-- **Peeling the top pair** of a matched state: by the recursion of the action, a matched state
of `m + 1` pairs is a matched state of `m` pairs, the top cup, and the bubbling of its two legs. -/
theorem stateMor_peel (m : ℕ) (ps : Wd (I × Bool) (m + 1)) (σ : Perm (Fin (dbl m + 2))) :
    D.stateMor (m + 1) ps σ = D.stateMor m ps.1 (restPerm (restPerm σ)) ≫
      D.ins2 (dbl m) (Wd.tgt (dbl m) (std m ps.1) (restPerm (restPerm σ))) ps.2
        (dbl m + 1 - (topImage σ : ℕ)) (dbl m - (topImage (restPerm σ) : ℕ)) := by
  simp only [stateMor, ins2, Category.assoc]
  rw [cupTop_natural_assoc]
  simp only [cupWord, Category.assoc]
  rw [permMor_succ, permMor_succ, comp_whiskerRight]
  simp only [Category.assoc]

/-- The top cap is the word cap of the top pair. -/
theorem capTop_eq_capW (n : ℕ) (R : Wd (I × Bool) n) (y : I × Bool) :
    D.capTop R y = D.capW n (((R, bar y), y) : Wd (I × Bool) (n + 2)) rfl := by
  simp [capW, capG_rfl, capTop_eq]

/-- A cup passes below a letter on top of it. -/
theorem cupT_whiskerRight (P : C) (a b : I × Bool) :
    D.cupT P a ▷ V b = D.cupT (P ⊗ V b) a ≫ (swap D.S P b a ▷ V (bar a)) ≫
      swap D.S (P ⊗ V a) b (bar a) := by
  have sl := state_slide (V b) (D.cup a)
  simp only [cupT, swap, LetterSymmetry.ofSymmetric]
  calc _ = 𝟙 _ ⊗≫ P ◁ ((ρ_ (V b)).hom ≫ (λ_ (V b)).inv ≫ D.cup a ▷ V b ≫
        (α_ _ _ _).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← sl]; monoidal

/-- A cap passes below a letter on top of it. -/
theorem capG_whiskerRight (P : C) (y x : I × Bool) (h : y = bar x) (b : I × Bool) :
    D.capG P y x h ▷ V b = swap D.S (P ⊗ V y) x b ≫ (swap D.S P y b ▷ V x) ≫
      D.capG (P ⊗ V b) y x h := by
  subst h
  rw [capG_rfl, capG_rfl, pass_cap]

/-- Whiskering a top cup on the right is a pair insertion at positions `1, 1`. -/
theorem cupTop_whiskerRight {n : ℕ} (w : Wd (I × Bool) n) (a b : I × Bool) :
    D.cupTop w a ▷ V b = D.ins2 (n + 1) ((w, b) : Wd (I × Bool) (n + 1)) a 1 1 := by
  simp only [ins2, insertTop_succ, insertTop_zero, id_whiskerRight, Category.comp_id, cupTop_eq]
  exact D.cupT_whiskerRight _ a b

/-- Whiskering a word cap on the right is an insertion followed by the word cap one level up. -/
theorem capW_whiskerRight (n : ℕ) (W : Wd (I × Bool) (n + 2)) (h : W.1.2 = bar W.2)
    (b : I × Bool) :
    D.capW n W h ▷ V b = insertTop D.S (n + 2) 2 W b ≫
      D.capW (n + 1) ((((W.1.1, b), W.1.2), W.2) : Wd (I × Bool) (n + 3)) h := by
  simp only [capW, insertTop_succ, insertTop_zero, id_whiskerRight, Category.comp_id,
    Category.assoc]
  exact D.capG_whiskerRight _ _ _ h b

end ExchangedDuals

end SymPlGH.Tensor.Symmetry
