module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairCarrier

/-!
# One-sided actions of a host on the letters of a pair, after a central cut

Lemma 15.17 (the left action composed with the passage is a module for the lifted
opposite), Lemma 15.17 (the operator algebra of a piece is the product chart of the neutral left action of `T_i`
and the neutral right action of `T_j` turned to the left by the passage), Lemma 15.16.

In a monoidal category with a central cut `κ`, a host acting on one letter of a pair from the left or the right
acts on the pair.

On a pair `x ⊗ y` a left action on `x` and a right action on `y` act on the two letters (`pairL`, `pairR`); they
keep their module, unit and cut laws after the cut (`pairL_mul`, `pairR_mul`, ...), and they commute, acting on
different letters (`pairL_pairR_comm`). A host passing the first letter by `px` and acting on the second from the
left by `K` (`passAct`), and a host returning over the second letter by `py'` and acting on the first from the right
(`backAct`), keep the module, unit and cut laws of `K` after the cut when the product passes the letter by the
passages of its two factors (`passAct_mul`, `backAct_mul`, ...); they commute when the host passes the right action and
returns over the left action through the same crossing (`passAct_backAct_comm`). The square of a left action under the
passage of a host gives the square under its return through an involutive crossing (`back_square_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {κ : ∀ Y : C, Y ⟶ Y}

/-! ### The pair forms -/

section Pair

variable {A D x y : C}

/-- **A left action on the first letter of a pair.** -/
def pairL (l : A ⊗ x ⟶ x) (y : C) : A ⊗ (x ⊗ y) ⟶ x ⊗ y := (α_ A x y).inv ≫ (l ▷ y)

/-- **A right action on the second letter of a pair.** -/
def pairR (x : C) (r : y ⊗ D ⟶ y) : (x ⊗ y) ⊗ D ⟶ x ⊗ y := (α_ x y D).hom ≫ (x ◁ r)

variable {l : A ⊗ x ⟶ x} {r : y ⊗ D ⟶ y}

/-- **A module law on the first letter after the cut is one on the pair.** -/
theorem pairL_mul (hκ : CentralCutFamily κ) {M : A ⊗ A ⟶ A}
    (h : κ _ ≫ (M ▷ x) ≫ l = κ _ ≫ (α_ A A x).hom ≫ (A ◁ l) ≫ l) :
    κ _ ≫ (M ▷ (x ⊗ y)) ≫ pairL l y = κ _ ≫ (α_ A A (x ⊗ y)).hom ≫ (A ◁ pairL l y) ≫ pairL l y := by
  have e1 : (M ▷ (x ⊗ y)) ≫ pairL l y = (α_ (A ⊗ A) x y).inv ≫ (((M ▷ x) ≫ l) ▷ y) ≫ 𝟙 _ := by
    unfold pairL
    rw [MonoidalCategory.associator_inv_naturality_left_assoc, MonoidalCategory.comp_whiskerRight, Category.comp_id]
  have e2 : (α_ A A (x ⊗ y)).hom ≫ (A ◁ pairL l y) ≫ pairL l y =
      (α_ (A ⊗ A) x y).inv ≫ (((α_ A A x).hom ≫ (A ◁ l) ≫ l) ▷ y) ≫ 𝟙 _ := by
    unfold pairL
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc,
      Category.comp_id]
    rw [MonoidalCategory.associator_inv_naturality_middle_assoc]
    monoidal
  rw [e1, e2]
  exact hκ.pre_wr h _ _

/-- **A cut absorbed on the first letter after the cut is absorbed on the pair.** -/
theorem pairL_cut (hκ : CentralCutFamily κ) {Q : A ⟶ A} (h : κ _ ≫ (Q ▷ x) ≫ l = κ _ ≫ l) :
    κ _ ≫ (Q ▷ (x ⊗ y)) ≫ pairL l y = κ _ ≫ pairL l y := by
  have e1 : (Q ▷ (x ⊗ y)) ≫ pairL l y = (α_ A x y).inv ≫ (((Q ▷ x) ≫ l) ▷ y) ≫ 𝟙 _ := by
    unfold pairL
    rw [MonoidalCategory.associator_inv_naturality_left_assoc, MonoidalCategory.comp_whiskerRight, Category.comp_id]
  have e2 : pairL l y = (α_ A x y).inv ≫ (l ▷ y) ≫ 𝟙 _ := by rw [Category.comp_id]; rfl
  rw [e1, e2]
  exact hκ.pre_wr h _ _

/-- **A module law on the second letter after the cut is one on the pair.** -/
theorem pairR_mul (hκ : CentralCutFamily κ) {M : D ⊗ D ⟶ D}
    (h : κ _ ≫ (y ◁ M) ≫ r = κ _ ≫ (α_ y D D).inv ≫ (r ▷ D) ≫ r) :
    κ _ ≫ ((x ⊗ y) ◁ M) ≫ pairR x r = κ _ ≫ (α_ (x ⊗ y) D D).inv ≫ (pairR x r ▷ D) ≫ pairR x r := by
  have e1 : ((x ⊗ y) ◁ M) ≫ pairR x r = (α_ x y (D ⊗ D)).hom ≫ (x ◁ ((y ◁ M) ≫ r)) ≫ 𝟙 _ := by
    unfold pairR
    rw [MonoidalCategory.associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp, Category.comp_id]
  have e2 : (α_ (x ⊗ y) D D).inv ≫ (pairR x r ▷ D) ≫ pairR x r =
      (α_ x y (D ⊗ D)).hom ≫ (x ◁ ((α_ y D D).inv ≫ (r ▷ D) ≫ r)) ≫ 𝟙 _ := by
    unfold pairR
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc,
      Category.comp_id]
    rw [MonoidalCategory.associator_naturality_middle_assoc]
    monoidal
  rw [e1, e2]
  exact hκ.pre_w h _ _

/-- **A cut absorbed on the second letter after the cut is absorbed on the pair.** -/
theorem pairR_cut (hκ : CentralCutFamily κ) {Q : D ⟶ D} (h : κ _ ≫ (y ◁ Q) ≫ r = κ _ ≫ r) :
    κ _ ≫ ((x ⊗ y) ◁ Q) ≫ pairR x r = κ _ ≫ pairR x r := by
  have e1 : ((x ⊗ y) ◁ Q) ≫ pairR x r = (α_ x y D).hom ≫ (x ◁ ((y ◁ Q) ≫ r)) ≫ 𝟙 _ := by
    unfold pairR
    rw [MonoidalCategory.associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp, Category.comp_id]
  have e2 : pairR x r = (α_ x y D).hom ≫ (x ◁ r) ≫ 𝟙 _ := by rw [Category.comp_id]; rfl
  rw [e1, e2]
  exact hκ.pre_w h _ _

/-- **The two pair actions commute** (Lemma 15.17): they act on different letters. -/
theorem pairL_pairR_comm :
    (pairL l y ▷ D) ≫ pairR x r = (α_ A (x ⊗ y) D).hom ≫ (A ◁ pairR x r) ≫ pairL l y := by
  unfold pairL pairR
  have e : ((l ▷ y) ▷ D) ≫ (α_ x y D).hom ≫ (x ◁ r) =
      (α_ (A ⊗ x) y D).hom ≫ ((A ⊗ x) ◁ r) ≫ (l ▷ y) := by
    rw [MonoidalCategory.associator_naturality_left_assoc, MonoidalCategory.whisker_exchange]
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, e, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.associator_inv_naturality_right_assoc]
  monoidal

end Pair

/-! ### Actions on the far letter of a pair, through the passage over the near letter -/

section Far

variable {H x y : C}

/-- **A host acting on the second letter of a pair from the left** (Lemma 15.16): it passes the first letter, then
acts on the second by `K`. -/
def passAct (px : H ⊗ x ⟶ x ⊗ H) (K : H ⊗ y ⟶ y) : H ⊗ (x ⊗ y) ⟶ x ⊗ y :=
  (α_ H x y).inv ≫ (px ▷ y) ≫ (α_ x H y).hom ≫ (x ◁ K)

/-- **A host acting on the first letter of a pair from the right** (Lemma 15.16): it returns over the second letter,
then acts on the first by `K`. -/
def backAct (py' : y ⊗ H ⟶ H ⊗ y) (K : x ⊗ H ⟶ x) : (x ⊗ y) ⊗ H ⟶ x ⊗ y :=
  (α_ x y H).hom ≫ (x ◁ py') ≫ (α_ x H y).inv ≫ (K ▷ y)

variable {px : H ⊗ x ⟶ x ⊗ H} {py' : y ⊗ H ⟶ H ⊗ y}

/-- **The action through the passage is a module after the cut** when the product passes the first letter by the
passages of its two factors and `K` is a module for it after the cut. -/
theorem passAct_mul (hκ : CentralCutFamily κ) {K : H ⊗ y ⟶ y} {M : H ⊗ H ⟶ H}
    (hM : (M ▷ x) ≫ px = (α_ H H x).hom ≫ (H ◁ px) ≫ (α_ H x H).inv ≫ (px ▷ H) ≫ (α_ x H H).hom ≫ (x ◁ M))
    (hK : κ _ ≫ (M ▷ y) ≫ K = κ _ ≫ (α_ H H y).hom ≫ (H ◁ K) ≫ K) :
    κ _ ≫ (M ▷ (x ⊗ y)) ≫ passAct px K = κ _ ≫ (α_ H H (x ⊗ y)).hom ≫ (H ◁ passAct px K) ≫ passAct px K := by
  have e1 : (M ▷ (x ⊗ y)) ≫ passAct px K = (𝟙 _ ⊗≫ ((H ◁ px) ▷ y) ⊗≫ ((px ▷ H) ▷ y) ⊗≫ 𝟙 _) ≫
      (x ◁ ((M ▷ y) ≫ K)) ≫ 𝟙 _ := by
    have h : (M ▷ (x ⊗ y)) ≫ (α_ H x y).inv ≫ (px ▷ y) = (α_ (H ⊗ H) x y).inv ≫ (((M ▷ x) ≫ px) ▷ y) := by
      rw [MonoidalCategory.associator_inv_naturality_left_assoc, MonoidalCategory.comp_whiskerRight]
    unfold passAct
    rw [reassoc_of% h, hM]
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.comp_id]
    rw [MonoidalCategory.associator_naturality_middle_assoc]
    monoidal
  have e2 : (α_ H H (x ⊗ y)).hom ≫ (H ◁ passAct px K) ≫ passAct px K =
      (𝟙 _ ⊗≫ ((H ◁ px) ▷ y) ⊗≫ ((px ▷ H) ▷ y) ⊗≫ 𝟙 _) ≫ (x ◁ ((α_ H H y).hom ≫ (H ◁ K) ≫ K)) ≫ 𝟙 _ := by
    unfold passAct
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.comp_id]
    rw [MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc,
      MonoidalCategory.associator_naturality_right_assoc]
    monoidal
  rw [e1, e2]
  exact hκ.pre_w hK _ _

/-- **A cut absorbed by `K` after the cut is absorbed by the action through the passage** when it passes the first
letter. -/
theorem passAct_cut (hκ : CentralCutFamily κ) {K : H ⊗ y ⟶ y} {Q : H ⟶ H}
    (hQ : (Q ▷ x) ≫ px = px ≫ (x ◁ Q)) (hK : κ _ ≫ (Q ▷ y) ≫ K = κ _ ≫ K) :
    κ _ ≫ (Q ▷ (x ⊗ y)) ≫ passAct px K = κ _ ≫ passAct px K := by
  have e1 : (Q ▷ (x ⊗ y)) ≫ passAct px K =
      ((α_ H x y).inv ≫ (px ▷ y) ≫ (α_ x H y).hom) ≫ (x ◁ ((Q ▷ y) ≫ K)) ≫ 𝟙 _ := by
    have h : (Q ▷ (x ⊗ y)) ≫ (α_ H x y).inv ≫ (px ▷ y) = (α_ H x y).inv ≫ (((Q ▷ x) ≫ px) ▷ y) := by
      rw [MonoidalCategory.associator_inv_naturality_left_assoc, MonoidalCategory.comp_whiskerRight]
    unfold passAct
    rw [reassoc_of% h, hQ]
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.comp_id]
    rw [MonoidalCategory.associator_naturality_middle_assoc]
  have e2 : passAct px K = ((α_ H x y).inv ≫ (px ▷ y) ≫ (α_ x H y).hom) ≫ (x ◁ K) ≫ 𝟙 _ := by
    unfold passAct
    simp only [Category.assoc, Category.comp_id]
  rw [e1, e2]
  exact hκ.pre_w hK _ _

/-- **The action through the return is a module after the cut** when the product returns over the second letter by
the returns of its two factors and `K` is a module for it after the cut. -/
theorem backAct_mul (hκ : CentralCutFamily κ) {K : x ⊗ H ⟶ x} {M : H ⊗ H ⟶ H}
    (hM : (y ◁ M) ≫ py' = (α_ y H H).inv ≫ (py' ▷ H) ≫ (α_ H y H).hom ≫ (H ◁ py') ≫ (α_ H H y).inv ≫ (M ▷ y))
    (hK : κ _ ≫ (x ◁ M) ≫ K = κ _ ≫ (α_ x H H).inv ≫ (K ▷ H) ≫ K) :
    κ _ ≫ ((x ⊗ y) ◁ M) ≫ backAct py' K = κ _ ≫ (α_ (x ⊗ y) H H).inv ≫ (backAct py' K ▷ H) ≫ backAct py' K := by
  have e1 : ((x ⊗ y) ◁ M) ≫ backAct py' K = (𝟙 _ ⊗≫ (x ◁ (py' ▷ H)) ⊗≫ (x ◁ (H ◁ py')) ⊗≫ 𝟙 _) ≫
      (((x ◁ M) ≫ K) ▷ y) ≫ 𝟙 _ := by
    have h : ((x ⊗ y) ◁ M) ≫ (α_ x y H).hom ≫ (x ◁ py') = (α_ x y (H ⊗ H)).hom ≫ (x ◁ ((y ◁ M) ≫ py')) := by
      rw [MonoidalCategory.associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]
    unfold backAct
    rw [reassoc_of% h, hM]
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.comp_id]
    rw [MonoidalCategory.associator_inv_naturality_middle_assoc]
    monoidal
  have e2 : (α_ (x ⊗ y) H H).inv ≫ (backAct py' K ▷ H) ≫ backAct py' K =
      (𝟙 _ ⊗≫ (x ◁ (py' ▷ H)) ⊗≫ (x ◁ (H ◁ py')) ⊗≫ 𝟙 _) ≫ (((α_ x H H).inv ≫ (K ▷ H) ≫ K) ▷ y) ≫ 𝟙 _ := by
    unfold backAct
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, Category.comp_id]
    rw [MonoidalCategory.associator_naturality_left_assoc, ← MonoidalCategory.whisker_exchange_assoc,
      MonoidalCategory.associator_inv_naturality_left_assoc]
    monoidal
  rw [e1, e2]
  exact hκ.pre_wr hK _ _

/-- **A cut absorbed by `K` after the cut is absorbed by the action through the return** when it returns over the
second letter. -/
theorem backAct_cut (hκ : CentralCutFamily κ) {K : x ⊗ H ⟶ x} {Q : H ⟶ H}
    (hQ : (y ◁ Q) ≫ py' = py' ≫ (Q ▷ y)) (hK : κ _ ≫ (x ◁ Q) ≫ K = κ _ ≫ K) :
    κ _ ≫ ((x ⊗ y) ◁ Q) ≫ backAct py' K = κ _ ≫ backAct py' K := by
  have e1 : ((x ⊗ y) ◁ Q) ≫ backAct py' K =
      ((α_ x y H).hom ≫ (x ◁ py') ≫ (α_ x H y).inv) ≫ (((x ◁ Q) ≫ K) ▷ y) ≫ 𝟙 _ := by
    have h : ((x ⊗ y) ◁ Q) ≫ (α_ x y H).hom ≫ (x ◁ py') = (α_ x y H).hom ≫ (x ◁ ((y ◁ Q) ≫ py')) := by
      rw [MonoidalCategory.associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]
    unfold backAct
    rw [reassoc_of% h, hQ]
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.comp_id]
    rw [MonoidalCategory.associator_inv_naturality_middle_assoc]
  have e2 : backAct py' K = ((α_ x y H).hom ≫ (x ◁ py') ≫ (α_ x H y).inv) ≫ (K ▷ y) ≫ 𝟙 _ := by
    unfold backAct
    simp only [Category.assoc, Category.comp_id]
  rw [e1, e2]
  exact hκ.pre_wr hK _ _

/-- **The two far actions commute** (Lemma 15.17): when the host passes the right action on the first letter by
crossing its acting copy by `X`, and returns over the left action on the second letter by the same crossing. -/
theorem passAct_backAct_comm {Kx : x ⊗ H ⟶ x} {Ky : H ⊗ y ⟶ y} {X : H ⊗ H ⟶ H ⊗ H}
    (hKx : (H ◁ Kx) ≫ px = (α_ H x H).inv ≫ (px ▷ H) ≫ (α_ x H H).hom ≫ (x ◁ X) ≫ (α_ x H H).inv ≫ (Kx ▷ H))
    (hKy : (Ky ▷ H) ≫ py' = (α_ H y H).hom ≫ (H ◁ py') ≫ (α_ H H y).inv ≫ (X ▷ y) ≫ (α_ H H y).hom ≫ (H ◁ Ky)) :
    (passAct px Ky ▷ H) ≫ backAct py' Kx = (α_ H (x ⊗ y) H).hom ≫ (H ◁ backAct py' Kx) ≫ passAct px Ky := by
  calc (passAct px Ky ▷ H) ≫ backAct py' Kx
      = 𝟙 _ ⊗≫ (px ▷ (y ⊗ H)) ⊗≫ (x ◁ ((Ky ▷ H) ≫ py')) ⊗≫ ((Kx ▷ y)) := by
        unfold passAct backAct
        monoidal
    _ = 𝟙 _ ⊗≫ (px ▷ (y ⊗ H)) ⊗≫ (x ◁ ((α_ H y H).hom ≫ (H ◁ py') ≫ (α_ H H y).inv ≫ (X ▷ y) ≫
          (α_ H H y).hom ≫ (H ◁ Ky))) ⊗≫ (Kx ▷ y) := by rw [hKy]
    _ = 𝟙 _ ⊗≫ (px ⊗ₘ py') ⊗≫ (x ◁ (X ▷ y)) ⊗≫ (Kx ⊗ₘ Ky) := by
        rw [MonoidalCategory.tensorHom_def px py', MonoidalCategory.tensorHom_def' Kx Ky]
        monoidal
    _ = 𝟙 _ ⊗≫ (H ◁ (x ◁ py')) ⊗≫ (((α_ H x H).inv ≫ (px ▷ H) ≫ (α_ x H H).hom ≫ (x ◁ X) ≫
          (α_ x H H).inv ≫ (Kx ▷ H)) ▷ y) ⊗≫ (x ◁ Ky) := by
        rw [MonoidalCategory.tensorHom_def' px py', MonoidalCategory.tensorHom_def Kx Ky]
        monoidal
    _ = 𝟙 _ ⊗≫ (H ◁ (x ◁ py')) ⊗≫ (((H ◁ Kx) ≫ px) ▷ y) ⊗≫ (x ◁ Ky) := by rw [hKx]
    _ = _ := by
        unfold passAct backAct
        monoidal

/-- **The square of a left action returned by a host**, from the square of the host passing it, the unitarity of
the passage and the involutive self-crossing. -/
theorem back_square_left {e : H ⟶ H} {Y : H ⊗ y ⟶ y ⊗ H} {Y' : y ⊗ H ⟶ H ⊗ y} {S : H ⊗ H ⟶ H ⊗ H}
    {K : H ⊗ y ⟶ y}
    (hE : (H ◁ K) ≫ Y = (α_ H H y).inv ≫ (S ▷ y) ≫ (α_ H H y).hom ≫ (H ◁ Y) ≫ (α_ H y H).inv ≫ (K ▷ H))
    (hYY : Y ≫ Y' = e ▷ y) (hY'Y : Y' ≫ Y = y ◁ e) (hSS : S ≫ S = e ⊗ₘ e) (hSe : S ≫ (e ▷ H) = S)
    (hK : (e ▷ y) ≫ K = K) (hY'e : (y ◁ e) ≫ Y' = Y') (hY'e' : Y' ≫ (e ▷ y) = Y') :
    (K ▷ H) ≫ Y' = (α_ H y H).hom ≫ (H ◁ Y') ≫ (α_ H H y).inv ≫ (S ▷ y) ≫ (α_ H H y).hom ≫ (H ◁ K) := by
  have h1 : ((α_ H y H).hom ≫ (H ◁ Y') ≫ (α_ H H y).inv ≫ (S ▷ y) ≫ (α_ H H y).hom) ≫
      ((α_ H H y).inv ≫ (S ▷ y) ≫ (α_ H H y).hom ≫ (H ◁ Y) ≫ (α_ H y H).inv) =
      ((e ▷ y) ▷ H) ≫ ((H ⊗ y) ◁ e) := by
    calc _ = (α_ H y H).hom ≫ (H ◁ Y') ≫ (α_ H H y).inv ≫ ((S ≫ S) ▷ y) ≫ (α_ H H y).hom ≫ (H ◁ Y) ≫
          (α_ H y H).inv := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
      _ = (α_ H y H).hom ≫ (H ◁ Y') ≫ (e ▷ (H ⊗ y)) ≫ (H ◁ ((e ▷ y) ≫ Y)) ≫ (α_ H y H).inv := by
          rw [hSS, MonoidalCategory.tensorHom_def]; monoidal
      _ = (α_ H y H).hom ≫ (e ▷ (y ⊗ H)) ≫ (H ◁ (Y' ≫ (e ▷ y) ≫ Y)) ≫ (α_ H y H).inv := by
          rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = _ := by rw [← Category.assoc Y', hY'e', hY'Y]; monoidal
  have h2 : (H ◁ K) ≫ (e ▷ y) = ((α_ H H y).inv ≫ (S ▷ y) ≫ (α_ H H y).hom ≫ (H ◁ Y) ≫ (α_ H y H).inv) ≫
      (K ▷ H) ≫ Y' := by
    rw [← hYY, reassoc_of% hE]; simp only [Category.assoc]
  have h3 : (S ▷ y) ≫ (α_ H H y).hom ≫ (H ◁ K) ≫ (e ▷ y) = (S ▷ y) ≫ (α_ H H y).hom ≫ (H ◁ K) := by
    rw [MonoidalCategory.whisker_exchange, ← MonoidalCategory.associator_naturality_left_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, hSe]
  have h4 : (K ▷ H) ≫ Y' = ((e ▷ y) ▷ H) ≫ ((H ⊗ y) ◁ e) ≫ (K ▷ H) ≫ Y' := by
    rw [MonoidalCategory.whisker_exchange_assoc, hY'e, ← MonoidalCategory.comp_whiskerRight_assoc, hK]
  rw [h4, ← reassoc_of% h1]
  simp only [Category.assoc] at h2 ⊢
  rw [← h2, h3]

end Far

end SymPlGH.Evaluation.Odd.Record
