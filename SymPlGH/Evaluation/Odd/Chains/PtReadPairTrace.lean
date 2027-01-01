module

public import SymPlGH.Evaluation.Odd.Chains.PtReadTensorFix

/-!
# Two cups side by side read at a pin fixed by the cut of its passage (Lemma 15.17)

Lemma 15.17 (the positive partial trace of the projection onto `J`, through two cups side
by side), Lemma 15.17 (the passage past a concatenation is the successive passage).

Through a reading at the points of a reference (`PtRead`), with the points passing a word `X` isometrically and
`Q = passCut X t₀ t₀` the cut of the points of `t₀` returning past `X`:

* `sum_whiskerLeft_fix`, `rd_comp_whiskerLeft_fix`: a map beside `X` on the right, applied to a vector whose
  coordinate on `X` is fixed by `Q`, reads at `t₀` as the map read at `t₀` (the passage of `t₀` is literal);
* `rd_comp_whiskerRight_pt`, `rd_comp_assoc_hom_pt`, `rd_comp_assoc_inv_pt`: the other steps at `t₀`;
* `rd_sideCupsBody`: **the partial trace of `E` through two cups side by side, read at `t₀`, is the planar contraction
  of the readings at `t₀`** `Σ c(u₁, x₁') c(x₂', u₂) E(x₁ x₂ | x₁' x₂') m(g | u₁, x₁) m(h | x₂, u₂)`, when both legs
  of the cup and the output of the product are fixed by `Q`;
* `rd_sideUnits`: the pair of units `η ⊗ η` read at `t₀` is `η(g) η(h)` when `η` is fixed by `Q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The partial trace of `E` through two cups side by side, without the unitor of the unit**:
`(c ▷ 𝟙) α (X ◁ ((X ◁ c) α⁻¹ (E ▷ X) α)) α⁻¹ (m ▷ X X) (X ◁ m)`. -/
def sideCupsBody {X : C} (c : 𝟙_ C ⟶ X ⊗ X) (m : X ⊗ X ⟶ X) (E : X ⊗ X ⟶ X ⊗ X) :
    𝟙_ C ⊗ 𝟙_ C ⟶ X ⊗ X :=
  (c ▷ 𝟙_ C) ≫ (α_ X X (𝟙_ C)).hom ≫
    (X ◁ ((X ◁ c) ≫ (α_ X X X).inv ≫ (E ▷ X) ≫ (α_ X X X).hom)) ≫ (α_ X X (X ⊗ X)).inv ≫
      (m ▷ (X ⊗ X)) ≫ (X ◁ m)

/-- **The pair of units side by side, without the unitor of the unit**: `(η ▷ 𝟙) (X ◁ η)`. -/
def sideUnits {X : C} (η : 𝟙_ C ⟶ X) : 𝟙_ C ⊗ 𝟙_ C ⟶ X ⊗ X := (η ▷ 𝟙_ C) ≫ (X ◁ η)

namespace PtRead

variable (K : PtRead C)

/-- **A map beside a word on the right, applied to a vector fixed by the cut of the pin past the word, reads at the
pin as the map read at the pin**: `Σ_(a', y) (X ◁ g)_(t₀)((a, y'), (a', y)) v(a', y) = Σ_y g_(t₀)(y', y) v(a, y)` when
`Σ_a' Q(a, a') v(a', y) = v(a, y)`. -/
theorem sum_whiskerLeft_fix {X Y Y' : C} (hX : K.wire X) {g : Y ⟶ Y'} (hg : K.act g)
    (hp : (K.pass X)ᴴ * K.pass X = 1) (t₀ : K.Pt) (v : K.ι X → K.ι Y → ℂ)
    (hv : ∀ a y, ∑ a', K.passCut X t₀ t₀ a a' * v a' y = v a y) (a : K.ι X) (y' : K.ι Y') :
    ∑ a', ∑ y, K.rd (X ◁ g) (t₀, K.pt X Y' a y') (t₀, K.pt X Y a' y) * v a' y =
      ∑ y, K.rd g (t₀, y') (t₀, y) * v a y := by
  let V : Matrix (K.ι X) (K.ι Y) ℂ := fun a' y => v a' y
  have hV : K.passCut X t₀ t₀ * V = V := by
    ext a₁ y₁
    rw [Matrix.mul_apply]
    exact hv a₁ y₁
  have hoff := K.pass_off_of_cutFix hp t₀ V hV
  simp only [K.rd_whiskerLeft hX hg, K.tens_pt]
  have e1 : ∀ a' y, ∑ z, ∑ s, ∑ s', star (K.pass X (z, s) (t₀, a)) * K.rd g (s, y') (s', y) *
      K.pass X (z, s') (t₀, a') = ∑ z, ∑ s, star (K.pass X (z, s) (t₀, a)) * K.rd g (s, y') (s, y) *
      K.pass X (z, s) (t₀, a') := fun a' y =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_eq_single s (fun s' _ h => by rw [K.rd_diag hg _ _ (Ne.symm h)]; ring) (by simp)
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ a', (∑ z, ∑ s, star (K.pass X (z, s) (t₀, a)) * K.rd g (s, y') (s, y) * K.pass X (z, s) (t₀, a')) *
        v a' y
      = ∑ z, ∑ s, star (K.pass X (z, s) (t₀, a)) * K.rd g (s, y') (s, y) *
          ∑ a', K.pass X (z, s) (t₀, a') * V a' y := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a' _ => by simp only [V]; ring
    _ = ∑ z, star (K.pass X (z, t₀) (t₀, a)) * K.rd g (t₀, y') (t₀, y) *
          ∑ a', K.pass X (z, t₀) (t₀, a') * V a' y :=
        Finset.sum_congr rfl fun z _ => Finset.sum_eq_single t₀
          (fun s _ hs => by rw [hoff z s hs y, mul_zero]) (by simp)
    _ = K.rd g (t₀, y') (t₀, y) * ∑ a', K.passCut X t₀ t₀ a a' * v a' y := by
        simp only [PtRead.passCut, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun z _ => by simp only [V]; ring
    _ = K.rd g (t₀, y') (t₀, y) * v a y := by rw [hv]

/-- **A map beside a word on the right after a map whose coordinate on the word is fixed by the cut**, read at the
pin: `(f (X ◁ g))_(t₀)((a, y'), w) = Σ_y g_(t₀)(y', y) f_(t₀)((a, y), w)`. -/
theorem rd_comp_whiskerLeft_fix {Z X Y Y' : C} (hX : K.wire X) {f : Z ⟶ X ⊗ Y} {g : Y ⟶ Y'} (hf : K.act f)
    (hg : K.act g) (hp : (K.pass X)ᴴ * K.pass X = 1) (t₀ : K.Pt)
    (hfix : ∀ a y w, ∑ a', K.passCut X t₀ t₀ a a' * K.rd f (t₀, K.pt X Y a' y) (t₀, w) =
      K.rd f (t₀, K.pt X Y a y) (t₀, w)) (a : K.ι X) (y' : K.ι Y') (w : K.ι Z) :
    K.rd (f ≫ (X ◁ g)) (t₀, K.pt X Y' a y') (t₀, w) =
      ∑ y, K.rd g (t₀, y') (t₀, y) * K.rd f (t₀, K.pt X Y a y) (t₀, w) := by
  rw [K.rd_comp_pt hf (K.act_whiskerLeft hX hg), K.sum_tens X Y]
  exact K.sum_whiskerLeft_fix hX hg hp t₀ (fun a' y => K.rd f (t₀, K.pt X Y a' y) (t₀, w))
    (fun a₁ y₁ => hfix a₁ y₁ w) a y'

/-- **A map beside a word on the left after a map**, read at a point: `(f (g ▷ Y))_s((x', y), w) =
Σ_x g_s(x', x) f_s((x, y), w)`. -/
theorem rd_comp_whiskerRight_pt {Z X X' Y : C} (hY : K.wire Y) {f : Z ⟶ X ⊗ Y} {g : X ⟶ X'} (hf : K.act f)
    (hg : K.act g) (s : K.Pt) (x' : K.ι X') (y : K.ι Y) (w : K.ι Z) :
    K.rd (f ≫ (g ▷ Y)) (s, K.pt X' Y x' y) (s, w) = ∑ x, K.rd g (s, x') (s, x) * K.rd f (s, K.pt X Y x y) (s, w) := by
  rw [K.rd_comp_pt hf (K.act_whiskerRight hY hg), K.sum_tens X Y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single y (fun y₁ _ hy => by
    rw [K.rd_whiskerRight hY hg]; simp [Ne.symm hy]) (by simp)]
  rw [K.rd_whiskerRight hY hg]
  simp

/-- The coordinate on `X'` is fixed by the cut after a map whose output is fixed by the cut, beside a word. -/
theorem fix_comp_whiskerRight {Z X X' Y : C} (hY : K.wire Y) {f : Z ⟶ X ⊗ Y} {g : X ⟶ X'} (hf : K.act f)
    (hg : K.act g) (t₀ : K.Pt)
    (hgfix : ∀ a x, ∑ a', K.passCut X' t₀ t₀ a a' * K.rd g (t₀, a') (t₀, x) = K.rd g (t₀, a) (t₀, x))
    (a : K.ι X') (y : K.ι Y) (w : K.ι Z) :
    ∑ a', K.passCut X' t₀ t₀ a a' * K.rd (f ≫ (g ▷ Y)) (t₀, K.pt X' Y a' y) (t₀, w) =
      K.rd (f ≫ (g ▷ Y)) (t₀, K.pt X' Y a y) (t₀, w) := by
  simp only [K.rd_comp_whiskerRight_pt hY hf hg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hgfix a x, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a' _ => by ring

/-- The associator after a map, read at a point: the regrouping of the coordinates. -/
theorem rd_comp_assoc_hom_pt {Z X Y W : C} (hX : K.wire X) (hY : K.wire Y) (hW : K.wire W)
    {f : Z ⟶ (X ⊗ Y) ⊗ W} (hf : K.act f) (s : K.Pt) (a : K.ι X) (b : K.ι Y) (c : K.ι W) (w : K.ι Z) :
    K.rd (f ≫ (α_ X Y W).hom) (s, K.pt X (Y ⊗ W) a (K.pt Y W b c)) (s, w) =
      K.rd f (s, K.pt (X ⊗ Y) W (K.pt X Y a b) c) (s, w) := by
  rw [K.rd_comp_pt hf (K.act_assoc_hom hX hY hW), K.sum_tens (X ⊗ Y) W]
  simp only [K.sum_tens X Y, K.rd_assoc_hom hX hY hW, K.tens_pt, ite_mul, one_mul, zero_mul, ite_and,
    ptSum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The inverse associator after a map, read at a point: the regrouping of the coordinates. -/
theorem rd_comp_assoc_inv_pt {Z X Y W : C} (hX : K.wire X) (hY : K.wire Y) (hW : K.wire W)
    {f : Z ⟶ X ⊗ (Y ⊗ W)} (hf : K.act f) (s : K.Pt) (a : K.ι X) (b : K.ι Y) (c : K.ι W) (w : K.ι Z) :
    K.rd (f ≫ (α_ X Y W).inv) (s, K.pt (X ⊗ Y) W (K.pt X Y a b) c) (s, w) =
      K.rd f (s, K.pt X (Y ⊗ W) a (K.pt Y W b c)) (s, w) := by
  rw [K.rd_comp_pt hf (K.act_assoc_inv hX hY hW), K.sum_tens X (Y ⊗ W)]
  simp only [K.sum_tens Y W, K.rd_assoc_inv hX hY hW, K.tens_pt, ite_mul, one_mul, zero_mul, ite_and,
    ptSum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]


/-- The map beside the unit on the left, read at a point against the coordinates of the unit. -/
theorem rd_whiskerRight_unit {Z X : C} (h1 : K.wire (𝟙_ C)) {f : Z ⟶ X} (hf : K.act f) (s : K.Pt) (x : K.ι X)
    (o' : K.ι (𝟙_ C)) (z : K.ι Z) (o : K.ι (𝟙_ C)) :
    K.rd (f ▷ 𝟙_ C) (s, K.pt X (𝟙_ C) x o') (s, K.pt Z (𝟙_ C) z o) = K.rd f (s, x) (s, z) * if o' = o then 1 else 0 := by
  rw [K.rd_whiskerRight h1 hf]
  simp

variable {X : C} (hX : K.wire X) (h1 : K.wire (𝟙_ C)) (hp : (K.pass X)ᴴ * K.pass X = 1) (t₀ : K.Pt)
  (o : K.ι (𝟙_ C)) (ho : ∀ o' : K.ι (𝟙_ C), o' = o)

include ho in
/-- A sum over the indices of the unit is the value at its single index. -/
theorem sum_unit_coord (F : K.ι (𝟙_ C) → ℂ) : ∑ o', F o' = F o :=
  Finset.sum_eq_single o (fun o' _ h => absurd (ho o') h) (by simp)

include hX h1 hp ho in
/-- **The pair of units side by side read at the pin**: `η(g) η(h)` when the reading of `η` at `t₀` is fixed by the
cut. -/
theorem rd_sideUnits {η : 𝟙_ C ⟶ X} (hη : K.act η)
    (hηfix : ∀ a, ∑ a', K.passCut X t₀ t₀ a a' * K.rd η (t₀, a') (t₀, o) = K.rd η (t₀, a) (t₀, o))
    (g h : K.ι X) :
    K.rd (sideUnits η) (t₀, K.pt X X g h) (t₀, K.pt (𝟙_ C) (𝟙_ C) o o) =
      K.rd η (t₀, h) (t₀, o) * K.rd η (t₀, g) (t₀, o) := by
  have hf : K.act (η ▷ 𝟙_ C) := K.act_whiskerRight h1 hη
  have hfix : ∀ a y w, ∑ a', K.passCut X t₀ t₀ a a' * K.rd (η ▷ 𝟙_ C) (t₀, K.pt X (𝟙_ C) a' y) (t₀, w) =
      K.rd (η ▷ 𝟙_ C) (t₀, K.pt X (𝟙_ C) a y) (t₀, w) := by
    intro a y w
    obtain ⟨⟨o₁, o₂⟩, rfl⟩ : ∃ p, K.pt (𝟙_ C) (𝟙_ C) p.1 p.2 = w := ⟨K.tens _ _ w, by simp [PtRead.pt]⟩
    rw [ho o₁, ho o₂]
    simp only [K.rd_whiskerRight_unit h1 hη]
    rw [← hηfix a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a' _ => by ring
  rw [sideUnits, K.rd_comp_whiskerLeft_fix hX hf hη hp t₀ hfix, K.sum_unit_coord o ho,
    K.rd_whiskerRight_unit h1 hη]
  simp

variable {c : 𝟙_ C ⟶ X ⊗ X} {m : X ⊗ X ⟶ X} {E : X ⊗ X ⟶ X ⊗ X} (hc : K.act c) (hm : K.act m) (hE : K.act E)
  (hc₁ : ∀ a b, ∑ a', K.passCut X t₀ t₀ a a' * K.rd c (t₀, K.pt X X a' b) (t₀, o) = K.rd c (t₀, K.pt X X a b) (t₀, o))
  (hc₂ : ∀ a b, ∑ b', K.passCut X t₀ t₀ b b' * K.rd c (t₀, K.pt X X a b') (t₀, o) = K.rd c (t₀, K.pt X X a b) (t₀, o))
  (hmf : ∀ g p, ∑ g', K.passCut X t₀ t₀ g g' * K.rd m (t₀, g') (t₀, p) = K.rd m (t₀, g) (t₀, p))

include hX hc hE in
/-- The middle of the partial trace read at a point: `E` on the inner two legs. -/
theorem rd_sideCupsMid (s : K.Pt) (x₁ x₂ v₂ a x₂' u₂ : K.ι X) :
    K.rd ((α_ X X X).inv ≫ (E ▷ X) ≫ (α_ X X X).hom) (s, K.pt X (X ⊗ X) x₁ (K.pt X X x₂ v₂))
        (s, K.pt X (X ⊗ X) a (K.pt X X x₂' u₂)) =
      K.rd E (s, K.pt X X x₁ x₂) (s, K.pt X X a x₂') * if v₂ = u₂ then 1 else 0 := by
  have ha := K.act_assoc_inv hX hX hX
  have hEX := K.act_whiskerRight hX hE
  rw [← Category.assoc, K.rd_comp_assoc_hom_pt hX hX hX (K.act_comp ha hEX),
    K.rd_comp_whiskerRight_pt hX ha hE, K.sum_tens X X]
  simp only [K.rd_assoc_inv hX hX hX, K.tens_pt, mul_ite, mul_one, mul_zero, ite_and]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hv : v₂ = u₂ <;> simp [hv]

include hX h1 hp ho hc hE hc₁ hc₂ in
/-- The two cups and the middle read at the pin: `(S₂)_(t₀)((u₁, x₁, x₂, v₂)) = Σ_(a, x₂') E(x₁ x₂ | a x₂')
c(x₂', v₂) c(u₁, a)`. -/
theorem rd_sideCupsTwo (u₁ x₁ x₂ v₂ : K.ι X) :
    K.rd (((c ▷ 𝟙_ C) ≫ (α_ X X (𝟙_ C)).hom) ≫
        (X ◁ ((X ◁ c) ≫ (α_ X X X).inv ≫ (E ▷ X) ≫ (α_ X X X).hom)))
        (t₀, K.pt X (X ⊗ (X ⊗ X)) u₁ (K.pt X (X ⊗ X) x₁ (K.pt X X x₂ v₂))) (t₀, K.pt (𝟙_ C) (𝟙_ C) o o) =
      ∑ a, ∑ x₂', K.rd E (t₀, K.pt X X x₁ x₂) (t₀, K.pt X X a x₂') * K.rd c (t₀, K.pt X X x₂' v₂) (t₀, o) *
        K.rd c (t₀, K.pt X X u₁ a) (t₀, o) := by
  have hcr := K.act_whiskerRight h1 hc
  have ha1 := K.act_assoc_hom hX hX h1
  have hS1 := K.act_comp hcr ha1
  have hT : K.act ((α_ X X X).inv ≫ (E ▷ X) ≫ (α_ X X X).hom) :=
    K.act_comp (K.act_assoc_inv hX hX hX) (K.act_comp (K.act_whiskerRight hX hE) (K.act_assoc_hom hX hX hX))
  have hXc := K.act_whiskerLeft hX hc
  have hin := K.act_comp hXc hT
  -- the first cup, regrouped
  have r1 : ∀ a b o', K.rd ((c ▷ 𝟙_ C) ≫ (α_ X X (𝟙_ C)).hom) (t₀, K.pt X (X ⊗ 𝟙_ C) a (K.pt X (𝟙_ C) b o'))
      (t₀, K.pt (𝟙_ C) (𝟙_ C) o o) = K.rd c (t₀, K.pt X X a b) (t₀, o) := by
    intro a b o'
    rw [K.rd_comp_assoc_hom_pt hX hX h1 hcr, K.rd_whiskerRight_unit h1 hc, ho o']
    simp
  have hfix1 : ∀ a y w, ∑ a', K.passCut X t₀ t₀ a a' *
      K.rd ((c ▷ 𝟙_ C) ≫ (α_ X X (𝟙_ C)).hom) (t₀, K.pt X (X ⊗ 𝟙_ C) a' y) (t₀, w) =
      K.rd ((c ▷ 𝟙_ C) ≫ (α_ X X (𝟙_ C)).hom) (t₀, K.pt X (X ⊗ 𝟙_ C) a y) (t₀, w) := by
    intro a y w
    obtain ⟨⟨b, o'⟩, rfl⟩ : ∃ p, K.pt X (𝟙_ C) p.1 p.2 = y := ⟨K.tens _ _ y, by simp [PtRead.pt]⟩
    obtain ⟨⟨o₁, o₂⟩, rfl⟩ : ∃ p, K.pt (𝟙_ C) (𝟙_ C) p.1 p.2 = w := ⟨K.tens _ _ w, by simp [PtRead.pt]⟩
    rw [ho o₁, ho o₂]
    simp only [r1]
    exact hc₁ a b
  rw [K.rd_comp_whiskerLeft_fix hX hS1 hin hp t₀ hfix1, K.sum_tens X (𝟙_ C)]
  simp only [r1]
  -- the second cup beside the first leg
  have e2 : ∀ (y' : K.ι (X ⊗ (X ⊗ X))) (a' : K.ι X) (o' : K.ι (𝟙_ C)),
      K.rd ((X ◁ c) ≫ (α_ X X X).inv ≫ (E ▷ X) ≫ (α_ X X X).hom) (t₀, y') (t₀, K.pt X (𝟙_ C) a' o') =
      ∑ a, ∑ y₂, K.rd ((α_ X X X).inv ≫ (E ▷ X) ≫ (α_ X X X).hom) (t₀, y') (t₀, K.pt X (X ⊗ X) a y₂) *
        K.rd (X ◁ c) (t₀, K.pt X (X ⊗ X) a y₂) (t₀, K.pt X (𝟙_ C) a' o') := by
    intro y' a' o'
    rw [K.rd_comp_pt hXc hT, K.sum_tens X (X ⊗ X)]
  simp only [e2, K.sum_unit_coord o ho]
  have e3 : ∀ (y' : K.ι (X ⊗ (X ⊗ X))), ∑ a', (∑ a, ∑ y₂,
      K.rd ((α_ X X X).inv ≫ (E ▷ X) ≫ (α_ X X X).hom) (t₀, y') (t₀, K.pt X (X ⊗ X) a y₂) *
        K.rd (X ◁ c) (t₀, K.pt X (X ⊗ X) a y₂) (t₀, K.pt X (𝟙_ C) a' o)) * K.rd c (t₀, K.pt X X u₁ a') (t₀, o) =
      ∑ a, ∑ y₂, K.rd ((α_ X X X).inv ≫ (E ▷ X) ≫ (α_ X X X).hom) (t₀, y') (t₀, K.pt X (X ⊗ X) a y₂) *
        (K.rd c (t₀, y₂) (t₀, o) * K.rd c (t₀, K.pt X X u₁ a) (t₀, o)) := by
    intro y'
    have hw := fun a y₂ => K.sum_whiskerLeft_fix hX hc hp t₀ (fun a' o' => K.rd c (t₀, K.pt X X u₁ a') (t₀, o))
      (fun a₁ _ => hc₂ u₁ a₁) a y₂
    simp only [K.sum_unit_coord o ho] at hw
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [← hw a y₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ => by ring
  rw [e3, Finset.sum_congr rfl fun a _ => K.sum_tens X X _]
  simp only [K.rd_sideCupsMid hX hc hE, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x₂' _ => by ring

include hX h1 hp ho hc hm hE hc₁ hc₂ hmf in
/-- **The partial trace of `E` through two cups side by side, read at the pin, is the planar contraction of the
readings at the pin** (Lemma 15.17), when both legs of the cup and the output of the product are fixed by the cut of
the pin past `X` and the points pass `X` isometrically. -/
theorem rd_sideCupsBody (g h : K.ι X) :
    K.rd (sideCupsBody c m E) (t₀, K.pt X X g h) (t₀, K.pt (𝟙_ C) (𝟙_ C) o o) =
      ∑ x₂, ∑ v₂, ∑ u₁, ∑ x₁, ∑ a, ∑ x₂', K.rd m (t₀, h) (t₀, K.pt X X x₂ v₂) *
        (K.rd m (t₀, g) (t₀, K.pt X X u₁ x₁) * (K.rd E (t₀, K.pt X X x₁ x₂) (t₀, K.pt X X a x₂') *
          K.rd c (t₀, K.pt X X x₂' v₂) (t₀, o) * K.rd c (t₀, K.pt X X u₁ a) (t₀, o))) := by
  have hXX := K.wire_tensor hX hX
  have hcr := K.act_whiskerRight h1 hc
  have ha1 := K.act_assoc_hom hX hX h1
  have hT : K.act ((α_ X X X).inv ≫ (E ▷ X) ≫ (α_ X X X).hom) :=
    K.act_comp (K.act_assoc_inv hX hX hX) (K.act_comp (K.act_whiskerRight hX hE) (K.act_assoc_hom hX hX hX))
  have hin := K.act_comp (K.act_whiskerLeft hX hc) hT
  have hS2 := K.act_comp (K.act_comp hcr ha1) (K.act_whiskerLeft hX hin)
  have hS3 := K.act_comp hS2 (K.act_assoc_inv hX hX hXX)
  have hS4 := K.act_comp hS3 (K.act_whiskerRight hXX hm)
  have hb : sideCupsBody c m E = (((((c ▷ 𝟙_ C) ≫ (α_ X X (𝟙_ C)).hom) ≫
      (X ◁ ((X ◁ c) ≫ (α_ X X X).inv ≫ (E ▷ X) ≫ (α_ X X X).hom))) ≫ (α_ X X (X ⊗ X)).inv) ≫
        (m ▷ (X ⊗ X))) ≫ (X ◁ m) := by
    simp only [sideCupsBody, Category.assoc]
  have hfix4 := K.fix_comp_whiskerRight hXX hS3 hm t₀ hmf
  rw [hb, K.rd_comp_whiskerLeft_fix hX hS4 hm hp t₀ hfix4, K.sum_tens X X]
  refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun v₂ _ => ?_
  rw [K.rd_comp_whiskerRight_pt hXX hS3 hm, K.sum_tens X X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [K.rd_comp_assoc_inv_pt hX hX hXX hS2, K.rd_sideCupsTwo hX h1 hp t₀ o ho hc hE hc₁ hc₂, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

end PtRead

end SymPlGH.Evaluation.Odd.Chains
