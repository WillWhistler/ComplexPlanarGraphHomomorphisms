module

public import SymPlGH.Evaluation.Odd.Structure.WholeLiftCorner

/-!
# Cables of passages and passages of two blocks

Lemma 15.17 (the passages of a word through a word, by cabling), Lemma 15.16 (the
passages of the whole lifts: the block `b` passes first, then the block `a`).

For passages of an object `H` through `A` and through `B`:

* `cab f F`: the passage of `H` through `A ⊗ B`, through `A` first; `cab_unit` (the passage through the unit is a
  projection), `cab_assoc`, the restrictions `whiskerRight_cab`, `cab_whiskerLeft`, the adjoint `adjoint_cab`, and the
  unitarity `cab_unitary`, `cab_unitary'`;
* `twoCable F G`: the passage of `X ⊗ Y` through `W`, the passage `F` of `Y` first, then the passage `G` of `X`;
  `twoCable_unit`, the interchange `twoCable_cab` (the two-block passage through `A ⊗ B` is the cable of the two-block
  passages), and the naturality `twoCable_natural`;
* maps beside cables and two-block passages enter or leave their passages (`whiskerLeft_tensorHom_cab`,
  `cab_tensorHom_whiskerRight`, `whiskerRight_twoCable`, `whiskerLeft_twoCable`), compressions by commuting projections
  are absorbed (`cab_compress_left`, `cab_compress_right`, `twoCable_compress`), a product natural for two passages is
  natural for their cable and a unit flipped by both is flipped by it (`whiskerRight_cab_mul`, `whiskerRight_cab_unit`),
  and cuts by a central projection of the unit leave cables (`cab_cutBy`, `twoCable_cutBy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### The cable of two passages -/

section Cable

variable {H A B B' : C}

/-- **The cable of two passages**: `H` passes `A`, then `B`. -/
def cab (f : H ⊗ A ⟶ A ⊗ H) (F : H ⊗ B ⟶ B ⊗ H) : H ⊗ (A ⊗ B) ⟶ (A ⊗ B) ⊗ H :=
  (α_ H A B).inv ≫ (f ▷ B) ≫ (α_ A H B).hom ≫ (A ◁ F) ≫ (α_ A B H).inv

/-- The cable with the unit passage on the first factor. -/
theorem cab_unit (E : H ⟶ H) (F : H ⊗ B ⟶ B ⊗ H) :
    cab ((ρ_ H).hom ≫ E ≫ (λ_ H).inv) F = (H ◁ (λ_ B).hom) ≫ (E ▷ B) ≫ F ≫ ((λ_ B).inv ▷ H) := by
  unfold cab
  monoidal

/-- Cables are associative up to associators. -/
theorem cab_assoc (f : H ⊗ A ⟶ A ⊗ H) (F : H ⊗ B ⟶ B ⊗ H) (G : H ⊗ B' ⟶ B' ⊗ H) :
    cab f (cab F G) = (H ◁ (α_ A B B').inv) ≫ cab (cab f F) G ≫ ((α_ A B B').hom ▷ H) := by
  unfold cab
  monoidal

/-- An endomorphism of `H` before a cable enters the first passage. -/
theorem whiskerRight_cab (E : H ⟶ H) (f : H ⊗ A ⟶ A ⊗ H) (F : H ⊗ B ⟶ B ⊗ H) :
    (E ▷ (A ⊗ B)) ≫ cab f F = cab ((E ▷ A) ≫ f) F := by
  unfold cab
  monoidal

/-- An endomorphism of `H` after a cable enters the second passage. -/
theorem cab_whiskerLeft (E : H ⟶ H) (f : H ⊗ A ⟶ A ⊗ H) (F : H ⊗ B ⟶ B ⊗ H) :
    cab f F ≫ ((A ⊗ B) ◁ E) = cab f (F ≫ (B ◁ E)) := by
  unfold cab
  monoidal

end Cable

/-! ### Adjoints and unitarity of cables -/

section Dagger

variable [Preadditive C] [Linear ℂ C] {D : MonoidalDagger C} {H A B : C}

/-- The adjoint of the inverse associator is the associator. -/
theorem adjoint_associator_inv' (X Y Z : C) : D.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← D.adjoint_associator, D.adjoint_adjoint]

/-- The adjoint of a cable is the associator, the adjoint of `F` on the second factor, the inverse
    associator, the adjoint of `f` on the first factor, and the associator. -/
theorem adjoint_cab (f : H ⊗ A ⟶ A ⊗ H) (F : H ⊗ B ⟶ B ⊗ H) :
    D.adjoint (cab f F) = (α_ A B H).hom ≫ (A ◁ D.adjoint F) ≫ (α_ A H B).inv ≫ (D.adjoint f ▷ B) ≫
      (α_ H A B).hom := by
  unfold cab
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, D.adjoint_associator,
    adjoint_associator_inv', Category.assoc]

/-- The cable of partial isometries with source `e` is a partial isometry with source `e`. -/
theorem cab_unitary {e : H ⟶ H} {f : H ⊗ A ⟶ A ⊗ H} {F : H ⊗ B ⟶ B ⊗ H}
    (hf : f ≫ D.adjoint f = e ▷ A) (hf' : D.adjoint f ≫ f = A ◁ e) (hfs : (e ▷ A) ≫ f = f)
    (hF : F ≫ D.adjoint F = e ▷ B) : cab f F ≫ D.adjoint (cab f F) = e ▷ (A ⊗ B) := by
  have hfe : f ≫ (A ◁ e) = f := by rw [← hf', ← Category.assoc, hf, hfs]
  rw [adjoint_cab]
  unfold cab
  have h1 : (α_ A H B).hom ≫ (A ◁ F) ≫ (α_ A B H).inv ≫ (α_ A B H).hom ≫ (A ◁ D.adjoint F) ≫ (α_ A H B).inv =
      ((A ◁ e) ▷ B) := by
    rw [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hF]
    monoidal
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hfe,
    hf]
  monoidal

/-- The cable of partial isometries with range `e` is a partial isometry with range `e`. -/
theorem cab_unitary' {e : H ⟶ H} {f : H ⊗ A ⟶ A ⊗ H} {F : H ⊗ B ⟶ B ⊗ H}
    (hf' : D.adjoint f ≫ f = A ◁ e) (hF' : D.adjoint F ≫ F = B ◁ e) (hFs : (e ▷ B) ≫ F = F) :
    D.adjoint (cab f F) ≫ cab f F = (A ⊗ B) ◁ e := by
  rw [adjoint_cab]
  unfold cab
  have h1 : (α_ A H B).inv ≫ (D.adjoint f ▷ B) ≫ (α_ H A B).hom ≫ (α_ H A B).inv ≫ (f ▷ B) ≫ (α_ A H B).hom =
      A ◁ (e ▷ B) := by
    rw [Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hf']
    monoidal
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, hFs, hF']
  monoidal

end Dagger

/-! ### Passages of two blocks -/

section Two

variable {X Y W A B : C}

/-- **The passage of two blocks**: the passage `F` of `Y` first, then the passage `G` of `X`. -/
def twoCable (F : Y ⊗ W ⟶ W ⊗ Y) (G : X ⊗ W ⟶ W ⊗ X) : (X ⊗ Y) ⊗ W ⟶ W ⊗ (X ⊗ Y) :=
  (α_ X Y W).hom ≫ (X ◁ F) ≫ (α_ X W Y).inv ≫ (G ▷ Y) ≫ (α_ W X Y).hom

/-- The two-cable of unit passages is the tensor of the endomorphisms. -/
theorem twoCable_unit (EY : Y ⟶ Y) (EX : X ⟶ X) :
    twoCable ((ρ_ Y).hom ≫ EY ≫ (λ_ Y).inv) ((ρ_ X).hom ≫ EX ≫ (λ_ X).inv) =
      (ρ_ (X ⊗ Y)).hom ≫ (EX ⊗ₘ EY) ≫ (λ_ (X ⊗ Y)).inv := by
  unfold twoCable
  rw [MonoidalCategory.tensorHom_def']
  monoidal

/-- **The interchange of cables and two-block passages**: the two-block passage through `A ⊗ B` is the cable of the
two-block passages through `A` and through `B`. -/
theorem twoCable_cab (qb : Y ⊗ A ⟶ A ⊗ Y) (Fb : Y ⊗ B ⟶ B ⊗ Y) (qa : X ⊗ A ⟶ A ⊗ X) (Fa : X ⊗ B ⟶ B ⊗ X) :
    twoCable (cab qb Fb) (cab qa Fa) = cab (twoCable qb qa) (twoCable Fb Fa) := by
  unfold twoCable cab
  calc _ = 𝟙 _ ⊗≫ ((X ◁ qb) ▷ B) ⊗≫ (((X ⊗ A) ◁ Fb) ≫ (qa ▷ (B ⊗ Y))) ⊗≫ (A ◁ (Fa ▷ Y)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ◁ qb) ▷ B) ⊗≫ ((qa ▷ (Y ⊗ B)) ≫ ((A ⊗ X) ◁ Fb)) ⊗≫ (A ◁ (Fa ▷ Y)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-- **The two-block passage is natural for a map of the passed object** natural for both passages. -/
theorem twoCable_natural {W' : C} {F : Y ⊗ W ⟶ W ⊗ Y} {G : X ⊗ W ⟶ W ⊗ X} {F' : Y ⊗ W' ⟶ W' ⊗ Y}
    {G' : X ⊗ W' ⟶ W' ⊗ X} (g : W ⟶ W') (hF : (Y ◁ g) ≫ F' = F ≫ (g ▷ Y)) (hG : (X ◁ g) ≫ G' = G ≫ (g ▷ X)) :
    ((X ⊗ Y) ◁ g) ≫ twoCable F' G' = twoCable F G ≫ (g ▷ (X ⊗ Y)) := by
  unfold twoCable
  calc ((X ⊗ Y) ◁ g) ≫ (α_ X Y W').hom ≫ (X ◁ F') ≫ (α_ X W' Y).inv ≫ (G' ▷ Y) ≫ (α_ W' X Y).hom =
        (α_ X Y W).hom ≫ (X ◁ ((Y ◁ g) ≫ F')) ≫ (α_ X W' Y).inv ≫ (G' ▷ Y) ≫ (α_ W' X Y).hom := by
          monoidal
    _ = (α_ X Y W).hom ≫ (X ◁ F) ≫ (α_ X W Y).inv ≫ (((X ◁ g) ≫ G') ▷ Y) ≫ (α_ W' X Y).hom := by
          rw [hF]
          monoidal
    _ = _ := by
          rw [hG]
          monoidal

end Two

/-! ### Maps beside cables and two-block passages -/

section Beside

variable {H A B X Y W : C}

/-- Maps of the passed objects before a cable enter its two passages. -/
theorem whiskerLeft_tensorHom_cab (p : A ⟶ A) (p' : B ⟶ B) (f : H ⊗ A ⟶ A ⊗ H) (F : H ⊗ B ⟶ B ⊗ H) :
    (H ◁ (p ⊗ₘ p')) ≫ cab f F = cab ((H ◁ p) ≫ f) ((H ◁ p') ≫ F) := by
  unfold cab
  rw [MonoidalCategory.tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ ((H ◁ p) ▷ B) ⊗≫ (((H ⊗ A) ◁ p') ≫ (f ▷ B)) ⊗≫ (A ◁ F) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((H ◁ p) ▷ B) ⊗≫ ((f ▷ B) ≫ ((A ⊗ H) ◁ p')) ⊗≫ (A ◁ F) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- Maps of the passed objects after a cable leave its two passages. -/
theorem cab_tensorHom_whiskerRight (g : A ⟶ A) (g' : B ⟶ B) (f : H ⊗ A ⟶ A ⊗ H) (F : H ⊗ B ⟶ B ⊗ H) :
    cab f F ≫ ((g ⊗ₘ g') ▷ H) = cab (f ≫ (g ▷ H)) (F ≫ (g' ▷ H)) := by
  symm
  unfold cab
  calc _ = 𝟙 _ ⊗≫ (f ▷ B) ⊗≫ ((g ▷ (H ⊗ B)) ≫ (A ◁ F)) ⊗≫ (A ◁ (g' ▷ H)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ B) ⊗≫ ((A ◁ F) ≫ (g ▷ (B ⊗ H))) ⊗≫ (A ◁ (g' ▷ H)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def]
        monoidal

/-- A map of the passing object between the two passages of a cable. -/
theorem cab_comp_whiskerLeft (E : H ⟶ H) (f : H ⊗ A ⟶ A ⊗ H) (F : H ⊗ B ⟶ B ⊗ H) :
    cab (f ≫ (A ◁ E)) F = cab f ((E ▷ B) ≫ F) := by
  unfold cab
  monoidal

/-- Maps of the two blocks before a two-block passage enter its two passages. -/
theorem whiskerRight_twoCable (EX : X ⟶ X) (EY : Y ⟶ Y) (F : Y ⊗ W ⟶ W ⊗ Y) (G : X ⊗ W ⟶ W ⊗ X) :
    ((EX ⊗ₘ EY) ▷ W) ≫ twoCable F G = twoCable ((EY ▷ W) ≫ F) ((EX ▷ W) ≫ G) := by
  unfold twoCable
  rw [MonoidalCategory.tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ ((EX ▷ (Y ⊗ W)) ≫ (X ◁ ((EY ▷ W) ≫ F))) ⊗≫ (G ▷ Y) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((X ◁ ((EY ▷ W) ≫ F)) ≫ (EX ▷ (W ⊗ Y))) ⊗≫ (G ▷ Y) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- A map of the passed object before a two-block passage enters the first passage. -/
theorem whiskerLeft_twoCable (g : W ⟶ W) (F : Y ⊗ W ⟶ W ⊗ Y) (G : X ⊗ W ⟶ W ⊗ X) :
    ((X ⊗ Y) ◁ g) ≫ twoCable F G = twoCable ((Y ◁ g) ≫ F) G := by
  unfold twoCable
  monoidal

/-- A map of the passed object between the two passages of a two-block passage. -/
theorem twoCable_comp_whiskerRight (g : W ⟶ W) (F : Y ⊗ W ⟶ W ⊗ Y) (G : X ⊗ W ⟶ W ⊗ X) :
    twoCable (F ≫ (g ▷ Y)) G = twoCable F ((X ◁ g) ≫ G) := by
  unfold twoCable
  monoidal

/-- A map of the passed object after a two-block passage enters the second passage. -/
theorem twoCable_comp_whiskerRight_out (g : W ⟶ W) (F : Y ⊗ W ⟶ W ⊗ Y) (G : X ⊗ W ⟶ W ⊗ X) :
    twoCable F G ≫ (g ▷ (X ⊗ Y)) = twoCable F (G ≫ (g ▷ X)) := by
  unfold twoCable
  monoidal

end Beside

/-! ### Compressed passages of two blocks -/

section Compress

variable {H A B X Y : C}

/-- **The compressions of the two passages of a cable are absorbed** by the compression of its source, for passages
commuting with the projection of the passing object. -/
theorem cab_compress_left {q : H ⟶ H} {p : A ⟶ A} {p' : B ⟶ B} (hq : q ≫ q = q) (hp : p ≫ p = p)
    (hp' : p' ≫ p' = p') {f : H ⊗ A ⟶ A ⊗ H} (F : H ⊗ B ⟶ B ⊗ H) (hfq : (q ▷ A) ≫ f = f ≫ (A ◁ q)) :
    (q ⊗ₘ (p ⊗ₘ p')) ≫ cab ((q ⊗ₘ p) ≫ f) ((q ⊗ₘ p') ≫ F) = (q ⊗ₘ (p ⊗ₘ p')) ≫ cab f F := by
  have stepA : ∀ (f' : H ⊗ A ⟶ A ⊗ H) (F' : H ⊗ B ⟶ B ⊗ H),
      (q ⊗ₘ (p ⊗ₘ p')) ≫ cab f' F' = cab ((q ⊗ₘ p) ≫ f') ((H ◁ p') ≫ F') := by
    intro f' F'
    rw [MonoidalCategory.tensorHom_def q (p ⊗ₘ p'), Category.assoc, whiskerLeft_tensorHom_cab, whiskerRight_cab,
      MonoidalCategory.tensorHom_def q p, Category.assoc]
  have hqp : (q ⊗ₘ p) ≫ (q ⊗ₘ p) = q ⊗ₘ p := by rw [MonoidalCategory.tensorHom_comp_tensorHom, hq, hp]
  have hp'q : (H ◁ p') ≫ (q ⊗ₘ p') = q ⊗ₘ p' := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hp']
  have hfe : ((q ⊗ₘ p) ≫ f) ≫ (A ◁ q) = (q ⊗ₘ p) ≫ f := by
    rw [MonoidalCategory.tensorHom_def']
    simp only [Category.assoc]
    rw [← hfq, ← MonoidalCategory.comp_whiskerRight_assoc, hq]
  rw [stepA, stepA, reassoc_of% hqp, reassoc_of% hp'q]
  conv_rhs => rw [← hfe, cab_comp_whiskerLeft, ← Category.assoc (q ▷ B), ← MonoidalCategory.tensorHom_def]

/-- **The output of a compressed cable is compressed** on the passed objects, for passages commuting with the
projections of the passed objects. -/
theorem cab_compress_right {q : H ⟶ H} {p : A ⟶ A} {p' : B ⟶ B} (hp : p ≫ p = p) (hp' : p' ≫ p' = p')
    {f : H ⊗ A ⟶ A ⊗ H} {F : H ⊗ B ⟶ B ⊗ H} (hfp : (H ◁ p) ≫ f = f ≫ (p ▷ H))
    (hFp : (H ◁ p') ≫ F = F ≫ (p' ▷ H)) :
    cab ((q ⊗ₘ p) ≫ f) ((q ⊗ₘ p') ≫ F) ≫ ((p ⊗ₘ p') ▷ H) = cab ((q ⊗ₘ p) ≫ f) ((q ⊗ₘ p') ≫ F) := by
  have key : ∀ (Z : C) (r : Z ⟶ Z) (g : H ⊗ Z ⟶ Z ⊗ H), r ≫ r = r → (H ◁ r) ≫ g = g ≫ (r ▷ H) →
      ((q ⊗ₘ r) ≫ g) ≫ (r ▷ H) = (q ⊗ₘ r) ≫ g := by
    intro Z r g hr hg
    rw [Category.assoc, ← hg, ← Category.assoc, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hr]
  rw [cab_tensorHom_whiskerRight, key _ _ _ hp hfp, key _ _ _ hp' hFp]

/-- **The compressions of the four block passages of a two-block passage through a cable are absorbed** by the
compression of its source, for passages commuting with the projections of the passing blocks and, for the first block,
with the projections of the passed objects. -/
theorem twoCable_compress {qX : X ⟶ X} {qY : Y ⟶ Y} {pA : A ⟶ A} {pB : B ⟶ B} (hqX : qX ≫ qX = qX)
    (hqY : qY ≫ qY = qY) (hpA : pA ≫ pA = pA) (hpB : pB ≫ pB = pB) {fYA : Y ⊗ A ⟶ A ⊗ Y} {fYB : Y ⊗ B ⟶ B ⊗ Y}
    {fXA : X ⊗ A ⟶ A ⊗ X} (fXB : X ⊗ B ⟶ B ⊗ X) (hYq : (qY ▷ A) ≫ fYA = fYA ≫ (A ◁ qY))
    (hXq : (qX ▷ A) ≫ fXA = fXA ≫ (A ◁ qX)) (hYA : (Y ◁ pA) ≫ fYA = fYA ≫ (pA ▷ Y))
    (hYB : (Y ◁ pB) ≫ fYB = fYB ≫ (pB ▷ Y)) :
    ((qX ⊗ₘ qY) ⊗ₘ (pA ⊗ₘ pB)) ≫ twoCable (cab ((qY ⊗ₘ pA) ≫ fYA) ((qY ⊗ₘ pB) ≫ fYB))
        (cab ((qX ⊗ₘ pA) ≫ fXA) ((qX ⊗ₘ pB) ≫ fXB)) =
      ((qX ⊗ₘ qY) ⊗ₘ (pA ⊗ₘ pB)) ≫ twoCable (cab fYA fYB) (cab fXA fXB) := by
  have hP : (pA ⊗ₘ pB) ≫ (pA ⊗ₘ pB) = pA ⊗ₘ pB := by rw [MonoidalCategory.tensorHom_comp_tensorHom, hpA, hpB]
  have split : ∀ (F : Y ⊗ (A ⊗ B) ⟶ (A ⊗ B) ⊗ Y) (G : X ⊗ (A ⊗ B) ⟶ (A ⊗ B) ⊗ X),
      ((qX ⊗ₘ qY) ⊗ₘ (pA ⊗ₘ pB)) ≫ twoCable F G = twoCable ((qY ⊗ₘ (pA ⊗ₘ pB)) ≫ F) ((qX ▷ (A ⊗ B)) ≫ G) := by
    intro F G
    rw [MonoidalCategory.tensorHom_def (qX ⊗ₘ qY), Category.assoc, whiskerLeft_twoCable, whiskerRight_twoCable,
      ← Category.assoc, ← MonoidalCategory.tensorHom_def]
  have joinX : ∀ (G : X ⊗ (A ⊗ B) ⟶ (A ⊗ B) ⊗ X),
      (X ◁ (pA ⊗ₘ pB)) ≫ (qX ▷ (A ⊗ B)) ≫ G = (qX ⊗ₘ (pA ⊗ₘ pB)) ≫ G := by
    intro G
    rw [← Category.assoc, ← MonoidalCategory.tensorHom_def']
  have outL := cab_compress_right (q := qY) hpA hpB hYA hYB
  have stY := cab_compress_left hqY hpA hpB (p := pA) (p' := pB) fYB hYq
  have stX := cab_compress_left hqX hpA hpB (p := pA) (p' := pB) fXB hXq
  have outR : (qY ⊗ₘ (pA ⊗ₘ pB)) ≫ cab fYA fYB ≫ ((pA ⊗ₘ pB) ▷ Y) = (qY ⊗ₘ (pA ⊗ₘ pB)) ≫ cab fYA fYB := by
    rw [← Category.assoc, ← stY, Category.assoc, outL, stY]
  rw [split, split, ← outL, ← Category.assoc ((qY ⊗ₘ (pA ⊗ₘ pB))) _ ((pA ⊗ₘ pB) ▷ Y),
    twoCable_comp_whiskerRight, joinX, stY, stX]
  conv_rhs => rw [← outR, ← Category.assoc ((qY ⊗ₘ (pA ⊗ₘ pB))) _ ((pA ⊗ₘ pB) ▷ Y), twoCable_comp_whiskerRight,
    joinX]

end Compress

/-! ### Products and units passing cables -/

section Products

variable {H A B : C}

/-- **A product natural for two passages is natural for their cable.** -/
theorem whiskerRight_cab_mul {M : H ⊗ H ⟶ H} {f : H ⊗ A ⟶ A ⊗ H} {F : H ⊗ B ⟶ B ⊗ H}
    (hf : (M ▷ A) ≫ f = twoCable f f ≫ (A ◁ M)) (hF : (M ▷ B) ≫ F = twoCable F F ≫ (B ◁ M)) :
    (M ▷ (A ⊗ B)) ≫ cab f F = twoCable (cab f F) (cab f F) ≫ ((A ⊗ B) ◁ M) := by
  rw [twoCable_cab]
  unfold cab
  calc (M ▷ (A ⊗ B)) ≫ (α_ H A B).inv ≫ (f ▷ B) ≫ (α_ A H B).hom ≫ (A ◁ F) ≫ (α_ A B H).inv =
        (α_ (H ⊗ H) A B).inv ≫ (((M ▷ A) ≫ f) ▷ B) ≫ (α_ A H B).hom ≫ (A ◁ F) ≫ (α_ A B H).inv := by monoidal
    _ = (α_ (H ⊗ H) A B).inv ≫ ((twoCable f f ≫ (A ◁ M)) ▷ B) ≫ (α_ A H B).hom ≫ (A ◁ F) ≫ (α_ A B H).inv := by
        rw [hf]
    _ = (α_ (H ⊗ H) A B).inv ≫ (twoCable f f ▷ B) ≫ (α_ A (H ⊗ H) B).hom ≫ (A ◁ ((M ▷ B) ≫ F)) ≫
          (α_ A B H).inv := by monoidal
    _ = (α_ (H ⊗ H) A B).inv ≫ (twoCable f f ▷ B) ≫ (α_ A (H ⊗ H) B).hom ≫ (A ◁ (twoCable F F ≫ (B ◁ M))) ≫
          (α_ A B H).inv := by rw [hF]
    _ = _ := by monoidal

/-- **A unit flipped by two passages is flipped by their cable.** -/
theorem whiskerRight_cab_unit {U : 𝟙_ C ⟶ H} {f : H ⊗ A ⟶ A ⊗ H} {F : H ⊗ B ⟶ B ⊗ H}
    (hf : (U ▷ A) ≫ f = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ U))
    (hF : (U ▷ B) ≫ F = (λ_ B).hom ≫ (ρ_ B).inv ≫ (B ◁ U)) :
    (U ▷ (A ⊗ B)) ≫ cab f F = (λ_ (A ⊗ B)).hom ≫ (ρ_ (A ⊗ B)).inv ≫ ((A ⊗ B) ◁ U) := by
  unfold cab
  calc (U ▷ (A ⊗ B)) ≫ (α_ H A B).inv ≫ (f ▷ B) ≫ (α_ A H B).hom ≫ (A ◁ F) ≫ (α_ A B H).inv =
        (α_ (𝟙_ C) A B).inv ≫ (((U ▷ A) ≫ f) ▷ B) ≫ (α_ A H B).hom ≫ (A ◁ F) ≫ (α_ A B H).inv := by monoidal
    _ = (α_ (𝟙_ C) A B).inv ≫ (((λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ U)) ▷ B) ≫ (α_ A H B).hom ≫ (A ◁ F) ≫
          (α_ A B H).inv := by rw [hf]
    _ = (α_ (𝟙_ C) A B).inv ≫ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ B) ≫ (α_ A (𝟙_ C) B).hom ≫
          (A ◁ ((U ▷ B) ≫ F)) ≫ (α_ A B H).inv := by monoidal
    _ = (α_ (𝟙_ C) A B).inv ≫ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ B) ≫ (α_ A (𝟙_ C) B).hom ≫
          (A ◁ ((λ_ B).hom ≫ (ρ_ B).inv ≫ (B ◁ U))) ≫ (α_ A B H).inv := by rw [hF]
    _ = _ := by monoidal

end Products

/-! ### Cuts by a central projection of the unit -/

section Cuts

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {z : 𝟙_ C ⟶ 𝟙_ C}
  {H A B X Y W : C}

/-- Cables of cuts are cuts of cables. -/
theorem cab_cutBy (hzz : z ≫ z = z) (hA : Chains.UnitCommutes z A) (f : H ⊗ A ⟶ A ⊗ H)
    (F : H ⊗ B ⟶ B ⊗ H) : cab (cutBy z f) (cutBy z F) = cutBy z (cab f F) := by
  unfold cab
  rw [cutBy_whiskerRight, whiskerLeft_cutBy hA]
  simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz]

/-- Two-cables of cuts are cuts of two-cables. -/
theorem twoCable_cutBy (hzz : z ≫ z = z) (hX : Chains.UnitCommutes z X) (F : Y ⊗ W ⟶ W ⊗ Y) (G : X ⊗ W ⟶ W ⊗ X) :
    twoCable (cutBy z F) (cutBy z G) = cutBy z (twoCable F G) := by
  unfold twoCable
  rw [cutBy_whiskerRight, whiskerLeft_cutBy hX]
  simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz]

end Cuts

end SymPlGH.Evaluation.Odd.Structure
