module

public import SymPlGH.Decision.Spaces.Graded.TransportMap

/-!
# Maps between named objects carried along a word functor

Section 44 and Theorem 45.2. The objects of graded data (the grading letters, the presented
objects, the input letters and the bridges) are objects of the category, not words. A pair of objects of the two
categories named by one word of names (`NPair`) are the readings of that word in the two families of letters, and a
map between named objects is carried along the word functor to the map between their partners (`tm`): the map of the
word functor between the readings of the names. The carried maps keep composition, identities, adjoints, tensor
products, whiskerings, the coherence maps and linear combinations, and they are faithful. A word of the alphabet
names itself in the two families of letters through the names of its letters (`NPair.word`), and on words of the
alphabet the carried map is the map of the alphabet functor (`tm_word`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile.Bal SymPlGH.Tensor.Symmetry

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'}

variable (V W) in
/-- **A named pair of objects**: a word of names whose readings in the two families of letters are the two
objects. -/
structure NPair (X : C) (X' : C') where
  w : Word Nm
  h : X = real V w
  h' : X' = real W w

namespace NPair

variable (V W) in
/-- The units are the readings of the empty word. -/
@[reducible] def unit : NPair V W (𝟙_ C) (𝟙_ C') := ⟨.empty, rfl, rfl⟩

variable (V W) in
/-- Two letters with one name are the readings of its one-letter word. -/
@[reducible] def letter (n : Nm) : NPair V W (V n) (W n) := ⟨.letter n, rfl, rfl⟩

variable (V W) in
/-- The readings of a word of names are named by the word. -/
@[reducible] def ofWord (w : Word Nm) : NPair V W (real V w) (real W w) := ⟨w, rfl, rfl⟩

/-- Objects equal to a named pair are named by its name. -/
@[reducible] def cast {X Y : C} {X' Y' : C'} (a : NPair V W X X') (h : Y = X) (h' : Y' = X') : NPair V W Y Y' :=
  ⟨a.w, h.trans a.h, h'.trans a.h'⟩

/-- Tensor products of named pairs are named by the tensor product of the names. -/
@[reducible] def tensor {X Y : C} {X' Y' : C'} (a : NPair V W X X') (b : NPair V W Y Y') :
    NPair V W (X ⊗ Y) (X' ⊗ Y') :=
  ⟨.tensor a.w b.w, congrArg₂ (· ⊗ ·) a.h b.h, congrArg₂ (· ⊗ ·) a.h' b.h'⟩

end NPair

variable (Ψ : WordFunctor d d' V W)

/-- **The map between named objects carried along the word functor**: the map of `Ψ` between the readings of the
names, read between the partners. -/
def tm {X Y : C} {X' Y' : C'} (a : NPair V W X X') (b : NPair V W Y Y') (f : X ⟶ Y) : X' ⟶ Y' :=
  eqToHom a.h' ≫ Ψ.map (eqToHom a.h.symm ≫ f ≫ eqToHom b.h) ≫ eqToHom b.h'.symm

variable {Ψ}

section Laws

variable {X Y Z X'' : C} {X' Y' Z' X''' : C'}

/-- Transport along named pairs preserves composition. -/
@[simp] theorem tm_comp (a : NPair V W X X') (b : NPair V W Y Y') (c : NPair V W Z Z') (f : X ⟶ Y) (g : Y ⟶ Z) :
    tm Ψ a c (f ≫ g) = tm Ψ a b f ≫ tm Ψ b c g := by
  unfold tm
  have e : eqToHom a.h.symm ≫ (f ≫ g) ≫ eqToHom c.h =
      (eqToHom a.h.symm ≫ f ≫ eqToHom b.h) ≫ (eqToHom b.h.symm ≫ g ≫ eqToHom c.h) := by simp
  rw [e, Ψ.map_comp]
  simp

/-- Transport along named pairs preserves identities. -/
@[simp] theorem tm_id (a : NPair V W X X') : tm Ψ a a (𝟙 X) = 𝟙 X' := by
  unfold tm
  simp [Ψ.map_id]

/-- Transport along named pairs preserves adjoints. -/
@[simp] theorem tm_adjoint (a : NPair V W X X') (b : NPair V W Y Y') (f : X ⟶ Y) :
    tm Ψ b a (d.adjoint f) = d'.adjoint (tm Ψ a b f) := by
  unfold tm
  have e : eqToHom b.h.symm ≫ d.adjoint f ≫ eqToHom a.h = d.adjoint (eqToHom a.h.symm ≫ f ≫ eqToHom b.h) := by
    simp [d.adjoint_comp, adjoint_eqToHom]
  rw [e, Ψ.map_adjoint]
  simp [d'.adjoint_comp, adjoint_eqToHom]

/-- Transferring maps between named objects is additive. -/
@[simp] theorem tm_add (a : NPair V W X X') (b : NPair V W Y Y') (f g : X ⟶ Y) :
    tm Ψ a b (f + g) = tm Ψ a b f + tm Ψ a b g := by
  unfold tm
  rw [Preadditive.add_comp, Preadditive.comp_add, map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- Transport along named pairs commutes with scalar multiplication. -/
@[simp] theorem tm_smul (a : NPair V W X X') (b : NPair V W Y Y') (c : ℂ) (f : X ⟶ Y) :
    tm Ψ a b (c • f) = c • tm Ψ a b f := by
  unfold tm
  rw [Linear.smul_comp, Linear.comp_smul, map_smul, Linear.smul_comp, Linear.comp_smul]

/-- Transport along named pairs preserves zero maps. -/
@[simp] theorem tm_zero (a : NPair V W X X') (b : NPair V W Y Y') : tm Ψ a b (0 : X ⟶ Y) = 0 := by
  unfold tm
  simp

/-- Transport along named pairs commutes with finite sums. -/
theorem tm_sum (a : NPair V W X X') (b : NPair V W Y Y') {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    tm Ψ a b (∑ i ∈ s, f i) = ∑ i ∈ s, tm Ψ a b (f i) := by
  unfold tm
  rw [Preadditive.sum_comp, Preadditive.comp_sum, map_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- Transport along named pairs preserves tensor products of maps. -/
@[simp] theorem tm_tensor (a : NPair V W X X') (b : NPair V W Y Y') (a' : NPair V W Z Z')
    (b' : NPair V W X'' X''') (f : X ⟶ Y) (g : Z ⟶ X'') :
    tm Ψ (a.tensor a') (b.tensor b') (f ⊗ₘ g) = tm Ψ a b f ⊗ₘ tm Ψ a' b' g := by
  unfold tm
  have e : eqToHom (a.tensor a').h.symm ≫ (f ⊗ₘ g) ≫ eqToHom (b.tensor b').h =
      (eqToHom a.h.symm ≫ f ≫ eqToHom b.h) ⊗ₘ (eqToHom a'.h.symm ≫ g ≫ eqToHom b'.h) := by
    rw [eqToHom_tensor_eq a.h.symm a'.h.symm (a.tensor a').h.symm, eqToHom_tensor_eq b.h b'.h (b.tensor b').h,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  rw [e]
  have := Ψ.map_tensor (X := a.w) (Y := b.w) (X' := a'.w) (Y' := b'.w) (eqToHom a.h.symm ≫ f ≫ eqToHom b.h)
    (eqToHom a'.h.symm ≫ g ≫ eqToHom b'.h)
  rw [this, eqToHom_tensor_eq a.h' a'.h' (a.tensor a').h', eqToHom_tensor_eq b.h'.symm b'.h'.symm
    (b.tensor b').h'.symm, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

/-- Transport along named pairs preserves right whiskering. -/
@[simp] theorem tm_whiskerRight (a : NPair V W X X') (b : NPair V W Y Y') (c : NPair V W Z Z') (f : X ⟶ Y) :
    tm Ψ (a.tensor c) (b.tensor c) (f ▷ Z) = tm Ψ a b f ▷ Z' := by
  rw [← tensorHom_id, tm_tensor, tm_id, tensorHom_id]

/-- Transport along named pairs preserves left whiskering. -/
@[simp] theorem tm_whiskerLeft (c : NPair V W Z Z') (a : NPair V W X X') (b : NPair V W Y Y') (f : X ⟶ Y) :
    tm Ψ (c.tensor a) (c.tensor b) (Z ◁ f) = Z' ◁ tm Ψ a b f := by
  rw [← id_tensorHom, tm_tensor, tm_id, id_tensorHom]

/-- Transport along named pairs sends associators to associators. -/
@[simp] theorem tm_associator (a : NPair V W X X') (b : NPair V W Y Y') (c : NPair V W Z Z') :
    tm Ψ ((a.tensor b).tensor c) (a.tensor (b.tensor c)) (α_ X Y Z).hom = (α_ X' Y' Z').hom := by
  obtain ⟨wa, ha, ha'⟩ := a
  obtain ⟨wb, hb, hb'⟩ := b
  obtain ⟨wc, hc, hc'⟩ := c
  subst ha ha' hb hb' hc hc'
  unfold tm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Ψ.map_associator wa wb wc

/-- Transport along named pairs sends inverse associators to inverse associators. -/
@[simp] theorem tm_associator_inv (a : NPair V W X X') (b : NPair V W Y Y') (c : NPair V W Z Z') :
    tm Ψ (a.tensor (b.tensor c)) ((a.tensor b).tensor c) (α_ X Y Z).inv = (α_ X' Y' Z').inv := by
  rw [← d.adjoint_associator, tm_adjoint, tm_associator, d'.adjoint_associator]

/-- Transport along named pairs sends left unitors to left unitors. -/
@[simp] theorem tm_leftUnitor (a : NPair V W X X') :
    tm Ψ ((NPair.unit V W).tensor a) a (λ_ X).hom = (λ_ X').hom := by
  obtain ⟨wa, ha, ha'⟩ := a
  subst ha ha'
  unfold tm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Ψ.map_leftUnitor wa

/-- Transport along named pairs sends inverse left unitors to inverse left unitors. -/
@[simp] theorem tm_leftUnitor_inv (a : NPair V W X X') :
    tm Ψ a ((NPair.unit V W).tensor a) (λ_ X).inv = (λ_ X').inv := by
  rw [← d.adjoint_leftUnitor, tm_adjoint, tm_leftUnitor, d'.adjoint_leftUnitor]

/-- Transport along named pairs sends right unitors to right unitors. -/
@[simp] theorem tm_rightUnitor (a : NPair V W X X') :
    tm Ψ (a.tensor (NPair.unit V W)) a (ρ_ X).hom = (ρ_ X').hom := by
  obtain ⟨wa, ha, ha'⟩ := a
  subst ha ha'
  unfold tm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Ψ.map_rightUnitor wa

/-- Transport along named pairs sends inverse right unitors to inverse right unitors. -/
@[simp] theorem tm_rightUnitor_inv (a : NPair V W X X') :
    tm Ψ a (a.tensor (NPair.unit V W)) (ρ_ X).inv = (ρ_ X').inv := by
  rw [← d.adjoint_rightUnitor, tm_adjoint, tm_rightUnitor, d'.adjoint_rightUnitor]

end Laws

/-! ### Words of the alphabet -/

section Alphabet

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}
  {ix : Λ ⊕ κ → Nm} {hV : ∀ x, V (ix x) = gl R D x} {hW : ∀ x, W (ix x) = gl R' D' x}

variable (V W) in
/-- **A word of the alphabet names itself in the two families of letters** through the names of its letters. -/
@[reducible] def NPair.word (ix : Λ ⊕ κ → Nm) (hV : ∀ x, V (ix x) = gl R D x) (hW : ∀ x, W (ix x) = gl R' D' x)
    (P : Word (Λ ⊕ κ)) : NPair V W (real (gl R D) P) (real (gl R' D') P) :=
  ⟨wmap ix P, (real_wmap_of hV P).symm, (real_wmap_of hW P).symm⟩

/-- **On words of the alphabet the carried map is the map of the alphabet functor.** -/
theorem tm_word {X Y : Word (Λ ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    tm Ψ (NPair.word V W ix hV hW X) (NPair.word V W ix hV hW Y) f = mapA Ψ ix hV hW f := by
  simp only [mapA_def, alphaF, WordFunctor.relabelT_map, wfPrecomp_map, wfPmap, tm, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

end Alphabet

end SymPlGH.Decision.Spaces.Graded
