module

public import SymPlGH.Decision.Spaces.Graded.WrapMem

/-!
# Wrapping presented objects and the nested wraps of a string

Section 44 (on sums blocks are used and on ranges the image of the projection, so the tests suffice on all
`T`-objects and maps, including for iteration `F_w` through any string; for each grading letter `s` a
bimodule, a conjugate `s̄`, and two cups `c_s : 1 → s s̄`, `d_s : 1 → s̄ s` with both snakes checked, the cups
being nested on products).

A grading letter with its data (`GLet`) carries the wrap data and checks of Section 44, the second cup `c_s`
with the snake identity, and the membership of `c_s` in `T`. The wrap of a presented object is
presented summand by summand: the wrap of
the presenting map of a summand followed by the presented wrap of its word (`GLet.wrapP`; its summands are the
pairs of a summand and a summand of the wrap of its word), and wrapping keeps membership in `T`
(`GLet.mem_wrap`). For a string `w` of grading letters the nested wrap of the unit `F_w(1)` is presented
(`strP`), the nested cup `c_w : 1 → F_w(1)` belongs to `T` (`mem_cupW`), and the comparisons of nested wraps
`F_w(A) F_w(B) → F_w(AB)` belong to `T` (`mem_muW`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  (G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y))

open PObj Grading

/-- **A grading letter with its data** (for Lemma 44.1): the letter, the presentations and checks of its
wraps, the membership of the wraps of the generating arrows, the second cup `c_s : 1 → s s̄` with the snake
`(1_s d_s^*)(c_s 1_s) = 1_s`, and the membership of `c_s` in `T`. -/
structure GLet where
  g : Grading d
  W : WrapData (genWordCat d G) g
  hW : W.Checks
  hG : ∀ X Y, ∀ f ∈ G X Y, Mem (W.wp hW X).1.obj (W.wp hW Y).1.obj (g.Fm f)
  cupR : 𝟙_ C ⟶ g.s ⊗ g.sb
  snake : (λ_ g.s).inv ≫ cupR ▷ g.s ≫ (α_ _ _ _).hom ≫ g.s ◁ d.adjoint g.cup ≫ (ρ_ g.s).hom = 𝟙 g.s
  cupR_mem : Mem (PObj.ofWord (genWordCat d G) .empty) (W.wp hW .empty).1.obj
    (cupR ≫ g.s ◁ (λ_ g.sb).inv)

namespace GLet

variable {G} (a : GLet (d := d) G)

/-- The presented wrap of a word. -/
@[reducible] def wpo (P : Word (Λ ⊕ κ)) : PObj (genWordCat d G) := (a.W.wp a.hW P).1.obj

/-- The grading functor commutes with finite sums. -/
theorem _root_.SymPlGH.Decision.Spaces.Graded.Grading.Fm_sum (g : Grading d) {A B : C} {ι : Type*}
    (s : Finset ι) (f : ι → (A ⟶ B)) : g.Fm (∑ i ∈ s, f i) = ∑ i ∈ s, g.Fm (f i) := by
  simp only [Fm, sum_whiskerRight, whiskerLeft_sum]

/-- The grading image of every generated map is a member between the wrapped objects. -/
theorem wrap_mem' {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}
    (hf : f ∈ (genWordCat d G).S X Y) : Mem (a.wpo X) (a.wpo Y) (a.g.Fm f) :=
  a.W.wrap_mem a.hW a.hG hf

/-- **The wrap of a presented object**, summand by summand: the wrap of the presenting map of a summand
followed by the presented wrap of its word. -/
@[reducible] def wrapP (A : PObj (genWordCat d G)) : PObj (genWordCat d G) where
  X := a.g.F A.X
  ι := Σ i : A.ι, (a.wpo (A.P i)).ι
  P q := (a.wpo (A.P q.1)).P q.2
  j q := a.g.Fm (A.j q.1) ≫ (a.wpo (A.P q.1)).j q.2
  w q := A.w q.1 * (a.wpo (A.P q.1)).w q.2
  w_pos q := mul_pos (A.w_pos q.1) ((a.wpo (A.P q.1)).w_pos q.2)
  iso := by
    rw [Fintype.sum_sigma]
    calc ∑ i, ∑ i', ((A.w i * (a.wpo (A.P i)).w i' : ℝ) : ℂ) •
          ((a.g.Fm (A.j i) ≫ (a.wpo (A.P i)).j i') ≫ d.adjoint (a.g.Fm (A.j i) ≫ (a.wpo (A.P i)).j i'))
        = ∑ i, (A.w i : ℂ) • (a.g.Fm (A.j i) ≫ (∑ i', ((a.wpo (A.P i)).w i' : ℂ) •
            ((a.wpo (A.P i)).j i' ≫ d.adjoint ((a.wpo (A.P i)).j i'))) ≫ d.adjoint (a.g.Fm (A.j i))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [d.adjoint_comp]
          simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
          push_cast; ring_nf
      _ = a.g.Fm (∑ i, (A.w i : ℂ) • (A.j i ≫ d.adjoint (A.j i))) := by
          rw [Fm_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(a.wpo (A.P i)).iso, Category.id_comp, ← Fm_adjoint, ← Fm_comp, Fm_smul]
      _ = 𝟙 _ := by rw [A.iso, Fm_id]
  proj q q' := by
    have h := a.wrap_mem' (A.proj q.1 q'.1) q.2 q'.2
    rw [d.adjoint_comp, Category.assoc, ← Fm_adjoint, ← Category.assoc (a.g.Fm _), ← Fm_comp]
    exact h

/-- **Wrapping keeps membership in `T`** for maps between presented objects. -/
theorem mem_wrap {A B : PObj (genWordCat d G)} {f : A.X ⟶ B.X} (hf : Mem A B f) :
    Mem (a.wrapP A) (a.wrapP B) (a.g.Fm f) := fun q q' => by
  have h := a.wrap_mem' (hf q.1 q'.1) q.2 q'.2
  have e : d.adjoint (a.g.Fm (A.j q.1) ≫ (a.wpo (A.P q.1)).j q.2) ≫ a.g.Fm f ≫ a.g.Fm (B.j q'.1) ≫
      (a.wpo (B.P q'.1)).j q'.2 =
      d.adjoint ((a.wpo (A.P q.1)).j q.2) ≫ a.g.Fm (d.adjoint (A.j q.1) ≫ f ≫ B.j q'.1) ≫
        (a.wpo (B.P q'.1)).j q'.2 := by
    rw [d.adjoint_comp, ← Fm_adjoint, Fm_comp, Fm_comp]; simp only [Category.assoc]
  show d.adjoint (a.g.Fm (A.j q.1) ≫ (a.wpo (A.P q.1)).j q.2) ≫ a.g.Fm f ≫ a.g.Fm (B.j q'.1) ≫
      (a.wpo (B.P q'.1)).j q'.2 ∈ _
  rw [e]; exact h

/-- The comparison of wraps of presented objects belongs to `T`. -/
theorem mem_wrap_mu (A B : PObj (genWordCat d G)) :
    Mem ((a.wrapP A).tensor (a.wrapP B)) (a.wrapP (A.tensor B)) (a.g.mu A.X B.X) := fun p q => by
  have hM := ((a.wrap_mem' (A.proj p.1.1 q.1.1)).tensor (a.wrap_mem' (B.proj p.2.1 q.1.2))).comp
    (a.W.proj_tensor (a.W.wp a.hW (A.P q.1.1)).1 (a.W.wp a.hW (B.P q.1.2)).1 (a.W.wp a.hW (A.P q.1.1)).2
      (a.W.wp a.hW (B.P q.1.2)).2) (p.1.2, p.2.2) q.2
  have e : d.adjoint ((a.g.Fm (A.j p.1.1) ≫ (a.wpo (A.P p.1.1)).j p.1.2) ⊗ₘ
      (a.g.Fm (B.j p.2.1) ≫ (a.wpo (B.P p.2.1)).j p.2.2)) ≫ a.g.mu A.X B.X ≫
      a.g.Fm (A.j q.1.1 ⊗ₘ B.j q.1.2) ≫ d.adjoint (a.g.mu (real (gl R D) (A.P q.1.1)) (real (gl R D) (B.P q.1.2))) ≫
        ((a.wpo (A.P q.1.1)).j q.2.1 ⊗ₘ (a.wpo (B.P q.1.2)).j q.2.2) =
      d.adjoint ((a.wpo (A.P p.1.1)).j p.1.2 ⊗ₘ (a.wpo (B.P p.2.1)).j p.2.2) ≫
        ((a.g.Fm (d.adjoint (A.j p.1.1) ≫ A.j q.1.1) ⊗ₘ a.g.Fm (d.adjoint (B.j p.2.1) ≫ B.j q.1.2)) ≫
          a.g.mu (real (gl R D) (A.P q.1.1)) (real (gl R D) (B.P q.1.2)) ≫
            d.adjoint (a.g.mu (real (gl R D) (A.P q.1.1)) (real (gl R D) (B.P q.1.2)))) ≫
        ((a.wpo (A.P q.1.1)).j q.2.1 ⊗ₘ (a.wpo (B.P q.1.2)).j q.2.2) := by
    rw [← Category.assoc (a.g.mu A.X B.X), mu_nat]
    simp only [adjoint_tensorHom, d.adjoint_comp, Fm_comp, Fm_adjoint, Category.assoc,
      tensorHom_comp_tensorHom_assoc]
  show d.adjoint ((a.g.Fm (A.j p.1.1) ≫ (a.wpo (A.P p.1.1)).j p.1.2) ⊗ₘ
      (a.g.Fm (B.j p.2.1) ≫ (a.wpo (B.P p.2.1)).j p.2.2)) ≫ a.g.mu A.X B.X ≫
      (a.g.Fm (A.j q.1.1 ⊗ₘ B.j q.1.2) ≫ (d.adjoint (a.g.mu (real (gl R D) (A.P q.1.1)) (real (gl R D) (B.P q.1.2))) ≫
        ((a.wpo (A.P q.1.1)).j q.2.1 ⊗ₘ (a.wpo (B.P q.1.2)).j q.2.2))) ∈ _
  rw [e]; exact hM

end GLet

variable {G}

/-- **The nested wrap of the unit along a string**, presented: `F_{a w}(1) = F_a(F_w(1))`. -/
@[reducible] def strP : List (GLet (d := d) G) → PObj (genWordCat d G)
  | [] => PObj.ofWord _ .empty
  | a :: w => a.wrapP (strP w)

/-- **The nested cup** `c_w : 1 → F_w(1)` (Section 44: on products the cups are nested). -/
def cupW : (w : List (GLet (d := d) G)) → 𝟙_ C ⟶ (strP w).X
  | [] => 𝟙 _
  | a :: w => a.cupR ≫ a.g.s ◁ (λ_ a.g.sb).inv ≫ a.g.Fm (cupW w)

/-- **The comparison of nested wraps of the unit** `F_w(1) F_w(1) → F_w(1)`. -/
def muW : (w : List (GLet (d := d) G)) → (strP w).X ⊗ (strP w).X ⟶ (strP w).X
  | [] => (λ_ _).hom
  | a :: w => a.g.mu _ _ ≫ a.g.Fm (muW w)

/-- The cup of the strand of every word is a map of presented objects. -/
theorem mem_cupW : ∀ w : List (GLet (d := d) G),
    Mem (PObj.ofWord (genWordCat d G) .empty) (strP w) (cupW w)
  | [] => Mem.id _
  | a :: w => by
    have h0 : Mem (PObj.ofWord (genWordCat d G) .empty) (a.wrapP (PObj.ofWord _ .empty))
        (a.cupR ≫ a.g.s ◁ (λ_ a.g.sb).inv) := fun u q => by
      have := a.cupR_mem u q.2
      show d.adjoint (𝟙 _) ≫ (a.cupR ≫ a.g.s ◁ (λ_ a.g.sb).inv) ≫ a.g.Fm (𝟙 _) ≫ _ ∈ _
      simpa only [Fm_id, Category.id_comp] using this
    have := h0.comp (a.mem_wrap (mem_cupW w))
    rw [Category.assoc] at this
    exact this

/-- The product map of the strand of every word is a map of presented objects. -/
theorem mem_muW : ∀ w : List (GLet (d := d) G), Mem ((strP w).tensor (strP w)) (strP w) (muW w)
  | [] => Mem.leftUnitor _
  | a :: w => (a.mem_wrap_mu _ _).comp (a.mem_wrap (mem_muW w))

end SymPlGH.Decision.Spaces.Graded
