module

public import SymPlGH.Decision.Compile.Bal.Graded.BrBase
public import SymPlGH.Decision.Spaces.Graded.GChecks

/-!
# Equivalent presentations and the right-nested wraps of strands

Section 43 (a range is given by an isometry `j` into a sum of words) and Section 44 (presentations of `F_s(A)`
on the unit and the generating letters, iterated). Membership in `T`
of a map between presented objects does not depend on the presentations up to equivalence: two
presentations of the same object are *equivalent* when the identity belongs to `T` both ways (`PSim`), and
then memberships transfer (`Mem.sim_src`, `Mem.sim_tgt`).

The presentation of an object can be moved to the right-nested word on the leaves of its word by the
associator coherence (`nestP`), an equivalent presentation. The *right-nested wrap* of a presented object
along a string (`flatW`) presents each wrap by a letter after moving the inner presentation to its
right-nested word; it is equivalent to the wrap of the strand of the string (`flatW_sim`). The certificate
computes the right-nested wraps, whose words are flat lists of codes.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded PObj

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Equivalent presentations -/

section Sim

variable {τ : Type} {L : τ → C} {T : WordCat L d}

/-- **Equivalent presentations of an object**: the identity belongs to `T` both ways. -/
def PSim {X : C} (p q : Pres T X) : Prop := Mem p.obj q.obj (𝟙 X) ∧ Mem q.obj p.obj (𝟙 X)

/-- Every presentation is equivalent to itself. -/
theorem PSim.refl {X : C} (p : Pres T X) : PSim p p := ⟨Mem.id _, Mem.id _⟩

/-- Equivalence of presentations is symmetric. -/
theorem PSim.symm {X : C} {p q : Pres T X} (h : PSim p q) : PSim q p := ⟨h.2, h.1⟩

/-- Equivalence of presentations is transitive. -/
theorem PSim.trans {X : C} {p q r : Pres T X} (h : PSim p q) (h' : PSim q r) : PSim p r := by
  refine ⟨?_, ?_⟩
  · simpa using h.1.comp h'.1
  · simpa using h'.2.comp h.2

/-- Memberships transfer along an equivalence of the source. -/
theorem Mem.sim_src {X : C} {p q : Pres T X} (h : PSim p q) {B : PObj T} {f : X ⟶ B.X} (hf : Mem p.obj B f) :
    Mem q.obj B f := by simpa using h.2.comp hf

/-- Memberships transfer along an equivalence of the target. -/
theorem Mem.sim_tgt {X : C} {p q : Pres T X} (h : PSim p q) {A : PObj T} {f : A.X ⟶ X} (hf : Mem A p.obj f) :
    Mem A q.obj f := by simpa using hf.comp h.1

/-- The tensor product of two presentations. -/
@[reducible] def presTens {X Y : C} (p : Pres T X) (q : Pres T Y) : Pres T (X ⊗ Y) := (p.obj.tensor q.obj).pres

/-- The tensor product of presentations respects equivalence. -/
theorem PSim.tens {X Y : C} {p p' : Pres T X} {q q' : Pres T Y} (hp : PSim p p') (hq : PSim q q') :
    PSim (presTens p q) (presTens p' q') := by
  refine ⟨?_, ?_⟩
  · have := hp.1.tensor hq.1
    rwa [MonoidalCategory.id_tensorHom_id] at this
  · have := hp.2.tensor hq.2
    rwa [MonoidalCategory.id_tensorHom_id] at this

/-- A presentation precomposed with a unitary respects equivalence. -/
theorem PSim.ofUnitary {Y : C} {p q : Pres T Y} (h : PSim p q) {X : C} (e : X ⟶ Y)
    (he : e ≫ d.adjoint e = 𝟙 X) (he' : d.adjoint e ≫ e = 𝟙 Y) :
    PSim (Pres.ofUnitary p.obj e he he') (Pres.ofUnitary q.obj e he he') := by
  refine ⟨?_, ?_⟩
  · have := (Pres.mem_ofUnitary p.obj e he he').comp (h.1.comp (Pres.mem_ofUnitary_adjoint q.obj e he he'))
    simpa [he] using this
  · have := (Pres.mem_ofUnitary q.obj e he he').comp (h.2.comp (Pres.mem_ofUnitary_adjoint p.obj e he he'))
    simpa [he] using this

end Sim

/-! ### Right-nested presentations -/

section Nest

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- The adjoint of the append identification of right-nested words is its inverse. -/
theorem adjoint_appN : ∀ (l₁ l₂ : List (Option (Λ ⊕ κ))) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
    d.adjoint (appN (gl R D) l₁ l₂ h₁ h₂).hom = (appN (gl R D) l₁ l₂ h₁ h₂).inv
  | [], _, h, _ => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | [x], y :: m, _, _ => d.adjoint_id _
  | x :: z :: l, y :: m, _, _ => by
    show d.adjoint ((α_ _ _ _).hom ≫ _ ◁ (appN (gl R D) (z :: l) (y :: m) _ _).hom) =
      _ ◁ (appN (gl R D) (z :: l) (y :: m) _ _).inv ≫ (α_ _ _ _).inv
    rw [d.adjoint_comp, d.adjoint_whiskerLeft, adjoint_appN (z :: l) (y :: m) (by simp) (by simp),
      d.adjoint_associator]

/-- The map onto the right-nested form of a general word is unitary: its adjoint is its inverse. -/
theorem adjoint_toNest : ∀ X : Word (Λ ⊕ κ), d.adjoint (toNest (gl R D) X).hom = (toNest (gl R D) X).inv
  | .empty => d.adjoint_id _
  | .letter _ => d.adjoint_id _
  | .tensor U X => by
    show d.adjoint (((toNest (gl R D) U).hom ⊗ₘ (toNest (gl R D) X).hom) ≫ (appN (gl R D) _ _ _ _).hom) =
      (appN (gl R D) _ _ _ _).inv ≫ ((toNest (gl R D) U).inv ⊗ₘ (toNest (gl R D) X).inv)
    rw [d.adjoint_comp, adjoint_appN, adjoint_tensorHom, adjoint_toNest U, adjoint_toNest X]

/-- **The presentation moved to the right-nested word** of its word. -/
def nestP {Y : C} (p : Pres (genWordCat d G) Y) : Pres (genWordCat d G) Y where
  ι := p.ι
  P i := nest (p.P i)
  j i := p.j i ≫ (toNest (gl R D) (p.P i)).hom
  w := p.w
  w_pos := p.w_pos
  iso := by
    have e : ∀ i, (p.w i : ℂ) • ((p.j i ≫ (toNest (gl R D) (p.P i)).hom) ≫
        d.adjoint (p.j i ≫ (toNest (gl R D) (p.P i)).hom)) = (p.w i : ℂ) • (p.j i ≫ d.adjoint (p.j i)) := fun i => by
      rw [d.adjoint_comp, adjoint_toNest, Category.assoc, Iso.hom_inv_id_assoc]
    simp only [e]
    exact p.iso
  proj i k := by
    show Generated d G _
    rw [d.adjoint_comp, adjoint_toNest, Category.assoc]
    have h := Generated.comp (gen_toNest_inv (d := d) (G := G) (p.P i))
      (Generated.comp (p.proj i k) (gen_toNest_hom (p.P k)))
    simpa only [Category.assoc] using h

/-- Every presentation is equivalent to its right-nested form. -/
theorem nestP_sim {Y : C} (p : Pres (genWordCat d G) Y) : PSim p (nestP p) := by
  refine ⟨fun i k => ?_, fun i k => ?_⟩
  · show Generated d G (d.adjoint (p.j i) ≫ 𝟙 Y ≫ p.j k ≫ (toNest (gl R D) (p.P k)).hom)
    rw [Category.id_comp, ← Category.assoc]
    exact Generated.comp (p.proj i k) (gen_toNest_hom _)
  · show Generated d G (d.adjoint (p.j i ≫ (toNest (gl R D) (p.P i)).hom) ≫ 𝟙 Y ≫ p.j k)
    rw [Category.id_comp, d.adjoint_comp, adjoint_toNest, Category.assoc]
    exact Generated.comp (gen_toNest_inv _) (p.proj i k)

/-- Wrapping by a grading letter preserves equivalence of presentations. -/
theorem wrapProgram_sim (a : GLet (d := d) G) {Y : C} {p q : Pres (genWordCat d G) Y} (h : PSim p q) :
    PSim (a.wrapP p.obj).pres (a.wrapP q.obj).pres := by
  refine ⟨?_, ?_⟩
  · have := a.mem_wrap h.1; rwa [Grading.Fm_id] at this
  · have := a.mem_wrap h.2; rwa [Grading.Fm_id] at this

variable {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G)

/-- **The right-nested wrap along a string** of a presented object: each letter wraps the inner wrap
presented on its right-nested word. -/
def flatW : (u : List (GLetter Φ.n)) → (A : PObj (genWordCat d G)) →
    Pres (genWordCat d G) ((Spaces.Graded.strS ltr u).V ⊗ (A.X ⊗ (Spaces.Graded.strS ltr u).Vb))
  | [], A => (GStrand.unit _).wr A
  | a :: u, A => Pres.ofUnitary ((ltr a).wrapP (nestP (flatW u A)).obj)
      (GStrand.eP (GStrand.letter (ltr a)) (Spaces.Graded.strS ltr u) A.X) (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _)

/-- **The right-nested wrap is equivalent to the wrap of the strand.** -/
theorem flatW_sim : ∀ (u : List (GLetter Φ.n)) (A : PObj (genWordCat d G)),
    PSim ((Spaces.Graded.strS ltr u).wr A) (flatW ltr u A)
  | [], A => PSim.refl _
  | a :: u, A => by
    have h := (flatW_sim u A).trans (nestP_sim (flatW ltr u A))
    have h2 := wrapProgram_sim (ltr a).toGLet (p := (Spaces.Graded.strS ltr u).wr A) (q := nestP (flatW ltr u A)) h
    exact PSim.ofUnitary h2 _ _ _

end Nest

end SymPlGH.Decision.Compile.Bal.Graded
