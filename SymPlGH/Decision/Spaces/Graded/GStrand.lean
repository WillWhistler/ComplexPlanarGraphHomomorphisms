module

public import SymPlGH.Decision.Spaces.Graded.Admissible

/-!
# Strands: strings of grading letters as dualities with presented wraps

Section 44 (for each grading letter `s` a bimodule, a conjugate `s̄`, and two cups `c_s : 1 → s s̄`,
`d_s : 1 → s̄ s` with positive scalars and both snakes checked; on products the cups are nested, with reversed
duality pair for a barred entry, so `d_w^* d_w = λ_w I` for strings `w`; the tests suffice on all `T`-objects
and maps, including for iteration `F_w` through any string).

A *strand* (`GStrand`) is an object `V` with a conjugate `V̄`, cups `c : 1 → V V̄` and evaluation `ev : V̄ V → 1`
(the adjoint of the second cup `d`), `ev^† ev = λ > 0`, both snakes, and presented wraps `F(A) = V (A V̄)` of all
presented objects with the three closure properties of Section 44: the wrap of a map of `T` is in `T`
(`mem_wrap`), the comparison `F(A) F(B) → F(AB)` contracting the middle pair is in `T` (`mem_mu`), and the cup is
in `T` (`mem_c`). The unit, a grading letter (`GStrand.letter`) and the nested product of two strands
(`GStrand.prod`) are strands; a string of letters gives the strand `listS`.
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

open PObj

/-- The contraction of the middle pair by an evaluation: `(X V̄)(V Y) → X Y`. -/
def kapE {V Vb : C} (ev : Vb ⊗ V ⟶ 𝟙_ C) (X Y : C) : (X ⊗ Vb) ⊗ (V ⊗ Y) ⟶ X ⊗ Y :=
  (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).inv ≫ ev ▷ Y ≫ (λ_ Y).hom)

/-- The comparison of wraps `F(X) F(Y) → F(XY)` (Section 44, without the normalization). -/
def muE {V Vb : C} (ev : Vb ⊗ V ⟶ 𝟙_ C) (X Y : C) :
    (V ⊗ (X ⊗ Vb)) ⊗ (V ⊗ (Y ⊗ Vb)) ⟶ V ⊗ ((X ⊗ Y) ⊗ Vb) :=
  (α_ _ _ _).hom ≫ V ◁ (kapE ev X (Y ⊗ Vb) ≫ (α_ X Y Vb).inv)

variable {τ : Type} {L : τ → C} {T : WordCat L d}

/-- A presentation precomposed with a unitary. -/
def Pres.ofUnitary (B : PObj T) {X : C} (e : X ⟶ B.X) (he : e ≫ d.adjoint e = 𝟙 X)
    (he' : d.adjoint e ≫ e = 𝟙 B.X) : Pres T X where
  ι := B.ι
  P := B.P
  j i := e ≫ B.j i
  w := B.w
  w_pos := B.w_pos
  iso := by
    have h : ∑ i, (B.w i : ℂ) • ((e ≫ B.j i) ≫ d.adjoint (e ≫ B.j i)) =
        e ≫ (∑ i, (B.w i : ℂ) • (B.j i ≫ d.adjoint (B.j i))) ≫ d.adjoint e := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [d.adjoint_comp]
      simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    rw [h, B.iso, Category.id_comp, he]
  proj i k := by
    rw [d.adjoint_comp, Category.assoc, ← Category.assoc (d.adjoint e) e, he', Category.id_comp]
    exact B.proj i k

/-- The unitary of a presentation built from a unitary is a map of presented objects. -/
theorem Pres.mem_ofUnitary (B : PObj T) {X : C} (e : X ⟶ B.X) (he he') :
    Mem (Pres.ofUnitary B e he he').obj B e := fun i k => by
  show d.adjoint (e ≫ B.j i) ≫ e ≫ B.j k ∈ _
  rw [d.adjoint_comp, Category.assoc, ← Category.assoc (d.adjoint e) e, he', Category.id_comp]
  exact B.proj i k

/-- The adjoint of the unitary of such a presentation is a map of presented objects. -/
theorem Pres.mem_ofUnitary_adjoint (B : PObj T) {X : C} (e : X ⟶ B.X) (he he') :
    Mem B (Pres.ofUnitary B e he he').obj (d.adjoint e) :=
  (Pres.mem_ofUnitary B e he he').adjoint

/-- A map conjugated by maps of presented objects is a map of presented objects. -/
theorem Mem.conj {A A' B B' : PObj T} {e₁ : A.X ⟶ A'.X} {e₂ : B'.X ⟶ B.X} (h1 : Mem A A' e₁)
    (h2 : Mem B' B e₂) {g : A'.X ⟶ B'.X} (hg : Mem A' B' g) {f : A.X ⟶ B.X} (hf : f = e₁ ≫ g ≫ e₂) :
    Mem A B f := hf ▸ h1.comp (hg.comp h2)

/-- A presented object as a presentation of its own object. -/
@[reducible] def PObj.pres (A : PObj T) : Pres T A.X := ⟨A.ι, A.P, A.j, A.w, A.w_pos, A.iso, A.proj⟩

/-- **A strand** (Section 44). -/
structure GStrand (T : WordCat L d) where
  V : C
  Vb : C
  c : 𝟙_ C ⟶ V ⊗ Vb
  ev : Vb ⊗ V ⟶ 𝟙_ C
  lam : ℝ
  lam_pos : 0 < lam
  ev_iso : d.adjoint ev ≫ ev = (lam : ℂ) • 𝟙 _
  snake : (λ_ V).inv ≫ c ▷ V ≫ (α_ _ _ _).hom ≫ V ◁ ev ≫ (ρ_ V).hom = 𝟙 V
  snake2 : (ρ_ Vb).inv ≫ Vb ◁ c ≫ (α_ _ _ _).inv ≫ ev ▷ Vb ≫ (λ_ Vb).hom = 𝟙 Vb
  wr : (A : PObj T) → Pres T (V ⊗ (A.X ⊗ Vb))
  mem_wrap : ∀ {A B : PObj T} {f : A.X ⟶ B.X}, Mem A B f → Mem (wr A).obj (wr B).obj (V ◁ (f ▷ Vb))
  mem_mu : ∀ A B : PObj T, Mem ((wr A).obj.tensor (wr B).obj) (wr (A.tensor B)).obj (muE ev A.X B.X)
  mem_c : Mem (PObj.ofWord T .empty) (wr (PObj.ofWord T .empty)).obj (c ≫ V ◁ (λ_ Vb).inv)

namespace GStrand

/-- The presented wrap. -/
@[reducible] def F (S : GStrand T) (A : PObj T) : PObj T := (S.wr A).obj

/-- The unitor of the unit strand. -/
def uU (X : C) : 𝟙_ C ⊗ (X ⊗ 𝟙_ C) ⟶ X := (λ_ _).hom ≫ (ρ_ _).hom

/-- The unit identification `uU` is an isometry. -/
theorem uU_u (X : C) : uU X ≫ d.adjoint (uU X) = 𝟙 _ := by
  simp [uU, d.adjoint_comp, d.adjoint_leftUnitor, d.adjoint_rightUnitor]

/-- The unit identification `uU` is a coisometry. -/
theorem uU_u' (X : C) : d.adjoint (uU X) ≫ uU X = 𝟙 _ := by
  simp [uU, d.adjoint_comp, d.adjoint_leftUnitor, d.adjoint_rightUnitor]

/-- The adjoint of `uU` is the inverse right unitor followed by the inverse left unitor. -/
theorem adjoint_uU (X : C) : d.adjoint (uU X) = (ρ_ _).inv ≫ (λ_ _).inv := by
  simp [uU, d.adjoint_comp, d.adjoint_leftUnitor, d.adjoint_rightUnitor]

/-- **The unit strand.** -/
def unit (T : WordCat L d) : GStrand T where
  V := 𝟙_ C
  Vb := 𝟙_ C
  c := (λ_ (𝟙_ C)).inv
  ev := (λ_ (𝟙_ C)).hom
  lam := 1
  lam_pos := one_pos
  ev_iso := by rw [d.adjoint_leftUnitor]; simp
  snake := by monoidal
  snake2 := by monoidal
  wr A := Pres.ofUnitary A (uU A.X) (uU_u A.X) (uU_u' A.X)
  mem_wrap {A B f} hf := Mem.conj (Pres.mem_ofUnitary _ _ _ _) (Pres.mem_ofUnitary_adjoint _ _ _ _) hf
    (by rw [adjoint_uU]; unfold uU; monoidal)
  mem_mu A B := Mem.conj ((Pres.mem_ofUnitary _ _ _ _).tensor (Pres.mem_ofUnitary _ _ _ _))
    (Pres.mem_ofUnitary_adjoint (A.tensor B) _ _ _) (Mem.id (A.tensor B))
    (by rw [adjoint_uU]; unfold muE kapE uU; monoidal)
  mem_c := Mem.conj (Mem.id _) (Pres.mem_ofUnitary_adjoint _ _ _ _) (Mem.id _)
    (by rw [adjoint_uU]; simp only [Category.id_comp]; monoidal)

/-- The regrouping of the wrap through a product strand into the nested wraps. -/
def eP (S S' : GStrand T) (X : C) :
    (S.V ⊗ S'.V) ⊗ (X ⊗ (S'.Vb ⊗ S.Vb)) ⟶ S.V ⊗ ((S'.V ⊗ (X ⊗ S'.Vb)) ⊗ S.Vb) :=
  (α_ _ _ _).hom ≫ S.V ◁ (S'.V ◁ (α_ X S'.Vb S.Vb).inv ≫ (α_ S'.V (X ⊗ S'.Vb) S.Vb).inv)

/-- The adjoint of the identification `eP` is the listed reassociation. -/
theorem adjoint_eP (S S' : GStrand T) (X : C) : d.adjoint (eP S S' X) =
    S.V ◁ ((α_ S'.V (X ⊗ S'.Vb) S.Vb).hom ≫ S'.V ◁ (α_ X S'.Vb S.Vb).hom) ≫ (α_ _ _ _).inv := by
  simp [eP, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator, adjoint_assoc_inv]

/-- The identification `eP` is an isometry. -/
theorem eProgram_u (S S' : GStrand T) (X : C) : eP S S' X ≫ d.adjoint (eP S S' X) = 𝟙 _ := by
  rw [adjoint_eP]; unfold eP; monoidal

/-- The identification `eP` is a coisometry. -/
theorem eProgram_u' (S S' : GStrand T) (X : C) : d.adjoint (eP S S' X) ≫ eP S S' X = 𝟙 _ := by
  rw [adjoint_eP]; unfold eP; monoidal

/-- **The nested product of two strands** (Section 44: on products the cups are nested). -/
@[reducible] def prod (S S' : GStrand T) : GStrand T where
  V := S.V ⊗ S'.V
  Vb := S'.Vb ⊗ S.Vb
  c := S.c ≫ S.V ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb) ≫ S.V ◁ (α_ _ _ _).hom ≫
    (α_ S.V S'.V (S'.Vb ⊗ S.Vb)).inv
  ev := (α_ _ _ _).hom ≫ S'.Vb ◁ ((α_ _ _ _).inv ≫ S.ev ▷ S'.V ≫ (λ_ _).hom) ≫ S'.ev
  lam := S.lam * S'.lam
  lam_pos := mul_pos S.lam_pos S'.lam_pos
  ev_iso := by
    have e : d.adjoint ((α_ _ _ _).hom ≫ S'.Vb ◁ ((α_ _ _ _).inv ≫ S.ev ▷ S'.V ≫ (λ_ _).hom) ≫ S'.ev) ≫
        ((α_ _ _ _).hom ≫ S'.Vb ◁ ((α_ _ _ _).inv ≫ S.ev ▷ S'.V ≫ (λ_ _).hom) ≫ S'.ev) =
        d.adjoint S'.ev ≫ S'.Vb ◁ ((λ_ _).inv ≫ (d.adjoint S.ev ≫ S.ev) ▷ S'.V ≫ (λ_ _).hom) ≫ S'.ev := by
      simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
        adjoint_assoc_inv, d.adjoint_leftUnitor, Category.assoc]
      monoidal
    rw [e, S.ev_iso]
    simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, S'.ev_iso,
      smul_smul]
    push_cast; ring_nf
  snake := by
    have h1 : (λ_ (S.V ⊗ S'.V)).inv ≫ (S.c ≫ S.V ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb) ≫ S.V ◁ (α_ _ _ _).hom ≫
        (α_ S.V S'.V (S'.Vb ⊗ S.Vb)).inv) ▷ (S.V ⊗ S'.V) ≫ (α_ _ _ _).hom ≫
        (S.V ⊗ S'.V) ◁ ((α_ _ _ _).hom ≫ S'.Vb ◁ ((α_ _ _ _).inv ≫ S.ev ▷ S'.V ≫ (λ_ _).hom) ≫ S'.ev) ≫
          (ρ_ (S.V ⊗ S'.V)).hom =
        𝟙 _ ⊗≫ S.c ▷ (S.V ⊗ S'.V) ⊗≫
          ((S.V ◁ S'.c) ▷ (S.Vb ⊗ (S.V ⊗ S'.V)) ≫
            (S.V ⊗ (S'.V ⊗ S'.Vb)) ◁ ((α_ _ _ _).inv ≫ S.ev ▷ S'.V ≫ (λ_ S'.V).hom)) ⊗≫
          (S.V ⊗ S'.V) ◁ S'.ev ⊗≫ 𝟙 _ := by
      monoidal
    rw [h1, ← whisker_exchange]
    have h2 : 𝟙 _ ⊗≫ S.c ▷ (S.V ⊗ S'.V) ⊗≫
          ((S.V ⊗ 𝟙_ C) ◁ ((α_ _ _ _).inv ≫ S.ev ▷ S'.V ≫ (λ_ S'.V).hom) ≫ (S.V ◁ S'.c) ▷ S'.V) ⊗≫
          (S.V ⊗ S'.V) ◁ S'.ev ⊗≫ 𝟙 _ =
        (((λ_ S.V).inv ≫ S.c ▷ S.V ≫ (α_ _ _ _).hom ≫ S.V ◁ S.ev ≫ (ρ_ S.V).hom) ▷ S'.V) ⊗≫
        S.V ◁ ((λ_ S'.V).inv ≫ S'.c ▷ S'.V ≫ (α_ _ _ _).hom ≫ S'.V ◁ S'.ev ≫ (ρ_ S'.V).hom) := by
      monoidal
    rw [h2, S.snake, S'.snake]
    monoidal
  snake2 := by
    have h1 : (ρ_ (S'.Vb ⊗ S.Vb)).inv ≫ (S'.Vb ⊗ S.Vb) ◁ (S.c ≫ S.V ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb) ≫
        S.V ◁ (α_ _ _ _).hom ≫ (α_ S.V S'.V (S'.Vb ⊗ S.Vb)).inv) ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).hom ≫ S'.Vb ◁ ((α_ _ _ _).inv ≫ S.ev ▷ S'.V ≫ (λ_ _).hom) ≫ S'.ev) ▷ (S'.Vb ⊗ S.Vb) ≫
          (λ_ (S'.Vb ⊗ S.Vb)).hom =
        𝟙 _ ⊗≫ (S'.Vb ⊗ S.Vb) ◁ S.c ⊗≫
          ((S'.Vb ⊗ (S.Vb ⊗ S.V)) ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb) ≫
            (S'.Vb ◁ S.ev ≫ (ρ_ S'.Vb).hom) ▷ ((S'.V ⊗ S'.Vb) ⊗ S.Vb)) ⊗≫
          S'.ev ▷ (S'.Vb ⊗ S.Vb) ⊗≫ 𝟙 _ := by
      monoidal
    rw [h1, whisker_exchange]
    have h2 : 𝟙 _ ⊗≫ (S'.Vb ⊗ S.Vb) ◁ S.c ⊗≫
          ((S'.Vb ◁ S.ev ≫ (ρ_ S'.Vb).hom) ▷ S.Vb ≫ S'.Vb ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb)) ⊗≫
          S'.ev ▷ (S'.Vb ⊗ S.Vb) ⊗≫ 𝟙 _ =
        (S'.Vb ◁ ((ρ_ S.Vb).inv ≫ S.Vb ◁ S.c ≫ (α_ _ _ _).inv ≫ S.ev ▷ S.Vb ≫ (λ_ S.Vb).hom)) ⊗≫
        (((ρ_ S'.Vb).inv ≫ S'.Vb ◁ S'.c ≫ (α_ _ _ _).inv ≫ S'.ev ▷ S'.Vb ≫ (λ_ S'.Vb).hom) ▷ S.Vb) := by
      monoidal
    rw [h2, S.snake2, S'.snake2]
    monoidal
  wr A := Pres.ofUnitary (S.F (S'.F A)) (eP S S' A.X) (eProgram_u S S' A.X) (eProgram_u' S S' A.X)
  mem_wrap {A B f} hf := Mem.conj (Pres.mem_ofUnitary _ _ _ _) (Pres.mem_ofUnitary_adjoint _ _ _ _)
    (S.mem_wrap (S'.mem_wrap hf)) (by rw [adjoint_eP]; unfold eP; monoidal)
  mem_mu A B := Mem.conj ((Pres.mem_ofUnitary _ _ _ _).tensor (Pres.mem_ofUnitary _ _ _ _))
    (Pres.mem_ofUnitary_adjoint _ _ _ _)
    ((S.mem_mu (S'.F A) (S'.F B)).comp (S.mem_wrap (S'.mem_mu A B)))
    (by rw [adjoint_eP]; unfold eP muE kapE; monoidal)
  mem_c := Mem.conj S.mem_c (Pres.mem_ofUnitary_adjoint _ _ _ _) (S.mem_wrap S'.mem_c)
    (by rw [adjoint_eP]; unfold eP; monoidal)

end GStrand

section Letters

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}

/-- **A grading letter with both snakes** (Section 44: both zigzag identities are checked): the second snake
`(d_s^* 1_{s̄})(1_{s̄} c_s) = 1_{s̄}`. -/
structure GLetS (G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y))
    extends GLet (d := d) G where
  snake2 : (ρ_ g.sb).inv ≫ g.sb ◁ cupR ≫ (α_ _ _ _).inv ≫ d.adjoint g.cup ▷ g.sb ≫ (λ_ g.sb).hom = 𝟙 g.sb

variable {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **The strand of one grading letter.** -/
def GStrand.letter (a : GLetS (d := d) G) : GStrand (genWordCat d G) where
  V := a.g.s
  Vb := a.g.sb
  c := a.cupR
  ev := d.adjoint a.g.cup
  lam := a.g.lam
  lam_pos := a.g.lam_pos
  ev_iso := by rw [d.adjoint_adjoint]; exact a.g.cup_iso
  snake := a.snake
  snake2 := a.snake2
  wr A := (a.wrapP A).pres
  mem_wrap hf := a.mem_wrap hf
  mem_mu A B := a.mem_wrap_mu A B
  mem_c := fun u q => by
    have := a.cupR_mem u q.2
    show d.adjoint (𝟙 _) ≫ (a.cupR ≫ a.g.s ◁ (λ_ a.g.sb).inv) ≫ a.g.Fm (𝟙 _) ≫ _ ∈ _
    simpa only [Grading.Fm_id, Category.id_comp] using this

end Letters

end SymPlGH.Decision.Spaces.Graded
