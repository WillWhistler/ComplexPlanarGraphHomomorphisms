module

public import SymPlGH.Decision.Spaces.Graded.GSlide

/-!
# Rules: changing the string

See Section 44. A rule `r : u → v` between two strands is a presented object `B_r` with an isometry (up
to a positive scalar) `R : u → B_r v` (`RuleD`). The check is stated with `B_r` bent to the input side, so that no
dual of `B_r` is needed: `N_r(X) : F_u(X) B_r → B_r F_v(X)` is `R` on the outer `u`, the identity on `X`, and on the
inner pair `ū B_r` the map `ū B_r → ū B_r v v̄ → ū u v̄ → v̄` (insert `c_v`, apply `R^†`, contract by `d_u^*`)
(`RuleD.N`, `RuleD.mate`). Applying the rule at a bare occurrence inside the strand `p u q` and sliding `B_r` to the
left of `p` is the step `RuleD.stepS`.

**Rule application** (`Adm.rule`, Section 44: applying the same rule at matching bare occurrences to the two ends
of an admissible `f` gives an admissible `R_Y f R_X^*`): the bent map of the conjugated map is the bent map of `f`,
followed by the comparison of the wraps at `p`, the wrap by `p` of `N_r(F_q(1))`, and the adjoint comparison
(`bend_ruleConj`).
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
  {τ : Type} {L : τ → C} {T : WordCat L d}

open PObj

namespace GStrand

/-- **Bending along a product strand** bends along the first factor the map bent along the second. -/
theorem bend_prod (S S' : GStrand T) {A B : C} (f : A ⊗ (S.V ⊗ S'.V) ⟶ B ⊗ (S.V ⊗ S'.V)) :
    (S.prod S').bend f = (ρ_ A).inv ≫ A ◁ S.c ≫ (α_ A S.V S.Vb).inv ≫
      (S'.bend ((α_ A S.V S'.V).hom ≫ f ≫ (α_ B S.V S'.V).inv)) ▷ S.Vb ⊗≫
        𝟙 (B ⊗ ((S.V ⊗ S'.V) ⊗ (S'.Vb ⊗ S.Vb))) := by
  unfold bend
  dsimp only [prod]
  monoidal

end GStrand

/-- **A rule between two strands** (Section 44): a presented object `B` and an isometry up to `κ > 0`,
`R : u → B v`. -/
structure RuleD (T : WordCat L d) where
  U : GStrand T
  U' : GStrand T
  B : PObj T
  R : U.V ⟶ B.X ⊗ U'.V
  κ : ℝ
  κ_pos : 0 < κ
  R_iso : R ≫ d.adjoint R = (κ : ℂ) • 𝟙 _

namespace RuleD

variable (r : RuleD T)

/-- The mate on the inner pair: `ū B → ū B v v̄ → ū u v̄ → v̄`. -/
def mate : r.U.Vb ⊗ r.B.X ⟶ r.U'.Vb :=
  (ρ_ _).inv ≫ (r.U.Vb ⊗ r.B.X) ◁ r.U'.c ≫ (α_ _ _ _).hom ≫
    r.U.Vb ◁ ((α_ _ _ _).inv ≫ d.adjoint r.R ▷ r.U'.Vb) ≫ (α_ _ _ _).inv ≫ r.U.ev ▷ r.U'.Vb ≫ (λ_ _).hom

/-- **The rule map `M_r` with `B_r` bent to the input**: `N_r(X) : F_u(X) B_r → B_r F_v(X)`. -/
def N (X : C) : (r.U.V ⊗ (X ⊗ r.U.Vb)) ⊗ r.B.X ⟶ r.B.X ⊗ (r.U'.V ⊗ (X ⊗ r.U'.Vb)) :=
  (r.R ▷ (X ⊗ r.U.Vb)) ▷ r.B.X ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫
    r.B.X ◁ (r.U'.V ◁ ((α_ _ _ _).hom ≫ X ◁ r.mate))

/-- The check at a presented object. -/
def NMem (X : PObj T) : Prop := Mem ((r.U.F X).tensor r.B) (r.B.tensor (r.U'.F X)) (r.N X.X)

/-- **The step**: the rule at the bare occurrence of `u` in `p u q`, then `B` slid to the left of `p`. -/
def stepS (P Q : GStrand T) :
    (P.prod (r.U.prod Q)).V ⟶ (P.F r.B).X ⊗ (P.prod (r.U'.prod Q)).V :=
  P.V ◁ (r.R ▷ Q.V) ≫ P.V ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ P.slide r.B.X ▷ (r.U'.V ⊗ Q.V) ≫
    (α_ _ _ _).hom

/-- The conjugation of a map at `p u q` by the step on both ends. -/
def ruleConj (P Q : GStrand T) {A B₀ : C} (f : A ⊗ (P.prod (r.U.prod Q)).V ⟶ B₀ ⊗ (P.prod (r.U.prod Q)).V) :
    (A ⊗ (P.F r.B).X) ⊗ (P.prod (r.U'.prod Q)).V ⟶ (B₀ ⊗ (P.F r.B).X) ⊗ (P.prod (r.U'.prod Q)).V :=
  (α_ _ _ _).hom ≫ A ◁ d.adjoint (r.stepS P Q) ≫ f ≫ B₀ ◁ r.stepS P Q ≫ (α_ _ _ _).inv

/-- The transformation of bent maps effected by the step. -/
def Θ (P Q : GStrand T) :
    (P.prod (r.U.prod Q)).pv.X ⊗ (P.F r.B).X ⟶ (P.F r.B).X ⊗ (P.prod (r.U'.prod Q)).pv.X :=
  d.adjoint (P.eQ (r.U.prod Q)) ▷ _ ≫ (P.V ◁ (d.adjoint (r.U.eQ Q) ▷ P.Vb)) ▷ _ ≫
    muE P.ev (r.U.F Q.pv).X r.B.X ≫ P.V ◁ (r.N Q.pv.X ▷ P.Vb) ≫
      d.adjoint (muE P.ev r.B.X (r.U'.F Q.pv).X) ≫
        (P.F r.B).X ◁ (P.V ◁ (r.U'.eQ Q ▷ P.Vb) ≫ P.eQ (r.U'.prod Q))

/-- The rule exchange map is a member. -/
theorem mem_Θ (P Q : GStrand T) (hN : r.NMem Q.pv) :
    Mem ((P.prod (r.U.prod Q)).pv.tensor (P.F r.B)) ((P.F r.B).tensor (P.prod (r.U'.prod Q)).pv)
      (r.Θ P Q) :=
  (Grading.Mem.whiskerRight' (P.mem_eQ (r.U.prod Q)).adjoint).comp
    ((Grading.Mem.whiskerRight' (P.mem_wrap (r.U.mem_eQ Q).adjoint)).comp
      ((P.mem_mu _ _).comp ((P.mem_wrap hN).comp ((P.mem_mu _ _).adjoint.comp
        (Grading.Mem.whiskerLeft' ((P.mem_wrap (r.U'.mem_eQ Q)).comp (P.mem_eQ _)))))))

/-- **The bent map of a map conjugated by a step.** -/
theorem bend_ruleConj (P Q : GStrand T) {A B₀ : C}
    (f : A ⊗ (P.prod (r.U.prod Q)).V ⟶ B₀ ⊗ (P.prod (r.U.prod Q)).V) :
    (P.prod (r.U'.prod Q)).bend (r.ruleConj P Q f) =
      (P.prod (r.U.prod Q)).bend f ▷ (P.F r.B).X ≫ (α_ _ _ _).hom ≫ B₀ ◁ r.Θ P Q ≫ (α_ _ _ _).inv := by
  -- the left side: the second snake at `p` removes the cup of `p` and the slid conjugate
  have L1 : (P.prod (r.U'.prod Q)).bend (r.ruleConj P Q f) =
      𝟙 (A ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗≫ (A ⊗ (P.V ⊗ r.B.X)) ◁ ((ρ_ P.Vb).inv ≫
        P.Vb ◁ (P.prod (r.U'.prod Q)).c ≫
        (α_ P.Vb (P.V ⊗ (r.U'.prod Q).V) ((r.U'.prod Q).Vb ⊗ P.Vb)).inv ≫
        ((α_ P.Vb P.V (r.U'.prod Q).V).inv ≫ P.ev ▷ (r.U'.prod Q).V ≫ (λ_ _).hom) ▷
          ((r.U'.prod Q).Vb ⊗ P.Vb)) ⊗≫
      (A ⊗ P.V) ◁ (d.adjoint r.R ▷ (Q.V ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) ⊗≫
      f ▷ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb) ⊗≫
      (B₀ ⊗ P.V) ◁ (r.R ▷ (Q.V ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) ⊗≫
      ((B₀ ⊗ (P.V ⊗ r.B.X)) ◁ d.adjoint P.ev) ▷ ((r.U'.V ⊗ Q.V) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb)) ⊗≫
      𝟙 ((B₀ ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗ ((P.V ⊗ (r.U'.V ⊗ Q.V)) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) := by
    unfold GStrand.bend ruleConj stepS
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv, GStrand.adjoint_slide]
    unfold GStrand.slide
    monoidal
  rw [L1, P.snake2_prod (r.U'.prod Q)]
  -- exchange the cup of `q` with the adjoint of `R`
  have L2 : 𝟙 (A ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗≫ (A ⊗ (P.V ⊗ r.B.X)) ◁ ((λ_ P.Vb).inv ≫
        (r.U'.prod Q).c ▷ P.Vb ≫ (α_ (r.U'.prod Q).V (r.U'.prod Q).Vb P.Vb).hom) ⊗≫
      (A ⊗ P.V) ◁ (d.adjoint r.R ▷ (Q.V ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) ⊗≫
      f ▷ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb) ⊗≫
      (B₀ ⊗ P.V) ◁ (r.R ▷ (Q.V ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) ⊗≫
      ((B₀ ⊗ (P.V ⊗ r.B.X)) ◁ d.adjoint P.ev) ▷ ((r.U'.V ⊗ Q.V) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb)) ⊗≫
      𝟙 ((B₀ ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗ ((P.V ⊗ (r.U'.V ⊗ Q.V)) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) =
      𝟙 (A ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗≫ (A ⊗ (P.V ⊗ r.B.X)) ◁ ((λ_ P.Vb).inv ≫ r.U'.c ▷ P.Vb) ⊗≫
      (A ⊗ P.V) ◁ ((r.B.X ⊗ r.U'.V) ◁ (((λ_ r.U'.Vb).inv ≫ Q.c ▷ r.U'.Vb) ▷ P.Vb) ≫
        d.adjoint r.R ▷ (((Q.V ⊗ Q.Vb) ⊗ r.U'.Vb) ⊗ P.Vb)) ⊗≫
      f ▷ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb) ⊗≫
      (B₀ ⊗ P.V) ◁ (r.R ▷ (Q.V ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) ⊗≫
      ((B₀ ⊗ (P.V ⊗ r.B.X)) ◁ d.adjoint P.ev) ▷ ((r.U'.V ⊗ Q.V) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb)) ⊗≫
      𝟙 ((B₀ ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗ ((P.V ⊗ (r.U'.V ⊗ Q.V)) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) := by
    monoidal
  rw [L2, whisker_exchange]
  -- the right side: the first snake at `p`, then at `u`
  have stP := snake_through (B := A) (Q := r.B.X ⊗ P.Vb) P.c P.ev P.snake
    ((r.U.prod Q).bend ((α_ A P.V (r.U.prod Q).V).hom ≫ f ≫ (α_ B₀ P.V (r.U.prod Q).V).inv))
  have R1 : (P.prod (r.U.prod Q)).bend f ▷ (P.F r.B).X ≫ (α_ _ _ _).hom ≫ B₀ ◁ r.Θ P Q ≫
      (α_ _ _ _).inv =
      (((ρ_ A).inv ≫ A ◁ P.c ≫ (α_ A P.V P.Vb).inv ≫
        ((r.U.prod Q).bend ((α_ A P.V (r.U.prod Q).V).hom ≫ f ≫ (α_ B₀ P.V (r.U.prod Q).V).inv)) ▷
          P.Vb) ▷ (P.V ⊗ (r.B.X ⊗ P.Vb)) ≫
        (α_ ((B₀ ⊗ P.V) ⊗ ((r.U.prod Q).V ⊗ (r.U.prod Q).Vb)) P.Vb (P.V ⊗ (r.B.X ⊗ P.Vb))).hom ≫
        ((B₀ ⊗ P.V) ⊗ ((r.U.prod Q).V ⊗ (r.U.prod Q).Vb)) ◁
          ((α_ P.Vb P.V (r.B.X ⊗ P.Vb)).inv ≫ P.ev ▷ (r.B.X ⊗ P.Vb) ≫ (λ_ (r.B.X ⊗ P.Vb)).hom)) ⊗≫
      (B₀ ⊗ P.V) ◁ (r.N Q.pv.X ▷ P.Vb) ⊗≫
      ((B₀ ⊗ (P.V ⊗ r.B.X)) ◁ d.adjoint P.ev) ▷ ((r.U'.V ⊗ ((Q.V ⊗ Q.Vb) ⊗ r.U'.Vb)) ⊗ P.Vb) ⊗≫
      𝟙 ((B₀ ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗ ((P.V ⊗ (r.U'.V ⊗ Q.V)) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) := by
    rw [GStrand.bend_prod P (r.U.prod Q)]
    unfold Θ muE kapE GStrand.eQ
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv, d.adjoint_leftUnitor]
    monoidal
  rw [R1, stP]
  have R3 : ((α_ A P.V (r.B.X ⊗ P.Vb)).inv ≫ ((r.U.prod Q).bend ((α_ A P.V (r.U.prod Q).V).hom ≫ f ≫ (α_ B₀ P.V (r.U.prod Q).V).inv)) ▷ (r.B.X ⊗ P.Vb)) ⊗≫
      (B₀ ⊗ P.V) ◁ (r.N Q.pv.X ▷ P.Vb) ⊗≫
      ((B₀ ⊗ (P.V ⊗ r.B.X)) ◁ d.adjoint P.ev) ▷ ((r.U'.V ⊗ ((Q.V ⊗ Q.Vb) ⊗ r.U'.Vb)) ⊗ P.Vb) ⊗≫
      𝟙 ((B₀ ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗ ((P.V ⊗ (r.U'.V ⊗ Q.V)) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) =
      𝟙 (A ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗≫ (((ρ_ (A ⊗ P.V)).inv ≫ (A ⊗ P.V) ◁ r.U.c ≫ (α_ (A ⊗ P.V) r.U.V r.U.Vb).inv ≫ (Q.bend ((α_ (A ⊗ P.V) r.U.V Q.V).hom ≫ ((α_ A P.V (r.U.prod Q).V).hom ≫ f ≫ (α_ B₀ P.V (r.U.prod Q).V).inv) ≫ (α_ (B₀ ⊗ P.V) r.U.V Q.V).inv) ≫ (((B₀ ⊗ P.V) ◁ r.R) ▷ (Q.V ⊗ Q.Vb))) ▷ r.U.Vb) ▷ (r.B.X ⊗ P.Vb) ≫ ((((B₀ ⊗ P.V) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Q.V ⊗ Q.Vb)) ⊗ r.U.Vb) ◁ (((ρ_ r.B.X).inv ≫ r.B.X ◁ r.U'.c ≫ (α_ r.B.X r.U'.V r.U'.Vb).inv ≫ d.adjoint r.R ▷ r.U'.Vb) ▷ P.Vb)) ⊗≫
      (((B₀ ⊗ P.V) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Q.V ⊗ Q.Vb)) ◁ (r.U.ev ▷ (r.U'.Vb ⊗ P.Vb)) ⊗≫
      ((B₀ ⊗ (P.V ⊗ r.B.X)) ◁ d.adjoint P.ev) ▷ ((r.U'.V ⊗ ((Q.V ⊗ Q.Vb) ⊗ r.U'.Vb)) ⊗ P.Vb) ⊗≫
      𝟙 ((B₀ ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗ ((P.V ⊗ (r.U'.V ⊗ Q.V)) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) := by
    rw [GStrand.bend_prod r.U Q]
    unfold RuleD.N RuleD.mate
    monoidal
  rw [R3]
  conv_rhs => rw [← whisker_exchange]
  have stU := snake_through (B := A ⊗ P.V) (Q := r.U'.Vb ⊗ P.Vb) r.U.c r.U.ev r.U.snake (Q.bend ((α_ (A ⊗ P.V) r.U.V Q.V).hom ≫ ((α_ A P.V (r.U.prod Q).V).hom ≫ f ≫ (α_ B₀ P.V (r.U.prod Q).V).inv) ≫ (α_ (B₀ ⊗ P.V) r.U.V Q.V).inv) ≫ (((B₀ ⊗ P.V) ◁ r.R) ▷ (Q.V ⊗ Q.Vb)))
  have R4 : 𝟙 (A ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗≫ ((A ⊗ P.V) ◁ (((ρ_ r.B.X).inv ≫ r.B.X ◁ r.U'.c ≫ (α_ r.B.X r.U'.V r.U'.Vb).inv ≫ d.adjoint r.R ▷ r.U'.Vb) ▷ P.Vb) ≫ ((ρ_ (A ⊗ P.V)).inv ≫ (A ⊗ P.V) ◁ r.U.c ≫ (α_ (A ⊗ P.V) r.U.V r.U.Vb).inv ≫ (Q.bend ((α_ (A ⊗ P.V) r.U.V Q.V).hom ≫ ((α_ A P.V (r.U.prod Q).V).hom ≫ f ≫ (α_ B₀ P.V (r.U.prod Q).V).inv) ≫ (α_ (B₀ ⊗ P.V) r.U.V Q.V).inv) ≫ (((B₀ ⊗ P.V) ◁ r.R) ▷ (Q.V ⊗ Q.Vb))) ▷ r.U.Vb) ▷ ((r.U.V ⊗ r.U'.Vb) ⊗ P.Vb)) ⊗≫
      (((B₀ ⊗ P.V) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Q.V ⊗ Q.Vb)) ◁ (r.U.ev ▷ (r.U'.Vb ⊗ P.Vb)) ⊗≫
      ((B₀ ⊗ (P.V ⊗ r.B.X)) ◁ d.adjoint P.ev) ▷ ((r.U'.V ⊗ ((Q.V ⊗ Q.Vb) ⊗ r.U'.Vb)) ⊗ P.Vb) ⊗≫
      𝟙 ((B₀ ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗ ((P.V ⊗ (r.U'.V ⊗ Q.V)) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) =
      𝟙 (A ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗≫ (A ⊗ P.V) ◁ (((ρ_ r.B.X).inv ≫ r.B.X ◁ r.U'.c ≫ (α_ r.B.X r.U'.V r.U'.Vb).inv ≫ d.adjoint r.R ▷ r.U'.Vb) ▷ P.Vb) ⊗≫
      (((ρ_ (A ⊗ P.V)).inv ≫ (A ⊗ P.V) ◁ r.U.c ≫ (α_ (A ⊗ P.V) r.U.V r.U.Vb).inv ≫ (Q.bend ((α_ (A ⊗ P.V) r.U.V Q.V).hom ≫ ((α_ A P.V (r.U.prod Q).V).hom ≫ f ≫ (α_ B₀ P.V (r.U.prod Q).V).inv) ≫ (α_ (B₀ ⊗ P.V) r.U.V Q.V).inv) ≫ (((B₀ ⊗ P.V) ◁ r.R) ▷ (Q.V ⊗ Q.Vb))) ▷ r.U.Vb) ▷
          (r.U.V ⊗ (r.U'.Vb ⊗ P.Vb)) ≫ (α_ (((B₀ ⊗ P.V) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Q.V ⊗ Q.Vb)) r.U.Vb (r.U.V ⊗ (r.U'.Vb ⊗ P.Vb))).hom ≫
        (((B₀ ⊗ P.V) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Q.V ⊗ Q.Vb)) ◁ ((α_ r.U.Vb r.U.V (r.U'.Vb ⊗ P.Vb)).inv ≫ r.U.ev ▷ (r.U'.Vb ⊗ P.Vb) ≫
          (λ_ (r.U'.Vb ⊗ P.Vb)).hom)) ⊗≫
      ((B₀ ⊗ (P.V ⊗ r.B.X)) ◁ d.adjoint P.ev) ▷ ((r.U'.V ⊗ ((Q.V ⊗ Q.Vb) ⊗ r.U'.Vb)) ⊗ P.Vb) ⊗≫
      𝟙 ((B₀ ⊗ (P.V ⊗ (r.B.X ⊗ P.Vb))) ⊗ ((P.V ⊗ (r.U'.V ⊗ Q.V)) ⊗ ((Q.Vb ⊗ r.U'.Vb) ⊗ P.Vb))) := by
    monoidal
  rw [R4, stU]
  unfold GStrand.bend
  monoidal

/-- The rule map and the strand cup compose to `κ λ` times the identity. -/
theorem midnet : (d.adjoint r.U.ev ≫ r.U.Vb ◁ r.R ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) = ((r.κ * r.U.lam : ℝ) : ℂ) • 𝟙 (𝟙_ C) := by
  rw [← whiskerLeft_comp_assoc, r.R_iso, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, r.U.ev_iso, smul_smul]
  push_cast; ring_nf

/-- **The check of a rule on a product** (Section 44: for `A A'`, `d_u` is inserted between the factors by the adjoint
string contraction, the check is applied twice, the result is contracted at `P̄ P` ... and divided by `λ_u`): with
`B_r` on the input side the
contraction at the join is the comparison of `v`. -/
theorem N_tensor_aux (X Y : C) : (d.adjoint (muE r.U.ev X Y) ▷ r.B.X ≫ (α_ _ _ _).hom ≫ (r.U.V ⊗ (X ⊗ r.U.Vb)) ◁ r.N Y ≫ (α_ _ _ _).inv ≫ r.N X ▷ (r.U'.V ⊗ (Y ⊗ r.U'.Vb)) ≫ (α_ _ _ _).hom ≫ r.B.X ◁ muE r.U'.ev X Y) = ((r.κ * r.U.lam : ℝ) : ℂ) • r.N (X ⊗ Y) := by
  have stU' := snake_through (B := (((r.B.X ⊗ r.U'.V) ⊗ X) ⊗ (r.U.Vb ⊗ r.B.X))) (Q := (Y ⊗ r.U'.Vb)) r.U'.c r.U'.ev r.U'.snake ((α_ ((r.B.X ⊗ r.U'.V) ⊗ X) (r.U.Vb ⊗ r.B.X) r.U'.V).hom ≫ ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((α_ r.U.Vb r.B.X r.U'.V).hom ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) ≫ (ρ_ _).hom)
  have S1 : (d.adjoint (muE r.U.ev X Y) ▷ r.B.X ≫ (α_ _ _ _).hom ≫ (r.U.V ⊗ (X ⊗ r.U.Vb)) ◁ r.N Y ≫ (α_ _ _ _).inv ≫ r.N X ▷ (r.U'.V ⊗ (Y ⊗ r.U'.Vb)) ≫ (α_ _ _ _).hom ≫ r.B.X ◁ muE r.U'.ev X Y) =
      𝟙 ((r.U.V ⊗ ((X ⊗ Y) ⊗ r.U.Vb)) ⊗ r.B.X) ⊗≫ (r.U.V ⊗ X) ◁ (d.adjoint r.U.ev ▷ ((Y ⊗ r.U.Vb) ⊗ r.B.X)) ⊗≫ ((r.U.V ⊗ X) ⊗ r.U.Vb) ◁ (r.R ▷ ((Y ⊗ r.U.Vb) ⊗ r.B.X)) ⊗≫ ((((r.U.V ⊗ X) ⊗ r.U.Vb) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ Y) ◁ r.mate ⊗≫ r.R ▷ (((X ⊗ r.U.Vb) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Y ⊗ r.U'.Vb)) ⊗≫ (((ρ_ (((r.B.X ⊗ r.U'.V) ⊗ X) ⊗ (r.U.Vb ⊗ r.B.X))).inv ≫ (((r.B.X ⊗ r.U'.V) ⊗ X) ⊗ (r.U.Vb ⊗ r.B.X)) ◁ r.U'.c ≫ (α_ (((r.B.X ⊗ r.U'.V) ⊗ X) ⊗ (r.U.Vb ⊗ r.B.X)) r.U'.V r.U'.Vb).inv ≫ ((α_ ((r.B.X ⊗ r.U'.V) ⊗ X) (r.U.Vb ⊗ r.B.X) r.U'.V).hom ≫ ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((α_ r.U.Vb r.B.X r.U'.V).hom ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) ≫ (ρ_ _).hom) ▷ r.U'.Vb) ▷ (r.U'.V ⊗ (Y ⊗ r.U'.Vb)) ≫ (α_ ((r.B.X ⊗ r.U'.V) ⊗ X) r.U'.Vb (r.U'.V ⊗ (Y ⊗ r.U'.Vb))).hom ≫ ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((α_ r.U'.Vb r.U'.V (Y ⊗ r.U'.Vb)).inv ≫ r.U'.ev ▷ (Y ⊗ r.U'.Vb) ≫ (λ_ (Y ⊗ r.U'.Vb)).hom)) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ ((X ⊗ Y) ⊗ r.U'.Vb))) := by
    unfold RuleD.N RuleD.mate muE kapE
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_assoc_inv, d.adjoint_leftUnitor]
    monoidal
  rw [S1, stU']
  have A1 : 𝟙 ((r.U.V ⊗ ((X ⊗ Y) ⊗ r.U.Vb)) ⊗ r.B.X) ⊗≫ (r.U.V ⊗ X) ◁ (d.adjoint r.U.ev ▷ ((Y ⊗ r.U.Vb) ⊗ r.B.X)) ⊗≫ ((r.U.V ⊗ X) ⊗ r.U.Vb) ◁ (r.R ▷ ((Y ⊗ r.U.Vb) ⊗ r.B.X)) ⊗≫ ((((r.U.V ⊗ X) ⊗ r.U.Vb) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ Y) ◁ r.mate ⊗≫ r.R ▷ (((X ⊗ r.U.Vb) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Y ⊗ r.U'.Vb)) ⊗≫ ((α_ (((r.B.X ⊗ r.U'.V) ⊗ X) ⊗ (r.U.Vb ⊗ r.B.X)) r.U'.V (Y ⊗ r.U'.Vb)).inv ≫ ((α_ ((r.B.X ⊗ r.U'.V) ⊗ X) (r.U.Vb ⊗ r.B.X) r.U'.V).hom ≫ ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((α_ r.U.Vb r.B.X r.U'.V).hom ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) ≫ (ρ_ _).hom) ▷ (Y ⊗ r.U'.Vb)) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ ((X ⊗ Y) ⊗ r.U'.Vb))) =
      𝟙 ((r.U.V ⊗ ((X ⊗ Y) ⊗ r.U.Vb)) ⊗ r.B.X) ⊗≫ (((r.U.V ⊗ X) ◁ ((λ_ Y).inv ≫ (d.adjoint r.U.ev ≫ r.U.Vb ◁ r.R) ▷ Y)) ▷ (r.U.Vb ⊗ r.B.X) ≫ ((r.U.V ⊗ X) ⊗ ((r.U.Vb ⊗ (r.B.X ⊗ r.U'.V)) ⊗ Y)) ◁ r.mate) ⊗≫ r.R ▷ (((X ⊗ r.U.Vb) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Y ⊗ r.U'.Vb)) ⊗≫ ((α_ ((r.B.X ⊗ r.U'.V) ⊗ X) (r.U.Vb ⊗ r.B.X) r.U'.V).hom ≫ ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((α_ r.U.Vb r.B.X r.U'.V).hom ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) ≫ (ρ_ _).hom) ▷ (Y ⊗ r.U'.Vb) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ ((X ⊗ Y) ⊗ r.U'.Vb))) := by
    monoidal
  have A2 : 𝟙 ((r.U.V ⊗ ((X ⊗ Y) ⊗ r.U.Vb)) ⊗ r.B.X) ⊗≫ (((r.U.V ⊗ X) ◁ ((λ_ Y).inv ≫ (d.adjoint r.U.ev ≫ r.U.Vb ◁ r.R) ▷ Y)) ▷ (r.U.Vb ⊗ r.B.X) ≫ ((r.U.V ⊗ X) ⊗ ((r.U.Vb ⊗ (r.B.X ⊗ r.U'.V)) ⊗ Y)) ◁ r.mate) ⊗≫ r.R ▷ (((X ⊗ r.U.Vb) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Y ⊗ r.U'.Vb)) ⊗≫ ((α_ ((r.B.X ⊗ r.U'.V) ⊗ X) (r.U.Vb ⊗ r.B.X) r.U'.V).hom ≫ ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((α_ r.U.Vb r.B.X r.U'.V).hom ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) ≫ (ρ_ _).hom) ▷ (Y ⊗ r.U'.Vb) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ ((X ⊗ Y) ⊗ r.U'.Vb))) =
      𝟙 ((r.U.V ⊗ ((X ⊗ Y) ⊗ r.U.Vb)) ⊗ r.B.X) ⊗≫ (((r.U.V ⊗ X) ⊗ Y) ◁ r.mate ≫ ((r.U.V ⊗ X) ◁ ((λ_ Y).inv ≫ (d.adjoint r.U.ev ≫ r.U.Vb ◁ r.R) ▷ Y)) ▷ r.U'.Vb) ⊗≫ r.R ▷ (((X ⊗ r.U.Vb) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Y ⊗ r.U'.Vb)) ⊗≫ ((α_ ((r.B.X ⊗ r.U'.V) ⊗ X) (r.U.Vb ⊗ r.B.X) r.U'.V).hom ≫ ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((α_ r.U.Vb r.B.X r.U'.V).hom ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) ≫ (ρ_ _).hom) ▷ (Y ⊗ r.U'.Vb) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ ((X ⊗ Y) ⊗ r.U'.Vb))) := by
    rw [whisker_exchange]
  have A3 : 𝟙 ((r.U.V ⊗ ((X ⊗ Y) ⊗ r.U.Vb)) ⊗ r.B.X) ⊗≫ (((r.U.V ⊗ X) ⊗ Y) ◁ r.mate ≫ ((r.U.V ⊗ X) ◁ ((λ_ Y).inv ≫ (d.adjoint r.U.ev ≫ r.U.Vb ◁ r.R) ▷ Y)) ▷ r.U'.Vb) ⊗≫ r.R ▷ (((X ⊗ r.U.Vb) ⊗ (r.B.X ⊗ r.U'.V)) ⊗ (Y ⊗ r.U'.Vb)) ⊗≫ ((α_ ((r.B.X ⊗ r.U'.V) ⊗ X) (r.U.Vb ⊗ r.B.X) r.U'.V).hom ≫ ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((α_ r.U.Vb r.B.X r.U'.V).hom ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) ≫ (ρ_ _).hom) ▷ (Y ⊗ r.U'.Vb) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ ((X ⊗ Y) ⊗ r.U'.Vb))) =
      𝟙 ((r.U.V ⊗ ((X ⊗ Y) ⊗ r.U.Vb)) ⊗ r.B.X) ⊗≫ ((r.U.V ⊗ X) ⊗ Y) ◁ r.mate ⊗≫ (r.U.V ◁ ((X ◁ ((λ_ Y).inv ≫ (d.adjoint r.U.ev ≫ r.U.Vb ◁ r.R) ▷ Y)) ▷ r.U'.Vb) ≫ r.R ▷ ((X ⊗ ((r.U.Vb ⊗ (r.B.X ⊗ r.U'.V)) ⊗ Y)) ⊗ r.U'.Vb)) ⊗≫ ((α_ ((r.B.X ⊗ r.U'.V) ⊗ X) (r.U.Vb ⊗ r.B.X) r.U'.V).hom ≫ ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((α_ r.U.Vb r.B.X r.U'.V).hom ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) ≫ (ρ_ _).hom) ▷ (Y ⊗ r.U'.Vb) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ ((X ⊗ Y) ⊗ r.U'.Vb))) := by
    monoidal
  have A4 : 𝟙 ((r.U.V ⊗ ((X ⊗ Y) ⊗ r.U.Vb)) ⊗ r.B.X) ⊗≫ ((r.U.V ⊗ X) ⊗ Y) ◁ r.mate ⊗≫ (r.U.V ◁ ((X ◁ ((λ_ Y).inv ≫ (d.adjoint r.U.ev ≫ r.U.Vb ◁ r.R) ▷ Y)) ▷ r.U'.Vb) ≫ r.R ▷ ((X ⊗ ((r.U.Vb ⊗ (r.B.X ⊗ r.U'.V)) ⊗ Y)) ⊗ r.U'.Vb)) ⊗≫ ((α_ ((r.B.X ⊗ r.U'.V) ⊗ X) (r.U.Vb ⊗ r.B.X) r.U'.V).hom ≫ ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((α_ r.U.Vb r.B.X r.U'.V).hom ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) ≫ (ρ_ _).hom) ▷ (Y ⊗ r.U'.Vb) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ ((X ⊗ Y) ⊗ r.U'.Vb))) =
      𝟙 ((r.U.V ⊗ ((X ⊗ Y) ⊗ r.U.Vb)) ⊗ r.B.X) ⊗≫ ((r.U.V ⊗ (X ⊗ Y)) ◁ r.mate ≫ (r.R ▷ (X ⊗ Y)) ▷ r.U'.Vb) ⊗≫
        ((r.B.X ⊗ r.U'.V) ⊗ X) ◁ ((d.adjoint r.U.ev ≫ r.U.Vb ◁ r.R ≫ r.U.Vb ◁ d.adjoint r.R ≫ r.U.ev) ▷ (Y ⊗ r.U'.Vb)) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ ((X ⊗ Y) ⊗ r.U'.Vb))) := by
    conv_lhs => rw [whisker_exchange]
    monoidal
  rw [A1, A2, A3, A4, r.midnet]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, monoidalComp,
    Linear.comp_smul, Linear.smul_comp, id_whiskerRight, whiskerLeft_id]
  congr 1
  rw [whisker_exchange]
  unfold RuleD.N RuleD.mate
  monoidal

/-- The scalar `κ λ` of a rule is nonzero. -/
theorem κ_ne : ((r.κ * r.U.lam : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (mul_pos r.κ_pos r.U.lam_pos).ne'

/-- The map `N` of a rule at a tensor is the scaled composite of the evaluation and the maps `N` at
    the factors. -/
theorem N_tensor (X Y : C) : r.N (X ⊗ Y) = (((r.κ * r.U.lam : ℝ) : ℂ))⁻¹ •
    (d.adjoint (muE r.U.ev X Y) ▷ r.B.X ≫ (α_ _ _ _).hom ≫ (r.U.V ⊗ (X ⊗ r.U.Vb)) ◁ r.N Y ≫
      (α_ _ _ _).inv ≫ r.N X ▷ (r.U'.V ⊗ (Y ⊗ r.U'.Vb)) ≫ (α_ _ _ _).hom ≫
        r.B.X ◁ muE r.U'.ev X Y) := by
  rw [r.N_tensor_aux, smul_smul, inv_mul_cancel₀ r.κ_ne, one_smul]

/-- `N_r` is natural in the wrapped object. -/
theorem N_natural {X X' : C} (h : X ⟶ X') :
    (r.U.V ◁ (h ▷ r.U.Vb)) ▷ r.B.X ≫ r.N X' = r.N X ≫ r.B.X ◁ (r.U'.V ◁ (h ▷ r.U'.Vb)) := by
  have e1 : (r.U.V ◁ (h ▷ r.U.Vb)) ▷ r.B.X ≫ r.N X' =
      ((r.U.V ◁ (h ▷ r.U.Vb)) ≫ r.R ▷ (X' ⊗ r.U.Vb)) ▷ r.B.X ⊗≫
        (r.B.X ⊗ r.U'.V) ◁ (X' ◁ r.mate) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ (X' ⊗ r.U'.Vb))) := by
    unfold N; monoidal
  rw [e1, whisker_exchange]
  have e2 : ((r.R ▷ (X ⊗ r.U.Vb)) ≫ (r.B.X ⊗ r.U'.V) ◁ (h ▷ r.U.Vb)) ▷ r.B.X ⊗≫
        (r.B.X ⊗ r.U'.V) ◁ (X' ◁ r.mate) ⊗≫ 𝟙 (r.B.X ⊗ (r.U'.V ⊗ (X' ⊗ r.U'.Vb))) =
      (r.R ▷ (X ⊗ r.U.Vb)) ▷ r.B.X ⊗≫
        (r.B.X ⊗ r.U'.V) ◁ (h ▷ (r.U.Vb ⊗ r.B.X) ≫ X' ◁ r.mate) ⊗≫
          𝟙 (r.B.X ⊗ (r.U'.V ⊗ (X' ⊗ r.U'.Vb))) := by
    monoidal
  rw [e2, ← whisker_exchange]
  unfold N
  monoidal

/-- The rule test on a product of presented objects. -/
theorem NMem.tensor {X Y : PObj T} (hX : r.NMem X) (hY : r.NMem Y) : r.NMem (X.tensor Y) := by
  unfold NMem at *
  show Mem ((r.U.F (X.tensor Y)).tensor r.B) (r.B.tensor (r.U'.F (X.tensor Y))) (r.N (X.X ⊗ Y.X))
  rw [r.N_tensor]
  exact Mem.smul _ ((Grading.Mem.whiskerRight' (r.U.mem_mu X Y).adjoint).comp ((Mem.assoc _ _ _).comp
    ((Grading.Mem.whiskerLeft' hY).comp ((Grading.Mem.assoc_inv _ _ _).comp
      ((Grading.Mem.whiskerRight' hX).comp ((Mem.assoc _ _ _).comp
        (Grading.Mem.whiskerLeft' (r.U'.mem_mu X Y))))))))

/-- The rule test at a presented object follows from the rule test at the words of its summands. -/
theorem NMem.of_word (X : PObj T) (h : ∀ i, r.NMem (ofWord T (X.P i))) : r.NMem X := by
  unfold NMem at *
  have e : r.N X.X = ∑ i, (X.w i : ℂ) • ((r.U.V ◁ (X.j i ▷ r.U.Vb)) ▷ r.B.X ≫ r.N (real L (X.P i)) ≫
      r.B.X ◁ (r.U'.V ◁ (d.adjoint (X.j i) ▷ r.U'.Vb))) := by
    have e1 : ∀ i, (r.U.V ◁ (X.j i ▷ r.U.Vb)) ▷ r.B.X ≫ r.N (real L (X.P i)) ≫
        r.B.X ◁ (r.U'.V ◁ (d.adjoint (X.j i) ▷ r.U'.Vb)) =
        r.N X.X ≫ r.B.X ◁ (r.U'.V ◁ ((X.j i ≫ d.adjoint (X.j i)) ▷ r.U'.Vb)) := fun i => by
      rw [← Category.assoc, r.N_natural, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
        ← comp_whiskerRight]
    simp only [e1]
    have e2 : ∑ i, (X.w i : ℂ) • (r.N X.X ≫ r.B.X ◁ (r.U'.V ◁ ((X.j i ≫ d.adjoint (X.j i)) ▷ r.U'.Vb))) =
        r.N X.X ≫ r.B.X ◁ (r.U'.V ◁ ((∑ i, (X.w i : ℂ) • (X.j i ≫ d.adjoint (X.j i))) ▷ r.U'.Vb)) := by
      rw [sum_whiskerRight, whiskerLeft_sum, whiskerLeft_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.whiskerLeft_smul,
        Linear.comp_smul]
    rw [e2, X.iso, id_whiskerRight, whiskerLeft_id, whiskerLeft_id, Category.comp_id]
  rw [e]
  exact Mem.sum _ fun i _ => Mem.smul _ ((Grading.Mem.whiskerRight' (r.U.mem_wrap (Mem.pres X i))).comp
    ((h i).comp (Grading.Mem.whiskerLeft' (r.U'.mem_wrap (Mem.pres_adjoint X i)))))

/-- The identity is a member from the word object of a tensor to the tensor of the word objects. -/
theorem mem_word_tensor (P Q : Word τ) :
    Mem (ofWord T (.tensor P Q)) ((ofWord T P).tensor (ofWord T Q)) (𝟙 _) := fun _ _ => by
  simp only [d.adjoint_id, Category.id_comp, tensorHom_id, id_whiskerRight]
  exact T.id_mem _

/-- The rule test on all words, from the rule test at the unit and the letters. -/
theorem NMem.word (hU : r.NMem (ofWord T .empty)) (hL : ∀ l, r.NMem (ofWord T (.letter l))) :
    ∀ P : Word τ, r.NMem (ofWord T P)
  | .empty => hU
  | .letter l => hL l
  | .tensor P Q => by
    have h := NMem.tensor r (NMem.word hU hL P) (NMem.word hU hL Q)
    unfold NMem at h ⊢
    have h1 := Grading.Mem.whiskerRight' (E := r.B) (r.U.mem_wrap (mem_word_tensor (T := T) P Q))
    have h2 := Grading.Mem.whiskerLeft' (A := r.B) (r.U'.mem_wrap (mem_word_tensor (T := T) P Q).adjoint)
    simp only [id_whiskerRight, whiskerLeft_id, d.adjoint_id] at h1 h2
    simpa only [Category.id_comp, Category.comp_id] using h1.comp (h.comp h2)

/-- **The check of a rule holds for every presented object** (Section 44). -/
theorem NMem.all (hU : r.NMem (ofWord T .empty)) (hL : ∀ l, r.NMem (ofWord T (.letter l)))
    (X : PObj T) : r.NMem X :=
  NMem.of_word r X fun i => NMem.word r hU hL (X.P i)

/-- **Rule application** (Section 44): applying the same rule at matching bare occurrences to the two ends of
an admissible map gives an admissible map. -/
theorem Adm.rule (P Q : GStrand T) {A B₀ : PObj T}
    {f : A.X ⊗ (P.prod (r.U.prod Q)).V ⟶ B₀.X ⊗ (P.prod (r.U.prod Q)).V} (hN : r.NMem Q.pv)
    (hf : (P.prod (r.U.prod Q)).Adm f) :
    (P.prod (r.U'.prod Q)).Adm (A := A.tensor (P.F r.B)) (B := B₀.tensor (P.F r.B)) (r.ruleConj P Q f) := by
  unfold GStrand.Adm at *
  rw [bend_ruleConj]
  exact (Grading.Mem.whiskerRight' hf).comp ((Mem.assoc _ _ _).comp
    ((Grading.Mem.whiskerLeft' (r.mem_Θ P Q hN)).comp (Grading.Mem.assoc_inv _ _ _)))

end RuleD

end SymPlGH.Decision.Spaces.Graded
