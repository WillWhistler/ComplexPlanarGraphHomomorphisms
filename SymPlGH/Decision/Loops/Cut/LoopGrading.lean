module

public import SymPlGH.Decision.Loops.Cut.Cups
public import SymPlGH.Decision.Loops.Cut.Actual
public import SymPlGH.Decision.Spaces.Pair.CompressLetters
public import SymPlGH.Decision.Spaces.Graded.Wrap
public import SymPlGH.Decision.Spaces.Pair.CompressCentral

/-!
# The grading letters at a simple unit (Section 15)

Section 44 (for each grading letter `s` a bimodule, a conjugate `s̄`, and two cups `c_s : 1 → s s̄`,
`d_s : 1 → s̄ s`, `d_s^* d_s = λ_s I`, `c_s^* c_s = μ_s I` with positive scalars and both snakes checked; for
a positive or negative grading letter `s` a path at `o` realizing the edge word of that letter, its dual as
`s̄`, and any genuine cups in `C`, whose two Grams are positive scalars on `o`), with Theorem 44.4: the graded
test runs in the corner at the simple unit `o`, where the unit is the range of `o`.

* `LetterStrand`: a grading (`Grading`: `s`, `s̄`, `d_s` with `d_s^* d_s = λ_s`) with the second cup `c_s`, the two
  snakes and `c_s^* c_s = μ_s`;
* `snake_restrict`, `snake2_restrict`, `gram_restrict`: the snakes and the Gram through the inclusion of a summand of
  the unit, in any monoidal category;
* `cornerStrand`: **the grading letter in the corner at `o`** of two cups of a pair of ranges absorbed by `o`, with
  both snakes and Grams positive multiples of `o` in the self-adjoint ranges: the cups restricted along the inclusion
  `unitι` of the range of `o` into the unit;
* `CutSetting.PathCups.strand`: the grading letter of a cut path at a simple unit `o_a` with its two cups
  (`LoopLetterFacts.loopLetter`), in the corner at `o_a`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Graded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### The strand data of a grading letter -/

section Strand

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]

/-- **A grading letter with both cups** (Section 44): the grading `s`, `s̄`, `d_s : 1 → s̄ s` with
`d_s^* d_s = λ_s`, the second cup `c_s : 1 → s s̄` with `c_s^* c_s = μ_s`, and both snakes. -/
structure LetterStrand (dK : MonoidalDagger K) where
  g : Grading dK
  cupR : 𝟙_ K ⟶ g.s ⊗ g.sb
  snake : (λ_ g.s).inv ≫ cupR ▷ g.s ≫ (α_ _ _ _).hom ≫ g.s ◁ dK.adjoint g.cup ≫ (ρ_ g.s).hom = 𝟙 g.s
  snake2 : (ρ_ g.sb).inv ≫ g.sb ◁ cupR ≫ (α_ _ _ _).inv ≫ dK.adjoint g.cup ▷ g.sb ≫ (λ_ g.sb).hom = 𝟙 g.sb
  mu : ℝ
  mu_pos : 0 < mu
  cupR_iso : cupR ≫ dK.adjoint cupR = (mu : ℂ) • 𝟙 _

/-- **The unit as a grading letter** (an example of `LetterStrand`): `s = s̄ = 1` with both cups the unitor. -/
def LetterStrand.unit (dK : MonoidalDagger K) : LetterStrand dK where
  g :=
    { s := 𝟙_ K
      sb := 𝟙_ K
      cup := (λ_ (𝟙_ K)).inv
      lam := 1
      lam_pos := one_pos
      cup_iso := by
        rw [SymPlGH.Decision.Spaces.Graded.adjoint_leftUnitor_inv dK, Iso.inv_hom_id, Complex.ofReal_one,
          one_smul] }
  cupR := (λ_ (𝟙_ K)).inv
  snake := by
    simp only [SymPlGH.Decision.Spaces.Graded.adjoint_leftUnitor_inv dK]
    monoidal
  snake2 := by
    simp only [SymPlGH.Decision.Spaces.Graded.adjoint_leftUnitor_inv dK]
    monoidal
  mu := 1
  mu_pos := one_pos
  cupR_iso := by
    show (λ_ (𝟙_ K)).inv ≫ dK.adjoint (λ_ (𝟙_ K)).inv = ((1 : ℝ) : ℂ) • 𝟙 (𝟙_ K)
    rw [SymPlGH.Decision.Spaces.Graded.adjoint_leftUnitor_inv dK, Iso.inv_hom_id, Complex.ofReal_one,
      one_smul]

end Strand

/-! ### Snakes and Grams through a summand of the unit -/

section General

variable {K : Type*} [Category K] [MonoidalCategory K]

/-- The first snake through the inclusion `ι` of a summand `U` of the unit with `ι^* ι = e`. -/
theorem snake_restrict {U A B : K} (ι : U ⟶ 𝟙_ K) (ιd : 𝟙_ K ⟶ U) (e : 𝟙_ K ⟶ 𝟙_ K) (he : ιd ≫ ι = e)
    (c : 𝟙_ K ⟶ A ⊗ B) (rd : B ⊗ A ⟶ 𝟙_ K) (rdι : B ⊗ A ⟶ U) (hrdι : rdι = rd ≫ ιd)
    (hc : e ≫ c = c) (hr : rd ≫ e = rd)
    (zag : c ▷ A ≫ (α_ A B A).hom ≫ A ◁ rd = (λ_ A).hom ≫ (ρ_ A).inv) :
    ((λ_ A).inv ≫ ιd ▷ A) ≫ (ι ≫ c) ▷ A ≫ (α_ A B A).hom ≫ A ◁ rdι ≫ (A ◁ ι ≫ (ρ_ A).hom) = 𝟙 A := by
  subst hrdι
  have h1 : ιd ▷ A ≫ (ι ≫ c) ▷ A = c ▷ A := by
    rw [← comp_whiskerRight, ← Category.assoc, he, hc]
  have h2 : A ◁ (rd ≫ ιd) ≫ A ◁ ι = A ◁ rd := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, he, hr]
  calc ((λ_ A).inv ≫ ιd ▷ A) ≫ (ι ≫ c) ▷ A ≫ (α_ A B A).hom ≫ A ◁ (rd ≫ ιd) ≫ (A ◁ ι ≫ (ρ_ A).hom)
      = (λ_ A).inv ≫ (c ▷ A ≫ (α_ A B A).hom ≫ A ◁ rd) ≫ (ρ_ A).hom := by
        simp only [Category.assoc]
        rw [reassoc_of% h1, reassoc_of% h2]
    _ = 𝟙 A := by
        rw [zag]
        simp

/-- The second snake through the inclusion `ι` of a summand `U` of the unit with `ι^* ι = e`. -/
theorem snake2_restrict {U A B : K} (ι : U ⟶ 𝟙_ K) (ιd : 𝟙_ K ⟶ U) (e : 𝟙_ K ⟶ 𝟙_ K) (he : ιd ≫ ι = e)
    (c : 𝟙_ K ⟶ A ⊗ B) (rd : B ⊗ A ⟶ 𝟙_ K) (rdι : B ⊗ A ⟶ U) (hrdι : rdι = rd ≫ ιd)
    (hc : e ≫ c = c) (hr : rd ≫ e = rd)
    (zig : B ◁ c ≫ (α_ B A B).inv ≫ rd ▷ B = (ρ_ B).hom ≫ (λ_ B).inv) :
    ((ρ_ B).inv ≫ B ◁ ιd) ≫ B ◁ (ι ≫ c) ≫ (α_ B A B).inv ≫ rdι ▷ B ≫ (ι ▷ B ≫ (λ_ B).hom) = 𝟙 B := by
  subst hrdι
  have h1 : B ◁ ιd ≫ B ◁ (ι ≫ c) = B ◁ c := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, he, hc]
  have h2 : (rd ≫ ιd) ▷ B ≫ ι ▷ B = rd ▷ B := by
    rw [← comp_whiskerRight, Category.assoc, he, hr]
  calc ((ρ_ B).inv ≫ B ◁ ιd) ≫ B ◁ (ι ≫ c) ≫ (α_ B A B).inv ≫ (rd ≫ ιd) ▷ B ≫ (ι ▷ B ≫ (λ_ B).hom)
      = (ρ_ B).inv ≫ (B ◁ c ≫ (α_ B A B).inv ≫ rd ▷ B) ≫ (λ_ B).hom := by
        simp only [Category.assoc]
        rw [reassoc_of% h1, reassoc_of% h2]
    _ = 𝟙 B := by
        rw [zig]
        simp

variable [Preadditive K] [Linear ℂ K]

/-- The Gram through the inclusion `ι` of a summand `U` of the unit with `ι ι^* = 1` and `ι^* ι = e`. -/
theorem gram_restrict {U Y : K} (ι : U ⟶ 𝟙_ K) (ιd : 𝟙_ K ⟶ U) (e : 𝟙_ K ⟶ 𝟙_ K) (he : ιd ≫ ι = e)
    (hι : ι ≫ ιd = 𝟙 U) (r : 𝟙_ K ⟶ Y) (rd : Y ⟶ 𝟙_ K) (rdι : Y ⟶ U) (hrdι : rdι = rd ≫ ιd) (lam : ℂ)
    (hg : r ≫ rd = lam • e) : (ι ≫ r) ≫ rdι = lam • 𝟙 U := by
  subst hrdι
  calc (ι ≫ r) ≫ rd ≫ ιd = ι ≫ (r ≫ rd) ≫ ιd := by simp only [Category.assoc]
    _ = lam • (ι ≫ (ιd ≫ ι) ≫ ιd) := by rw [hg, ← he, Linear.smul_comp, Linear.comp_smul]
    _ = lam • 𝟙 U := by
        rw [← Category.assoc, ← Category.assoc, hι, Category.id_comp, hι]

end General

/-! ### The grading letter in the corner -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C}
  [ho : Fact (UnitProj d o)]

/-- The left unitor of the corner, inverted, through the inclusion of the unit. -/
alias cornerLeftUnitor_inv := SymPlGH.Decision.Spaces.Pair.corner_leftUnitor_inv'

/-- The right unitor of the corner, inverted, through the inclusion of the unit. -/
alias cornerRightUnitor_inv := SymPlGH.Decision.Spaces.Pair.corner_rightUnitor_inv'

/-- A map out of the unit into a product of corner objects is supported on `o`. -/
theorem unitK_comp_corner (A B : Corner d o) (f : 𝟙_ (TargetRanges d) ⟶ A.obj ⊗ B.obj) :
    unitK d o ≫ f = f := by
  rw [← lact_unit (unitK d o), lact_natural, lact_tensor, lact_corner A, id_whiskerRight, Category.comp_id]

/-- **The grading letter in the corner at `o`** (Section 44): two cups `c : 1 → A B`, `r : 1 → B A` of
ranges absorbed by `o`, with both snakes and Grams positive multiples of `o`, restricted along the inclusion of the
range of `o`, give a grading `s = A`, `s̄ = B`, `d_s = r`, `c_s = c` of the corner with both snakes. -/
def cornerStrand {A B : Corner d o} (c : 𝟙_ (TargetRanges d) ⟶ A.obj ⊗ B.obj)
    (r : 𝟙_ (TargetRanges d) ⟶ B.obj ⊗ A.obj)
    (zig : B.obj ◁ c ≫ (α_ _ _ _).inv ≫ (DaggerKaroubi.monoidalDagger d).adjoint r ▷ B.obj =
      (ρ_ _).hom ≫ (λ_ _).inv)
    (zag : c ▷ A.obj ≫ (α_ _ _ _).hom ≫ A.obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint r =
      (λ_ _).hom ≫ (ρ_ _).inv)
    (mu lam : ℝ) (hmu : 0 < mu) (hlam : 0 < lam)
    (gram_c : c ≫ (DaggerKaroubi.monoidalDagger d).adjoint c = (mu : ℂ) • unitK d o)
    (gram_r : r ≫ (DaggerKaroubi.monoidalDagger d).adjoint r = (lam : ℂ) • unitK d o) :
    LetterStrand (Corner.dagger (d := d) (o := o)) where
  g :=
    { s := A
      sb := B
      cup := ObjectProperty.homMk (unitι o ≫ r)
      lam := lam
      lam_pos := hlam
      cup_iso := by
        apply ObjectProperty.hom_ext
        exact gram_restrict (unitι o) ((DaggerKaroubi.monoidalDagger d).adjoint (unitι o)) (unitK d o)
          unitι_proj unitι_iso r ((DaggerKaroubi.monoidalDagger d).adjoint r) _
          ((DaggerKaroubi.monoidalDagger d).adjoint_comp _ _) (lam : ℂ) gram_r }
  cupR := ObjectProperty.homMk (unitι o ≫ c)
  snake := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom]
    rw [cornerLeftUnitor_inv, corner_rightUnitor]
    have hr : (DaggerKaroubi.monoidalDagger d).adjoint r ≫ unitK d o =
        (DaggerKaroubi.monoidalDagger d).adjoint r := by
      rw [← unitK_adjoint (d := d) (o := o), ← (DaggerKaroubi.monoidalDagger d).adjoint_comp,
        unitK_comp_corner B A r]
    exact snake_restrict (unitι o) ((DaggerKaroubi.monoidalDagger d).adjoint (unitι o)) (unitK d o)
      unitι_proj c ((DaggerKaroubi.monoidalDagger d).adjoint r) _
      ((DaggerKaroubi.monoidalDagger d).adjoint_comp _ _) (unitK_comp_corner A B c) hr zag
  snake2 := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom]
    rw [cornerRightUnitor_inv, corner_leftUnitor]
    have hr : (DaggerKaroubi.monoidalDagger d).adjoint r ≫ unitK d o =
        (DaggerKaroubi.monoidalDagger d).adjoint r := by
      rw [← unitK_adjoint (d := d) (o := o), ← (DaggerKaroubi.monoidalDagger d).adjoint_comp,
        unitK_comp_corner B A r]
    exact snake2_restrict (unitι o) ((DaggerKaroubi.monoidalDagger d).adjoint (unitι o)) (unitK d o)
      unitι_proj c ((DaggerKaroubi.monoidalDagger d).adjoint r) _
      ((DaggerKaroubi.monoidalDagger d).adjoint_comp _ _) (unitK_comp_corner A B c) hr zig
  mu := mu
  mu_pos := hmu
  cupR_iso := by
    apply ObjectProperty.hom_ext
    exact gram_restrict (unitι o) ((DaggerKaroubi.monoidalDagger d).adjoint (unitι o)) (unitK d o)
      unitι_proj unitι_iso c ((DaggerKaroubi.monoidalDagger d).adjoint c) _
      ((DaggerKaroubi.monoidalDagger d).adjoint_comp _ _) (mu : ℂ) gram_c

/-! ### The grading letter of a cut path -/

namespace CutSetting

variable {g : LoopGraph} (S : CutSetting g d)

/-- A nonempty path fitting from the simple unit `o_a` is fixed by its left action. -/
theorem path_lact_of_fits {a b : Fin S.m} (X : List (Tok S.m S.Γ)) (hX : S.FitsFrom a b X) (hX0 : X ≠ []) :
    lact (unitK d (S.o a)) (S.path X) = 𝟙 _ := by
  cases X with
  | nil => exact absurd rfl hX0
  | cons t X' =>
    have ht : t.lu = a := hX.1
    rw [← ht]
    exact S.path_cons_lact t X'

/-- **A nonempty cut path from a simple unit to itself as an object of the corner** at that unit. -/
def pathCorner (a : Fin S.m) [Fact (UnitProj d (S.o a))] (X : List (Tok S.m S.Γ)) (hX : S.FitsFrom a a X)
    (hX0 : X ≠ []) : Corner d (S.o a) :=
  ⟨S.path X, absorbs_of_lact (S.path_lact_of_fits X hX hX0) (S.path_ract X hX hX0)⟩

/-- The dual of a nonempty token word is nonempty. -/
theorem dualW_ne_nil {X : List (Tok S.m S.Γ)} (hX0 : X ≠ []) : dualW Tok.dual X ≠ [] := fun h =>
  hX0 (List.eq_nil_of_length_eq_zero (by rw [← length_dualW Tok.dual X, h]; rfl))

/-- **The grading letter of a cut path at a simple unit** (Section 44): `s` the path, `s̄` its reversed
dual path, `d_s`, `c_s` its two cups (`PathCups`), in the corner at the unit. -/
def PathCups.strand {a : Fin S.m} [Fact (UnitProj d (S.o a))] {X : List (Tok S.m S.Γ)} (P : S.PathCups a X)
    (hX : S.FitsFrom a a X) (hX0 : X ≠ []) : LetterStrand (Corner.dagger (d := d) (o := S.o a)) :=
  cornerStrand (A := S.pathCorner a X hX hX0)
    (B := S.pathCorner a (dualW Tok.dual X) (CutSetting.fits_dualW X hX) (S.dualW_ne_nil hX0))
    P.c P.r P.zig P.zag P.μ P.lam P.μ_pos P.lam_pos P.gram_c P.gram_r

end CutSetting

end SymPlGH.Decision.Loops.Cut
