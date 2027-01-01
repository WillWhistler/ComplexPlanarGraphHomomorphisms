module

public import SymPlGH.Evaluation.Odd.Record.PadReadPoints

/-!
# The grade points of a code read by a padding (Section 15)

Lemma 15.16 (the code of the maximal anchored expectation is spanned by its atoms),
Lemma 15.17 (the grade points of the codes; the diagonal ideals are spanned by the splits of
the units in the grades).

For padded presentations `Pr` of an object `Z` and a projection `e` of `Z`:

* `PaddingPresentations.readPoints`: **the read points of the range of `e`**, the points `x` with `x e = x` read by
  the padding, a subspace;
* `mem_readPoints_unit`, `ptMul_mem_readPoints`, `conj_mem_readPoints`: the read points contain a read unit in the
  range, are closed under a read product landing in the range, and under the conjugate points `η L_x†`;
* `PaddingPresentations.exists_read_grade_idempotents`: **for a range Frobenius algebra whose product and unit are
  read, commutative on the read points, with a definite dagger and finite-dimensional points, the read points have
  minimal idempotents summing to the unit**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S]
  [MonoidalLinear ℂ S] {A : S}

/-- The product of points for a multiple of a product is the multiple of the product of points. -/
theorem ptMul_smul_hom (c : ℂ) (m : A ⊗ A ⟶ A) (x y : 𝟙_ S ⟶ A) : ptMul (c • m) x y = c • ptMul m x y := by
  unfold ptMul
  rw [Linear.comp_smul, Linear.comp_smul]

/-- Commuting points for a product commute for its multiples. -/
theorem ptMul_comm_smul (c : ℂ) {m : A ⊗ A ⟶ A} {x y : 𝟙_ S ⟶ A} (h : ptMul m x y = ptMul m y x) :
    ptMul (c • m) x y = ptMul (c • m) y x := by
  rw [ptMul_smul_hom, ptMul_smul_hom, h]

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- The zero map is read as zero. -/
theorem readsL₂_zero_zero {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y} :
    ReadsL₂ Pr Pr' (0 : X ⟶ Y) 0 := by
  intro A
  simp only [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero, map_zero,
    Limits.zero_comp, Limits.comp_zero]

variable {Z : C} (Pr : PaddingPresentations κ M H Z) (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
  (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g)

/-- **The read points of the range of a projection** `e`: the points `x` with `x e = x` read by the padding. -/
def readPoints (e : Z ⟶ Z) : Submodule ℂ (𝟙_ C ⟶ Z) where
  carrier := {x | x ≫ e = x ∧ ∃ X : 𝟙_ Coord ⟶ Pr.Xo, ReadsL₂ (unit lc rc) Pr x X}
  add_mem' := by
    rintro x y ⟨hx, X, hX⟩ ⟨hy, Y, hY⟩
    exact ⟨by rw [Preadditive.add_comp, hx, hy], X + Y, readsL₂_add hX hY⟩
  zero_mem' := ⟨Limits.zero_comp, 0, readsL₂_zero_zero⟩
  smul_mem' := by
    rintro c x ⟨hx, X, hX⟩
    exact ⟨by rw [Linear.smul_comp, hx], c • X, readsL₂_smul c hX⟩

/-- A read point in the range is a read point. -/
theorem mem_readPoints_unit {e : Z ⟶ Z} {u : 𝟙_ C ⟶ Z} (he : u ≫ e = u) {U : 𝟙_ Coord ⟶ Pr.Xo}
    (hu : ReadsL₂ (unit lc rc) Pr u U) : u ∈ readPoints Pr lc rc e := ⟨he, U, hu⟩

/-- **The product of two read points is a read point**, for a read product landing in the range. -/
theorem ptMul_mem_readPoints {e : Z ⟶ Z} {m : Z ⊗ Z ⟶ Z} (hme : m ≫ e = m) {Mm : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo}
    (hm : ReadsL₂ (tensor Pr Pr) Pr m Mm) {x y : 𝟙_ C ⟶ Z} (hx : x ∈ readPoints Pr lc rc e)
    (hy : y ∈ readPoints Pr lc rc e) : ptMul m x y ∈ readPoints Pr lc rc e := by
  obtain ⟨-, X, hX⟩ := hx
  obtain ⟨-, Y, hY⟩ := hy
  refine ⟨?_, ptMul Mm X Y, readsL₂_ptMul Pr lc rc hm hX hY⟩
  unfold ptMul
  simp only [Category.assoc, hme]

/-- The inverse left unitor of a padded object is read as that of the coordinates. -/
theorem readsL₂_leftUnitor_inv' :
    ReadsL₂ Pr (tensor (unit lc rc) Pr) (λ_ Z).inv (λ_ Pr.Xo).inv := by
  have hl := readsL₂_adjoint (readsL₂_leftUnitor Pr lc rc)
  rw [d.adjoint_leftUnitor] at hl
  exact readsL₂_coord_eq' hl (Coord.dagger.adjoint_leftUnitor _)

/-- **The left multiplication by a read point is read.** -/
theorem readsL₂_ptAct {m : Z ⊗ Z ⟶ Z} {Mm : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo} (hm : ReadsL₂ (tensor Pr Pr) Pr m Mm)
    {x : 𝟙_ C ⟶ Z} {X : 𝟙_ Coord ⟶ Pr.Xo} (hx : ReadsL₂ (unit lc rc) Pr x X) :
    ReadsL₂ Pr Pr (ptAct m x) (ptAct Mm X) := by
  have h1 := readsL₂_leftUnitor_inv' Pr lc rc
  have h2 := readsL₂_whiskerRight Pr hx
  have h3 := readsL₂_comp h2 hm
  have h4 := readsL₂_comp h1 h3
  exact h4

/-- **The conjugate point `η L_x†` of a read point is a read point**, for a read product and a read unit, with the
product seeing only the range of the self-adjoint projection `e` on its right leg. -/
theorem conj_mem_readPoints {e : Z ⟶ Z} (hea : d.adjoint e = e) {m : Z ⊗ Z ⟶ Z} (hem : (Z ◁ e) ≫ m = m)
    {Mm : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo} (hm : ReadsL₂ (tensor Pr Pr) Pr m Mm) {η : 𝟙_ C ⟶ Z} {U : 𝟙_ Coord ⟶ Pr.Xo}
    (hη : ReadsL₂ (unit lc rc) Pr η U) {x : 𝟙_ C ⟶ Z} (hx : x ∈ readPoints Pr lc rc e) :
    η ≫ d.adjoint (ptAct m x) ∈ readPoints Pr lc rc e := by
  obtain ⟨-, X, hX⟩ := hx
  have hA := readsL₂_adjoint (readsL₂_ptAct Pr lc rc hm hX)
  refine ⟨?_, U ≫ Coord.dagger.adjoint (ptAct Mm X), readsL₂_comp hη hA⟩
  have hLe : e ≫ ptAct m x = ptAct m x := by
    unfold ptAct
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← Category.assoc (𝟙_ C ◁ e),
      whisker_exchange, Category.assoc, hem]
  have h := congrArg d.adjoint hLe
  rw [d.adjoint_comp, hea] at h
  rw [Category.assoc, h]

/-- **The grade points of a code read by a padding**: for a range Frobenius algebra `B` on `Z` whose product and unit
are read, commutative on the read points of its range, with a definite dagger and finite-dimensional points, the read
points of the range have minimal idempotents summing to the unit. -/
theorem exists_read_grade_idempotents (B : RangeFrobenius d Z) {Mm : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo}
    (hm : ReadsL₂ (tensor Pr Pr) Pr B.mul Mm) {U : 𝟙_ Coord ⟶ Pr.Xo} (hu : ReadsL₂ (unit lc rc) Pr B.unit U)
    (hcomm : ∀ x ∈ readPoints Pr lc rc B.e, ∀ y ∈ readPoints Pr lc rc B.e, ptMul B.mul x y = ptMul B.mul y x)
    (hdef : ∀ f : Z ⟶ Z, f ≫ d.adjoint f = 0 → f = 0) [FiniteDimensional ℂ (𝟙_ C ⟶ Z)] :
    ∃ (k : ℕ) (e : Fin k → (𝟙_ C ⟶ Z)), (∀ i, e i ∈ readPoints Pr lc rc B.e) ∧ ∑ i, e i = B.unit ∧
      (∀ i j, i ≠ j → ptMul B.mul (e i) (e j) = 0) ∧ (∀ i, ptMul B.mul (e i) (e i) = e i) ∧ (∀ i, e i ≠ 0) ∧
      ∀ i, ∀ x ∈ readPoints Pr lc rc B.e, ∃ c : ℂ, ptMul B.mul (e i) x = c • e i :=
  B.exists_grade_idempotents (fun _ hx => by exact hx.1) (mem_readPoints_unit Pr lc rc B.unit_supp hu)
    (fun _ hx _ hy => ptMul_mem_readPoints Pr lc rc B.mul_proj hm hx hy) hcomm
    (fun _ hx => conj_mem_readPoints Pr lc rc B.e_adj B.whiskerLeft_mul hm hu hx) hdef

end SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations
