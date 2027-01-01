module

public import SymPlGH.Evaluation.Odd.Record.PadIsoRangeLaws
public import SymPlGH.Evaluation.Frames.CopyPoints
public import SymPlGH.Evaluation.Odd.Structure.RangePoints

/-!
# The read points of a code read as the COPY algebra of its atoms commute (Section 15)

Lemma 15.16 (the code of the maximal anchored expectation is spanned by its atoms; in
coordinates the COPY algebra), Lemma 15.16 (an equation holds when it holds at the matching cut).

* `ptMul_isoRangeMul`: on the range of an isometry `b` carrying a product `m_A` to `c m_A`, the product of points
  compressed to the range is `c` times the product of the pulled-back points, carried by `b`;
* `ptMul_isoRangeMul_comm`: hence it is commutative for the COPY algebra;
* `PaddingPresentations.readsL₂_ptMul`: the padding reads the product of two read points as the product of the
  readings;
* `PaddingPresentations.ptMul_comm_of_reads`: **two read points of the range of a code read as the COPY algebra of its
  atoms commute**, the commutativity premise of `RangeFrobenius.exists_grade_idempotents` on the read points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra (isoRangeE isoRangeMul)

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S]
  [MonoidalLinear ℂ S] {D : MonoidalDagger S} {X Z : S}

/-- **The compressed product of two points of the range of an isometry** carrying a product to `c` times it. -/
theorem ptMul_isoRangeMul {b : X ⟶ Z} (hb : b ≫ D.adjoint b = 𝟙 X) {Mc : Z ⊗ Z ⟶ Z} {mA : X ⊗ X ⟶ X} {c : ℂ}
    (hm : (b ⊗ₘ b) ≫ Mc = c • (mA ≫ b)) {x y : 𝟙_ S ⟶ Z} (hx : x ≫ isoRangeE D b = x)
    (hy : y ≫ isoRangeE D b = y) :
    ptMul (isoRangeMul D b Mc) x y = c • (ptMul mA (x ≫ D.adjoint b) (y ≫ D.adjoint b) ≫ b) := by
  have hx' : (x ≫ D.adjoint b) ≫ b = x := by rw [Category.assoc]; exact hx
  have hy' : (y ≫ D.adjoint b) ≫ b = y := by rw [Category.assoc]; exact hy
  have hbE : b ≫ isoRangeE D b = b := by
    unfold isoRangeE
    rw [← Category.assoc, hb, Category.id_comp]
  unfold ptMul isoRangeMul
  have hT : (x ⊗ₘ y) ≫ (isoRangeE D b ⊗ₘ isoRangeE D b) = ((x ≫ D.adjoint b) ⊗ₘ (y ≫ D.adjoint b)) ≫ (b ⊗ₘ b) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hx', hy', hx, hy]
  calc (λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y) ≫ (isoRangeE D b ⊗ₘ isoRangeE D b) ≫ Mc ≫ isoRangeE D b
      = (λ_ (𝟙_ S)).inv ≫ ((x ≫ D.adjoint b) ⊗ₘ (y ≫ D.adjoint b)) ≫ ((b ⊗ₘ b) ≫ Mc) ≫ isoRangeE D b := by
        rw [← Category.assoc (x ⊗ₘ y), hT]
        simp only [Category.assoc]
    _ = c • ((λ_ (𝟙_ S)).inv ≫ ((x ≫ D.adjoint b) ⊗ₘ (y ≫ D.adjoint b)) ≫ mA ≫ b) := by
        rw [hm, Linear.smul_comp, Category.assoc, hbE, Linear.comp_smul, Linear.comp_smul]
    _ = c • ((λ_ (𝟙_ S)).inv ≫ ((x ≫ D.adjoint b) ⊗ₘ (y ≫ D.adjoint b)) ≫ mA) ≫ b := by
        simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra (isoRangeE isoRangeMul)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- A two-sided left reading is preserved along an equality of the outer maps. -/
theorem readsL₂_coord_eq' {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y}
    {φ : X ⟶ Y} {Φ Φ' : Pr.Xo ⟶ Pr'.Xo} (h : ReadsL₂ Pr Pr' φ Φ) (e : Φ = Φ') : ReadsL₂ Pr Pr' φ Φ' := e ▸ h

variable {Z : C} (Pr : PaddingPresentations κ M H Z) (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
  (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g)

/-- The padding reads the inverse left unitor of the unit as that of the coordinates. -/
theorem readsL₂_unitor_inv :
    ReadsL₂ (unit (κ := κ) lc rc) (tensor (unit lc rc) (unit lc rc)) (λ_ (𝟙_ C)).inv (λ_ (𝟙_ Coord)).inv := by
  have hl := readsL₂_adjoint (readsL₂_leftUnitor (unit (κ := κ) lc rc) lc rc)
  rw [d.adjoint_leftUnitor] at hl
  exact readsL₂_coord_eq' hl (Coord.dagger.adjoint_leftUnitor _)

/-- **The padding reads the product of two read points as the product of the readings.** -/
theorem readsL₂_ptMul {m : Z ⊗ Z ⟶ Z} {Mm : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo} (hm : ReadsL₂ (tensor Pr Pr) Pr m Mm)
    {x y : 𝟙_ C ⟶ Z} {X Y : 𝟙_ Coord ⟶ Pr.Xo} (hx : ReadsL₂ (unit lc rc) Pr x X)
    (hy : ReadsL₂ (unit lc rc) Pr y Y) : ReadsL₂ (unit lc rc) Pr (ptMul m x y) (ptMul Mm X Y) :=
  by
  have h1 := readsL₂_unitor_inv (κ := κ) lc rc
  have h2 := readsL₂_tensor hx hy
  have h3 := readsL₂_comp h2 hm
  have h4 := readsL₂_comp h1 h3
  exact h4

variable (G : Type) [Fintype G] [DecidableEq G] {e : Z ⟶ Z} {comp : Z ⊗ Z ⟶ Z}
  {b : Coord.of G ⟶ Pr.Xo} (hb : b ≫ Coord.dagger.adjoint b = 𝟙 _)
  {Mc : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo} {c : ℂ} (hm : (b ⊗ₘ b) ≫ Mc = c • (Coord.copyMul G ≫ b))
  (hE : ReadsL₂ Pr Pr e (isoRangeE Coord.dagger b)) (hC : ReadsL₂ (tensor Pr Pr) Pr comp Mc)

include hb hm hE hC in
/-- **Two read points of the range of a code read as the COPY algebra of its atoms commute.** -/
theorem ptMul_comm_of_reads {x y : 𝟙_ C ⟶ Z} {X Y : 𝟙_ Coord ⟶ Pr.Xo} (hx : ReadsL₂ (unit lc rc) Pr x X)
    (hy : ReadsL₂ (unit lc rc) Pr y Y) (hxe : x ≫ e = x) (hye : y ≫ e = y) :
    ptMul ((e ⊗ₘ e) ≫ comp ≫ e) x y = ptMul ((e ⊗ₘ e) ≫ comp ≫ e) y x := by
  have hmu := readsL₂_isoRangeMul Pr (Coord.copyAlgebra G) hE hC
  have hxE := readsL₂_comp hx hE
  rw [hxe] at hxE
  have hyE := readsL₂_comp hy hE
  rw [hye] at hyE
  have hE2 : isoRangeE Coord.dagger b ≫ isoRangeE Coord.dagger b = isoRangeE Coord.dagger b :=
    FrobeniusAlgebra.isoRangeE_idem hb
  have hxr : (X ≫ isoRangeE Coord.dagger b) ≫ isoRangeE Coord.dagger b = X ≫ isoRangeE Coord.dagger b := by
    rw [Category.assoc, hE2]
  have hyr : (Y ≫ isoRangeE Coord.dagger b) ≫ isoRangeE Coord.dagger b = Y ≫ isoRangeE Coord.dagger b := by
    rw [Category.assoc, hE2]
  have r1 := readsL₂_ptMul Pr lc rc hmu hxE hyE
  have r2 := readsL₂_ptMul Pr lc rc hmu hyE hxE
  have r1' := readsL₂_coord_eq' r1 (ptMul_isoRangeMul hb hm hxr hyr)
  have r2' := readsL₂_coord_eq' r2 ((ptMul_isoRangeMul hb hm hyr hxr).trans (by rw [Coord.ptMul_copyMul_comm G]))
  exact readsL₂_unique r1' r2'

end SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations
