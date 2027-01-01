module

public import SymPlGH.Evaluation.Odd.Record.PadRestrict
public import SymPlGH.Evaluation.Odd.Structure.IsoRangeFrobenius

/-!
# The laws of a code read as a Frobenius algebra carried onto a range (Lemma 15.16)

Section 15 (the bundle of a lifted maximal code is an even braided-commutative special dagger Frobenius
algebra), Lemma 15.16 (an equation between such lifted maps holds when it holds at the matching cut).

For padded presentations `Pr` of an object `Z`, maps `e : Z → Z`, `comp : Z ⊗ Z → Z`, `u : 1 → Z` read as the range
projection `b^* b` of an isometry `b : A → Z_o` of coordinates, as `M_c`, and as `U_c`, where `A` is a special dagger
Frobenius algebra of coordinates with `(b ⊗ b) M_c = c m_A b` and `U_c = c' η_A b`, `c c' = 1`: the compressed product
`mu = (e ⊗ e) comp e` is read as the compression of `M_c` (`readsL₂_isoRangeMul`), and **`e`, `mu`, `u` satisfy the
laws of a special dagger Frobenius algebra on the range of `e`**, cut by `e` on the passive legs
(`isoRangeReads_e_idem`, …, `isoRangeReads_frobenius`): each law holds for the readings by
`FrobeniusAlgebra.isoRangeMul_*`, and the reading determines the map (`readsL₂_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra (isoRangeE isoRangeMul)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

private theorem readsL₂_coord_eq {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y}
    {φ : X ⟶ Y} {Φ Φ' : Pr.Xo ⟶ Pr'.Xo} (h : ReadsL₂ Pr Pr' φ Φ) (e : Φ = Φ') : ReadsL₂ Pr Pr' φ Φ' := e ▸ h

variable {Z : C} (Pr : PaddingPresentations κ M H Z) (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
  (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g)
  {e : Z ⟶ Z} {comp : Z ⊗ Z ⟶ Z} {u : 𝟙_ C ⟶ Z}
  (A : FrobeniusAlgebra Coord.dagger) {b : A.obj ⟶ Pr.Xo} (hb : b ≫ Coord.dagger.adjoint b = 𝟙 A.obj)
  {Mc : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo} {c : ℂ} (hm : (b ⊗ₘ b) ≫ Mc = c • (A.mul ≫ b))
  (hE : ReadsL₂ Pr Pr e (isoRangeE Coord.dagger b)) (hC : ReadsL₂ (tensor Pr Pr) Pr comp Mc)

include hE hC in
/-- **The compressed product is read as the compression of the reading.** -/
theorem readsL₂_isoRangeMul :
    ReadsL₂ (tensor Pr Pr) Pr ((e ⊗ₘ e) ≫ comp ≫ e) (isoRangeMul Coord.dagger b Mc) := by
  have h := readsL₂_comp (readsL₂_tensor hE hE) (readsL₂_comp hC hE)
  exact h

include hb hE in
/-- The read range projection is idempotent. -/
theorem isoRangeReads_e_idem : e ≫ e = e :=
  readsL₂_unique (readsL₂_coord_eq (readsL₂_comp hE hE) (FrobeniusAlgebra.isoRangeE_idem hb)) hE

include hE in
/-- The read range projection is self-adjoint. -/
theorem isoRangeReads_e_adj : d.adjoint e = e :=
  readsL₂_unique (readsL₂_coord_eq (readsL₂_adjoint hE) (FrobeniusAlgebra.isoRangeE_adj b)) hE

include hb hm hE hC in
/-- The product carried onto the range absorbs the range projection. -/
theorem isoRangeReads_mul_proj : ((e ⊗ₘ e) ≫ comp ≫ e) ≫ e = (e ⊗ₘ e) ≫ comp ≫ e :=
  readsL₂_unique (readsL₂_coord_eq (readsL₂_comp (readsL₂_isoRangeMul Pr A hE hC) hE)
    (FrobeniusAlgebra.isoRangeMul_proj A hb hm)) (readsL₂_isoRangeMul Pr A hE hC)

include hb hm hE hC in
/-- The product carried onto the range absorbs `e ⊗ e` on the input. -/
theorem isoRangeReads_tensor_mul : (e ⊗ₘ e) ≫ (e ⊗ₘ e) ≫ comp ≫ e = (e ⊗ₘ e) ≫ comp ≫ e :=
  readsL₂_unique (readsL₂_coord_eq (readsL₂_comp (readsL₂_tensor hE hE) (readsL₂_isoRangeMul Pr A hE hC))
    (FrobeniusAlgebra.tensor_isoRangeMul A hb hm)) (readsL₂_isoRangeMul Pr A hE hC)

include hb hm hE hC in
/-- The product carried onto the range is associative. -/
theorem isoRangeReads_assoc :
    (((e ⊗ₘ e) ≫ comp ≫ e) ⊗ₘ e) ≫ (e ⊗ₘ e) ≫ comp ≫ e =
      (α_ Z Z Z).hom ≫ (e ⊗ₘ ((e ⊗ₘ e) ≫ comp ≫ e)) ≫ (e ⊗ₘ e) ≫ comp ≫ e := by
  have hmu := readsL₂_isoRangeMul Pr A hE hC
  have l := readsL₂_comp (readsL₂_tensor hmu hE) hmu
  have r := readsL₂_comp (readsL₂_assoc Pr Pr Pr) (readsL₂_comp (readsL₂_tensor hE hmu) hmu)
  exact readsL₂_unique (readsL₂_coord_eq l (FrobeniusAlgebra.isoRangeMul_assoc A hb hm)) r

include hb hm hE hC in
/-- The product carried onto the range is special up to the scalar `|c|²`. -/
theorem isoRangeReads_special :
    d.adjoint ((e ⊗ₘ e) ≫ comp ≫ e) ≫ (e ⊗ₘ e) ≫ comp ≫ e = (starRingEnd ℂ c * c) • e := by
  have hmu := readsL₂_isoRangeMul Pr A hE hC
  have l := readsL₂_comp (readsL₂_adjoint hmu) hmu
  exact readsL₂_unique (readsL₂_coord_eq l (FrobeniusAlgebra.isoRangeMul_special A hb hm)) (readsL₂_smul _ hE)

include hb hm hE hC in
/-- The product carried onto the range satisfies the Frobenius law. -/
theorem isoRangeReads_frobenius :
    (e ⊗ₘ d.adjoint ((e ⊗ₘ e) ≫ comp ≫ e)) ≫ (α_ Z Z Z).inv ≫ (((e ⊗ₘ e) ≫ comp ≫ e) ⊗ₘ e) =
      ((e ⊗ₘ e) ≫ comp ≫ e) ≫ d.adjoint ((e ⊗ₘ e) ≫ comp ≫ e) := by
  have hmu := readsL₂_isoRangeMul Pr A hE hC
  have l := readsL₂_comp (readsL₂_tensor hE (readsL₂_adjoint hmu))
    (readsL₂_comp (readsL₂_assoc_inv Pr Pr Pr) (readsL₂_tensor hmu hE))
  have r := readsL₂_comp hmu (readsL₂_adjoint hmu)
  exact readsL₂_unique (readsL₂_coord_eq l (FrobeniusAlgebra.isoRangeMul_frobenius A hb hm)) r

variable {Uc : 𝟙_ Coord ⟶ Pr.Xo} {c' : ℂ} (hu : Uc = c' • (A.unit ≫ b)) (hU : ReadsL₂ (unit lc rc) Pr u Uc)

include hb hm hu hU hE in
/-- The unit carried onto the range is fixed by the range projection. -/
theorem isoRangeReads_unit_proj : u ≫ e = u :=
  readsL₂_unique (readsL₂_coord_eq (readsL₂_comp hU hE) (FrobeniusAlgebra.isoRange_unit_proj A hb hm hu)) hU

variable (hcc : c * c' = 1)

include hb hm hu hU hE hC hcc in
/-- The carried unit is a left unit for the carried product. -/
theorem isoRangeReads_unit_mul : (λ_ Z).inv ≫ (u ⊗ₘ e) ≫ (e ⊗ₘ e) ≫ comp ≫ e = e := by
  have hmu := readsL₂_isoRangeMul Pr A hE hC
  have hl := readsL₂_adjoint (readsL₂_leftUnitor Pr lc rc)
  rw [d.adjoint_leftUnitor] at hl
  have l := readsL₂_comp (readsL₂_coord_eq hl (Coord.dagger.adjoint_leftUnitor Pr.Xo))
    (readsL₂_comp (readsL₂_tensor hU hE) hmu)
  exact readsL₂_unique (readsL₂_coord_eq l (FrobeniusAlgebra.isoRange_unit_mul A hb hm hu hcc)) hE

include hb hm hu hU hE hC hcc in
/-- The carried unit is a right unit for the carried product. -/
theorem isoRangeReads_mul_unit : (ρ_ Z).inv ≫ (e ⊗ₘ u) ≫ (e ⊗ₘ e) ≫ comp ≫ e = e := by
  have hmu := readsL₂_isoRangeMul Pr A hE hC
  have hr := readsL₂_adjoint (readsL₂_rightUnitor Pr lc rc)
  rw [d.adjoint_rightUnitor] at hr
  have l := readsL₂_comp (readsL₂_coord_eq hr (Coord.dagger.adjoint_rightUnitor Pr.Xo))
    (readsL₂_comp (readsL₂_tensor hE hU) hmu)
  exact readsL₂_unique (readsL₂_coord_eq l (FrobeniusAlgebra.isoRange_mul_unit A hb hm hu hcc)) hE

end SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations
