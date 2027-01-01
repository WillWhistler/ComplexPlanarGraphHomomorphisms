module

public import SymPlGH.Core.Finite.FinitePositiveVectorSpectrum

/-!
# The positive masked annulus

The outer and inner boundary lists have the same cyclic order.
Each sector touches two neighbours on each list, and each masked
radial colour connects a matched outer and inner site.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH

open Matrix
open scoped Classical Matrix BigOperators ComplexOrder ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J]

/-- Conjugate the odd positions of the ordered four-leg word. -/
def alternatingEntry (i : Fin 4) (z : ℂ) : ℂ :=
  if Even i.val then z else star z

/-- The alternating four-leg star in the original row coordinates. -/
def alternatingFourStar (H : Matrix I J ℂ) (a : Fin 4 → I) : ℂ :=
  ∑ j : J, ∏ i : Fin 4, alternatingEntry i (H (a i) j)

/-- The two incident edges on one boundary of a sector. -/
def annulusSector (H : Matrix I J ℂ) (a : Fin 4 → I) (i : Fin 4) (j : J) : ℂ :=
  H (a i) j * star (H (a (i+1)) j)

/-- The signed edge at one end of the masked radial column. -/
def annulusRadial (H : Matrix I J ℂ) (a : Fin 4 → I) (i : Fin 4) (j : J) : ℂ :=
  alternatingEntry i (H (a i) j)

/-- Fix the four sector colours and four masked radial colours. -/
def maskedAnnulusColumns (H : Matrix I J ℂ) (S : Finset J) :
    Matrix (Fin 4 → I) ((Fin 4 → J) × (Fin 4 → S)) ℂ :=
  fun a (s,k) =>
    (∏ i, annulusSector H a i (s i)) * ∏ i, annulusRadial H a i (k i).val

/-- The two boundary copies of the annulus form a positive Gram. -/
def maskedAnnulusGram (H : Matrix I J ℂ) (S : Finset J) : Matrix (Fin 4 → I) (Fin 4 → I) ℂ :=
  maskedAnnulusColumns H S * (maskedAnnulusColumns H S)ᴴ

/-- The masked annulus Gram matrix is positive semidefinite. -/
theorem maskedAnnulusGram_posSemidef (H : Matrix I J ℂ) (S : Finset J) :
    (maskedAnnulusGram H S).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (maskedAnnulusColumns H S)

omit [Fintype I] in
/-- The masked annulus Gram entry at `(a, z)` is the product over the four sectors of the full
    sector overlaps times the product over the four radii of the overlaps restricted to `S`. -/
theorem maskedAnnulusGram_apply (H : Matrix I J ℂ) (S : Finset J) (a z : Fin 4 → I) :
    maskedAnnulusGram H S a z =
      (∏ i : Fin 4, ∑ j : J,
        annulusSector H a i j * star (annulusSector H z i j)) *
      ∏ i : Fin 4, ∑ j : S, annulusRadial H a i j.val * star (annulusRadial H z i j.val) := by
  let sector (i : Fin 4) (j : J) := annulusSector H a i j * star (annulusSector H z i j)
  let radial (i : Fin 4) (j : S) := annulusRadial H a i j.val * star (annulusRadial H z i j.val)
  unfold maskedAnnulusGram
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  calc
    _ = ∑ s : Fin 4 → J, ∑ k : Fin 4 → S, (∏ i, sector i (s i)) * ∏ i, radial i (k i) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro k _
      simp only [maskedAnnulusColumns,Matrix.conjTranspose_apply,star_mul,star_prod,Finset.prod_mul_distrib,
        sector,radial]
      ring
    _ = (∑ s : Fin 4 → J, ∏ i, sector i (s i)) * ∑ k : Fin 4 → S, ∏ i, radial i (k i) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by rw [← Fintype.prod_sum sector,← Fintype.prod_sum radial]

omit [Fintype I] [Fintype J] in
private theorem starColumn_is_annulusColumn (H : Matrix I J ℂ) (S : Finset J)
    (anchor : S) (unit : ∀ a, H a anchor.val * star (H a anchor.val) = 1) (j : J) (a : Fin 4 → I) :
    maskedAnnulusColumns H S a (![j,anchor.val,j,anchor.val],fun _ => anchor) =
      ∏ i : Fin 4, alternatingEntry i (H (a i) j) := by
  calc
    _ = (∏ i : Fin 4, alternatingEntry i (H (a i) j)) *
        ∏ i : Fin 4, H (a i) anchor.val * star (H (a i) anchor.val) := by
      simp [maskedAnnulusColumns,annulusSector,annulusRadial,alternatingEntry,Fin.prod_univ_four,
        show (0 : Fin 4) + 1 = 1 by decide,show (1 : Fin 4) + 1 = 2 by decide,
        show (2 : Fin 4) + 1 = 3 by decide,show (3 : Fin 4) + 1 = 0 by decide,
        show ¬ Even (3 : ℕ) by decide]
      ring
    _ = _ := by simp only [unit,Finset.prod_const_one,mul_one]

omit [Fintype I] in
private theorem exists_starColumnSeed (H : Matrix I J ℂ) (S : Finset J)
    (anchor : S) (unit : ∀ a, H a anchor.val * star (H a anchor.val) = 1) :
    ∃ w, maskedAnnulusColumns H S *ᵥ w = alternatingFourStar H := by
  let place (j : J) : (Fin 4 → J) × (Fin 4 → S) := (![j,anchor.val,j,anchor.val],fun _ => anchor)
  refine ⟨∑ j, Pi.single (place j) (1 : ℂ),?_⟩
  rw [Matrix.mulVec_sum]
  funext a
  simp only [Finset.sum_apply,Matrix.mulVec_single_one,alternatingFourStar]
  exact Finset.sum_congr rfl (fun j _ => starColumn_is_annulusColumn H S anchor unit j a)

/-- The positive annulus acts on the star inside its nonzero spectral
support, even when the annulus has a kernel. -/
theorem alternatingFourStar_in_annulusRange (H : Matrix I J ℂ) (S : Finset J)
    (anchor : S) (unit : ∀ a, H a anchor.val * star (H a anchor.val) = 1) :
    ∃ w, maskedAnnulusGram H S *ᵥ w = alternatingFourStar H := by
  let F := maskedAnnulusColumns H S
  have same : (maskedAnnulusGram H S).toEuclideanLin.range = F.toEuclideanLin.range := by
    change (F * Fᴴ).toEuclideanLin.range = F.toEuclideanLin.range
    rw [Matrix.toLpLin_mul_same,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.range_self_comp_adjoint]
  obtain ⟨seed,read⟩ := exists_starColumnSeed H S anchor unit
  have image : WithLp.toLp 2 (alternatingFourStar H) ∈ F.toEuclideanLin.range := by
    refine ⟨WithLp.toLp 2 seed,?_⟩
    exact congrArg (WithLp.toLp 2) read
  rw [← same] at image
  obtain ⟨input,read⟩ := image
  exact ⟨WithLp.ofLp input,congrArg WithLp.ofLp read⟩

/-- Any paid family of annulus powers with finite rays fixes the
actual alternating star up to a strictly positive scalar. -/
theorem exists_maskedAnnulus_star_eigenvalue [DecidableEq I] (H : Matrix I J ℂ) (S : Finset J)
    (anchor : S) (unit : ∀ a, H a anchor.val * star (H a anchor.val) = 1)
    (live : alternatingFourStar H ≠ 0)
    (finite : (Set.range (fun n : ℕ =>
      projectiveRay ℂ (maskedAnnulusGram H S ^ n *ᵥ alternatingFourStar H))).Finite) :
    ∃ scale : ℝ, 0 < scale ∧
      maskedAnnulusGram H S *ᵥ alternatingFourStar H = (scale : ℂ) • alternatingFourStar H :=
  exists_positive_eigenline_of_finite_vectorRays _ (maskedAnnulusGram_posSemidef H S) _ live
    (alternatingFourStar_in_annulusRange H S anchor unit) finite

end SymPlGH
