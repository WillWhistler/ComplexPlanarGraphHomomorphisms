module

public import SymPlGH.Evaluation.Odd.Overlap.Collection

/-!
# Laws of the tensor product of site tensors

Theorem 15.22 (the collection is closed under the symmetric operations (graded
permutations, composition, tensor products)).

* `siteKron_mul_siteKron`: the interchange law `(C ⊗ D)(A ⊗ B) = CA ⊗ DB`.
* `siteKron_nil_left`: tensoring with the empty identity changes nothing.
* `reassoc`, `siteKron_assoc`, `reassoc_eq_cast`: the associativity of the tensor product, along the
  reassociation of coordinates, which is the cast along `List.append_assoc`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace KronLaws

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- Entries of a product of site tensors. -/
theorem siteTensor_mul_apply {X Y Z : List (Fin S.types)} (g : SiteTensor L S Y Z) (f : SiteTensor L S X Y)
    (z : WordSiteIdx S Z) (x : WordSiteIdx S X) : (g * f) z x = ∑ y, g z y * f y x := rfl

/-- **The interchange law** `(C ⊗ D)(A ⊗ B) = CA ⊗ DB`. -/
theorem siteKron_mul_siteKron {X Y Z X' Y' Z' : List (Fin S.types)}
    (A : SiteTensor L S X Y) (B : SiteTensor L S X' Y') (C : SiteTensor L S Y Z)
    (D : SiteTensor L S Y' Z') :
    siteKron C D * siteKron A B = siteKron (C * A) (D * B) := by
  ext z x
  rw [siteTensor_mul_apply]
  change ∑ y, C (siteAppendEquiv S Z Z' z).1 (siteAppendEquiv S Y Y' y).1 *
      D (siteAppendEquiv S Z Z' z).2 (siteAppendEquiv S Y Y' y).2 *
      (A (siteAppendEquiv S Y Y' y).1 (siteAppendEquiv S X X' x).1 *
        B (siteAppendEquiv S Y Y' y).2 (siteAppendEquiv S X X' x).2) =
    (∑ y, C (siteAppendEquiv S Z Z' z).1 y * A y (siteAppendEquiv S X X' x).1) *
      ∑ y', D (siteAppendEquiv S Z Z' z).2 y' * B y' (siteAppendEquiv S X X' x).2
  rw [← (siteAppendEquiv S Y Y').symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [Equiv.apply_symm_apply]
  ring

/-- The site Kronecker product with the empty identity on the left is the identity operation. -/
theorem siteKron_nil_left {X Y : List (Fin S.types)} (f : SiteTensor L S X Y) :
    siteKron (1 : SiteTensor L S [] []) f = f := by
  ext y x
  change (1 : Matrix Unit Unit L.K) () () * f y x = f y x
  simp

/-- The reassociation of coordinates `X (Y Z) → (X Y) Z`. -/
def reassoc (X Y Z : List (Fin S.types)) (w : WordSiteIdx S (X ++ (Y ++ Z))) :
    WordSiteIdx S ((X ++ Y) ++ Z) :=
  (siteAppendEquiv S (X ++ Y) Z).symm
    ((siteAppendEquiv S X Y).symm ((siteAppendEquiv S X (Y ++ Z) w).1,
      (siteAppendEquiv S Y Z (siteAppendEquiv S X (Y ++ Z) w).2).1),
     (siteAppendEquiv S Y Z (siteAppendEquiv S X (Y ++ Z) w).2).2)

/-- **Associativity of the tensor product** along the reassociation of coordinates. -/
theorem siteKron_assoc {X Y Z X' Y' Z' : List (Fin S.types)} (A : SiteTensor L S X X')
    (B : SiteTensor L S Y Y') (C : SiteTensor L S Z Z') :
    (siteKron (siteKron A B) C).submatrix (reassoc X' Y' Z') (reassoc X Y Z) =
      siteKron A (siteKron B C) := by
  ext y x
  simp only [Matrix.submatrix_apply, siteKron, Matrix.kroneckerMap_apply, reassoc,
    Equiv.apply_symm_apply]
  ring

/-- The reassociation of word indices is the cast along associativity of concatenation. -/
theorem reassoc_eq_cast : ∀ (X Y Z : List (Fin S.types)) (w : WordSiteIdx S (X ++ (Y ++ Z))),
    reassoc X Y Z w = cast (congrArg (WordSiteIdx S) (List.append_assoc X Y Z).symm) w
  | [], Y, Z, w => by
    simp only [reassoc]
    change (siteAppendEquiv S Y Z).symm (siteAppendEquiv S Y Z w) = w
    simp
  | t :: X, Y, Z, w => by
    have ih := reassoc_eq_cast X Y Z w.2
    change (w.1, reassoc X Y Z w.2) = _
    rw [ih]
    have key : ∀ (A B : List (Fin S.types)) (e : A = B) (e' : t :: A = t :: B)
        (u : WordSiteIdx S (t :: A)),
        cast (congrArg (WordSiteIdx S) e') u = (u.1, cast (congrArg (WordSiteIdx S) e) u.2) := by
      intro A B e e' u
      subst e
      rfl
    exact (key _ _ (List.append_assoc X Y Z).symm (List.append_assoc (t :: X) Y Z).symm w).symm

end KronLaws

end SymPlGH.Evaluation.Odd.Overlap
