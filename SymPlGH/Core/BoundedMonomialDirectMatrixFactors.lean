module

public import SymPlGH.Core.BoundedMonomialExecutableProduct
public import SymPlGH.Core.BoundedMonomialSuppliedActionTable

/-!
# Matrix-coordinate factors for an explicit bounded action table

An explicitly supplied list of all matrix coordinates determines the
factor order for the executable coefficient fold. Its coverage and
no-duplicate proofs are concrete resources; no choice of an order on
an abstract finite type is hidden in the producer.
-/

@[expose] public section

namespace SymPlGH

variable {X F : Type} [Fintype X] [DecidableEq X] [Field F]

/-- Coefficient of a matrix input coordinate in one coordinate of
left multiplication by a fixed generator. -/
def matrixLeftLinearCoefficient (G : Matrix X X F)
    (ij kl : X × X) : F :=
  if kl.2 = ij.2 then G ij.1 kl.1 else 0

/-- The ordinary matrix-coordinate polynomial is the linear form
given by the direct coefficient table. -/
theorem matrixLeftEntryPolynomial_eq_linearForm
    (G : Matrix X X F) (ij : X × X) :
    matrixLeftEntryPolynomial G ij =
      ∑ kl : X × X,
        matrixLeftLinearCoefficient G ij kl • MvPolynomial.X kl := by
  classical
  rw [Fintype.sum_prod_type]
  simp [matrixLeftEntryPolynomial, matrixLeftLinearCoefficient,
    MvPolynomial.smul_eq_C_mul]

/-- The ordered factors used by the executable coefficient fold. -/
def matrixActionFactorList (coordinates : List (X × X))
    (n : ℕ) (G : Matrix X X F)
    (source : BoundedMonomialExponent (X × X) n) :
    List (((X × X) → F) × ℕ) :=
  coordinates.map (fun ij =>
    (matrixLeftLinearCoefficient G ij, (source.1 ij).val))

/-- Product of an explicit factor list agrees with the product of the
corresponding symbolic linear-form powers. -/
theorem linearPowerFactorProduct_eq_map_prod
    {C : Type} [Fintype C] [DecidableEq C]
    (factors : List ((C → F) × ℕ)) :
    linearPowerFactorProduct (F := F) factors =
      (factors.map (fun factor =>
        (∑ c : C, factor.1 c • MvPolynomial.X c) ^ factor.2)).prod := by
  induction factors with
  | nil => rfl
  | cons factor rest ih =>
      rcases factor with ⟨a, power⟩
      simp [linearPowerFactorProduct, ih]

/-- When the supplied coordinate list visits every coordinate once,
the executable factor list is exactly the substituted monomial. -/
theorem matrixActionFactorList_product_eq_substituted
    (coordinates : List (X × X))
    (hdistinct : coordinates.Nodup)
    (hcover : coordinates.toFinset = Finset.univ)
    (n : ℕ) (G : Matrix X X F)
    (source : BoundedMonomialExponent (X × X) n) :
    linearPowerFactorProduct (F := F)
        (matrixActionFactorList coordinates n G source) =
      substitutedBoundedMonomial (X × X) F n
        (matrixLeftEntryPolynomial G) source := by
  have hlist :
      ((matrixActionFactorList coordinates n G source).map
        (fun factor =>
          (∑ c : X × X, factor.1 c • MvPolynomial.X c) ^
            factor.2)) =
        coordinates.map (fun ij =>
          (matrixLeftEntryPolynomial G ij) ^ (source.1 ij).val) := by
    simp only [matrixActionFactorList, List.map_map]
    apply List.map_congr_left
    intro ij hij
    exact (congrArg (fun p : MvPolynomial (X × X) F =>
      p ^ (source.1 ij).val)
      (matrixLeftEntryPolynomial_eq_linearForm G ij)).symm
  rw [linearPowerFactorProduct_eq_map_prod, hlist]
  rw [← List.prod_toFinset _ hdistinct, hcover]
  rfl

end SymPlGH
