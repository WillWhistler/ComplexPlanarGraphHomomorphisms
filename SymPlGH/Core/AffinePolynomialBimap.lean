module

public import SymPlGH.Core.AffinePolynomialClosure

/-!
# Affine closure of a separately polynomial map

The two factors and the target can use different coordinates.
This allows a contraction of tables with differently typed ports
to pass from actual tables to their closures.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

variable {I J L K : Type*} [Field K]

/-- A binary operation that is polynomial in each argument separately maps the polynomial closures
    of two sets into the polynomial closure of the image. -/
theorem polynomialClosure_binop_mem
    (operation : (I → K) → (J → K) → L → K)
    (leftPolynomial : ∀ y, ∃ P : L → MvPolynomial I K, ∀ x,
      operation x y = polynomialTupleMap P x)
    (rightPolynomial : ∀ x, ∃ P : L → MvPolynomial J K, ∀ y,
      operation x y = polynomialTupleMap P y)
    {A : Set (I → K)} {B : Set (J → K)} {C : Set (L → K)}
    (actual : ∀ x ∈ A, ∀ y ∈ B, operation x y ∈ C)
    {x : I → K} {y : J → K} (hx : x ∈ polynomialClosure A) (hy : y ∈ polynomialClosure B) :
    operation x y ∈ polynomialClosure C := by
  have leftClosed (b : J → K) (hb : b ∈ B) :
      operation x b ∈ polynomialClosure C := by
    obtain ⟨p, hp⟩ := leftPolynomial b
    rw [hp]
    apply polynomialClosure_mono _ (polynomialTupleMap_closure_image p A ⟨x,hx,rfl⟩)
    rintro _ ⟨a, ha, rfl⟩
    exact hp a ▸ actual a ha b hb
  obtain ⟨p, hp⟩ := rightPolynomial x
  rw [hp, ← polynomialClosure_idempotent C]
  apply polynomialClosure_mono _ (polynomialTupleMap_closure_image p B ⟨y,hy,rfl⟩)
  rintro _ ⟨b, hb, rfl⟩
  exact hp b ▸ leftClosed b hb

end SymPlGH
