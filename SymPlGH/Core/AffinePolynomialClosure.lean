module

public import Mathlib

/-!
# Polynomial closure of affine matrix coordinates

The frame and unit-locus theorems use Zariski closure of finite-dimensional
matrix-coordinate sets. Mathlib has polynomial evaluation, while the
elementary closure interface on a tuple of field coordinates is kept here.
This file proves the closure laws directly from vanishing polynomials;
it does not infer that every point of a closure is an actual gadget.
-/

@[expose] public section

namespace SymPlGH

variable {ι K : Type*} [CommRing K]

/-- Polynomials vanishing at every point of an affine-coordinate set. -/
def vanishingPolynomials (S : Set (ι → K)) : Set (MvPolynomial ι K) :=
  {p | ∀ x ∈ S, MvPolynomial.eval x p = 0}

/-- The vanishing polynomials form an ideal, by evaluation at each
affine point. -/
def vanishingIdeal (S : Set (ι → K)) : Ideal (MvPolynomial ι K) where
  carrier := vanishingPolynomials S
  zero_mem' := by intro x hx; simp
  add_mem' := by
    intro p q hp hq x hx
    simp [hp x hx, hq x hx]
  smul_mem' := by
    intro p q hq x hx
    simp [hq x hx]

/-- Closure by all polynomial equations satisfied by the given set. -/
def polynomialClosure (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p ∈ vanishingPolynomials S,
    MvPolynomial.eval x p = 0}

/-- A point lies in the polynomial closure of `S` exactly when every polynomial vanishing on `S`
    vanishes at it. -/
theorem mem_polynomialClosure_iff (S : Set (ι → K)) (x : ι → K) :
    x ∈ polynomialClosure S ↔
      ∀ p : MvPolynomial ι K,
        (∀ y ∈ S, MvPolynomial.eval y p = 0) →
          MvPolynomial.eval x p = 0 := Iff.rfl

/-- Every starting point satisfies every polynomial relation of the
starting set. -/
theorem subset_polynomialClosure (S : Set (ι → K)) :
    S ⊆ polynomialClosure S := by
  intro x hx p hp
  exact hp x hx

/-- Adding points can only enlarge polynomial closure. -/
theorem polynomialClosure_mono {S T : Set (ι → K)}
    (hST : S ⊆ T) :
    polynomialClosure S ⊆ polynomialClosure T := by
  intro x hx p hp
  apply hx p
  intro y hy
  exact hp y (hST hy)

/-- Taking polynomial closure twice adds no further points. -/
theorem polynomialClosure_idempotent (S : Set (ι → K)) :
    polynomialClosure (polynomialClosure S) =
      polynomialClosure S := by
  apply Set.Subset.antisymm
  · intro x hx p hp
    apply hx p
    intro y hy
    exact hy p hp
  · exact subset_polynomialClosure _

/-- The finite-union law for affine polynomial closure over a domain.
It lets a closed singular locus be discarded after intersecting a
closure with the complementary invertible locus. -/
theorem polynomialClosure_union [IsDomain K]
    (S T : Set (ι → K)) :
    polynomialClosure (S ∪ T) =
      polynomialClosure S ∪ polynomialClosure T := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    by_contra houtside
    have hS : x ∉ polynomialClosure S :=
      fun hs => houtside (Or.inl hs)
    have hT : x ∉ polynomialClosure T :=
      fun ht => houtside (Or.inr ht)
    have hSpoly : ∃ p : MvPolynomial ι K,
        (∀ y ∈ S, MvPolynomial.eval y p = 0) ∧
          MvPolynomial.eval x p ≠ 0 := by
      rw [mem_polynomialClosure_iff] at hS
      push Not at hS
      exact hS
    have hTpoly : ∃ p : MvPolynomial ι K,
        (∀ y ∈ T, MvPolynomial.eval y p = 0) ∧
          MvPolynomial.eval x p ≠ 0 := by
      rw [mem_polynomialClosure_iff] at hT
      push Not at hT
      exact hT
    obtain ⟨p, hp, hpx⟩ := hSpoly
    obtain ⟨q, hq, hqx⟩ := hTpoly
    have hpq : p * q ∈ vanishingPolynomials (S ∪ T) := by
      intro y hy
      rcases hy with hs | ht
      · simp [hp y hs]
      · simp [hq y ht]
    have hzero := hx (p * q) hpq
    exact (mul_ne_zero hpx hqx) (by simpa using hzero)
  · rintro x (hx | hx)
    · exact polynomialClosure_mono Set.subset_union_left hx
    · exact polynomialClosure_mono Set.subset_union_right hx

/-- A single polynomial zero locus is closed under this closure. -/
theorem polynomialClosure_zeroLocus (p : MvPolynomial ι K) :
    polynomialClosure {x | MvPolynomial.eval x p = 0} =
      {x | MvPolynomial.eval x p = 0} := by
  apply Set.Subset.antisymm
  · intro x hx
    exact hx p (by intro y hy; exact hy)
  · exact subset_polynomialClosure _

/-- The vanishing ideal completely determines polynomial closure. -/
theorem polynomialClosure_eq_of_vanishingIdeal_eq
    {S T : Set (ι → K)}
    (h : vanishingIdeal S = vanishingIdeal T) :
    polynomialClosure S = polynomialClosure T := by
  ext x
  constructor
  · intro hx p hp
    apply hx p
    change p ∈ vanishingIdeal T at hp
    rw [← h] at hp
    exact hp
  · intro hx p hp
    apply hx p
    change p ∈ vanishingIdeal S at hp
    rw [h] at hp
    exact hp

/-- A polynomial map between affine-coordinate spaces is specified
by one source polynomial for each target coordinate. -/
noncomputable def polynomialTupleMap {κ : Type*}
    (coordinate : κ → MvPolynomial ι K)
    (x : ι → K) : κ → K :=
  fun j => MvPolynomial.eval x (coordinate j)

/-- Polynomial maps send points of the source closure into the
closure of the image. This is the algebraic continuity law used when
passing composition and tensor-product operations to gadget frames. -/
theorem polynomialTupleMap_closure_image
    {κ : Type*} (coordinate : κ → MvPolynomial ι K)
    (S : Set (ι → K)) :
    polynomialTupleMap coordinate '' polynomialClosure S ⊆
      polynomialClosure (polynomialTupleMap coordinate '' S) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  intro p hp
  let pullback : MvPolynomial ι K :=
    MvPolynomial.eval₂ MvPolynomial.C coordinate p
  have hformula (z : ι → K) :
      MvPolynomial.eval (polynomialTupleMap coordinate z) p =
        MvPolynomial.eval z pullback := by
    change MvPolynomial.eval (MvPolynomial.eval z ∘ coordinate) p =
      MvPolynomial.eval z (MvPolynomial.eval₂ MvPolynomial.C coordinate p)
    exact MvPolynomial.eval_assoc coordinate z p
  have hpull : pullback ∈ vanishingPolynomials S := by
    intro s hs
    have hvalue := hp (polynomialTupleMap coordinate s) ⟨s, hs, rfl⟩
    rw [← hformula s]
    exact hvalue
  have hvalue := hx pullback hpull
  rw [hformula x]
  exact hvalue

/-- A polynomial bijection with polynomial inverse sends a
polynomially closed set to another polynomially closed set. -/
theorem polynomialTupleMap_image_closed_of_inverse
    (forward backward : ι → MvPolynomial ι K)
    (hleft : ∀ x : ι → K,
      polynomialTupleMap backward
          (polynomialTupleMap forward x) = x)
    (hright : ∀ x : ι → K,
      polynomialTupleMap forward
          (polynomialTupleMap backward x) = x)
    (S : Set (ι → K))
    (hclosed : polynomialClosure S = S) :
    polynomialClosure (polynomialTupleMap forward '' S) =
      polynomialTupleMap forward '' S := by
  apply Set.Subset.antisymm
  · intro y hy
    have hbackward :
        polynomialTupleMap backward y ∈
          polynomialClosure
            (polynomialTupleMap backward ''
              (polynomialTupleMap forward '' S)) :=
      polynomialTupleMap_closure_image backward _ ⟨y, hy, rfl⟩
    have hsubset :
        polynomialTupleMap backward ''
            (polynomialTupleMap forward '' S) ⊆ S := by
      rintro point ⟨image, ⟨source, hsource, rfl⟩, rfl⟩
      simpa only [hleft] using hsource
    have hsource := polynomialClosure_mono hsubset hbackward
    rw [hclosed] at hsource
    exact ⟨polynomialTupleMap backward y, hsource, hright y⟩
  · exact subset_polynomialClosure _

/-- A binary operation is polynomial in each input separately, with
the other input held fixed. Matrix multiplication has this property. -/
structure SeparatelyPolynomial
    (operation : (ι → K) → (ι → K) → (ι → K)) : Prop where
  first : ∀ right, ∃ coordinate : ι → MvPolynomial ι K,
    ∀ left, operation left right = polynomialTupleMap coordinate left
  second : ∀ left, ∃ coordinate : ι → MvPolynomial ι K,
    ∀ right, operation left right = polynomialTupleMap coordinate right

/-- A set closed under a separately polynomial binary operation has
polynomial closure closed under that operation. The two applications
of polynomial continuity correspond to the two matrix factors. -/
theorem polynomialClosure_closed_under
    (operation : (ι → K) → (ι → K) → (ι → K))
    (hpolynomial : SeparatelyPolynomial operation)
    (S : Set (ι → K))
    (hclosed : ∀ left ∈ S, ∀ right ∈ S,
      operation left right ∈ S) :
    ∀ left ∈ polynomialClosure S,
      ∀ right ∈ polynomialClosure S,
        operation left right ∈ polynomialClosure S := by
  have hfirst (left : ι → K) (hleft : left ∈ polynomialClosure S)
      (right : ι → K) (hright : right ∈ S) :
      operation left right ∈ polynomialClosure S := by
    obtain ⟨coordinate, hformula⟩ := hpolynomial.first right
    have himage : polynomialTupleMap coordinate '' S ⊆ S := by
      rintro point ⟨source, hsource, rfl⟩
      rw [← hformula source]
      exact hclosed source hsource right hright
    have hpoint : polynomialTupleMap coordinate left ∈
        polynomialClosure (polynomialTupleMap coordinate '' S) :=
      polynomialTupleMap_closure_image coordinate S ⟨left, hleft, rfl⟩
    rw [hformula left]
    exact polynomialClosure_mono himage hpoint
  intro left hleft right hright
  obtain ⟨coordinate, hformula⟩ := hpolynomial.second left
  have himage :
      polynomialTupleMap coordinate '' S ⊆ polynomialClosure S := by
    rintro point ⟨source, hsource, rfl⟩
    rw [← hformula source]
    exact hfirst left hleft source hsource
  have hpoint : polynomialTupleMap coordinate right ∈
      polynomialClosure (polynomialTupleMap coordinate '' S) :=
    polynomialTupleMap_closure_image coordinate S ⟨right, hright, rfl⟩
  have htwice : polynomialTupleMap coordinate right ∈
      polynomialClosure (polynomialClosure S) :=
    polynomialClosure_mono himage hpoint
  rw [hformula right, ← polynomialClosure_idempotent S]
  exact htwice

/-- A square matrix as one affine tuple indexed by row-column pairs. -/
def matrixCoordinates {X : Type*} {F : Type*}
    (A : Matrix X X F) : X × X → F :=
  fun ij => A ij.1 ij.2

omit [CommRing K] in
/-- The coordinate map of matrices is injective. -/
theorem matrixCoordinates_injective {X F : Type*} :
    Function.Injective (matrixCoordinates (X := X) (F := F)) := by
  intro A B h
  ext i j
  exact congrFun h (i, j)

/-- Flattening and unflattening a square matrix are inverse
operations, without a finiteness assumption on the index type. -/
def matrixCoordinatesEquiv {X F : Type*} :
    Matrix X X F ≃ (X × X → F) where
  toFun := matrixCoordinates
  invFun := fun entries i j => entries (i, j)
  left_inv := by intro A; ext i j; rfl
  right_inv := by intro entries; funext pair; rfl

end SymPlGH
