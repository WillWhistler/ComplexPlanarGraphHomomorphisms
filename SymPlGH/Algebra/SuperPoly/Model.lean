module

public import SymPlGH.Algebra.SuperPoly.Interface
public import SymPlGH.Algebra.SuperPoly.BasisGrading
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.Adjoin.Basic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# The free graded-commutative algebra on finitely many variables

Lemma 15.24: the polynomial superalgebra on the variables. Its ordered
monomials form a basis, it is graded by the multidegree of the classes, and it is a finite module over
a central Noetherian subalgebra, hence left Noetherian.

Let `E` and `O` be the even and odd variables. The model is the exterior algebra
`ExteriorAlgebra R (O → R)` over the polynomial ring `R = ℂ[E]`. An even variable `v` is the central
element `algebraMap R _ (X v)`, and an odd variable `v` is `ι (e_v)`. Odd variables anticommute and
square to zero, as elements of `ι` do.

Order the odd variables as in the fixed enumeration `Fintype.equivFin` of all variables. Over `R`,
the exterior algebra has the basis `e_S` of increasing products `ι e_{o₁} ⋯ ι e_{oₖ}`,
`o₁ < ⋯ < oₖ`, over the finite sets `S ⊆ O` (`Module.Basis.ExteriorAlgebra`). Over `ℂ` it therefore
has the basis `X^p e_S`, and this is exactly the ordered monomial with exponents `p` on the even
variables and the indicator of `S` on the odd ones: the even factors are central and move to the
front, and the odd factors remain in increasing order. So the ordered monomials form a basis. The
grading by class multidegree is spanned by this basis (`basisGradedAlgebra`), since
`e_S e_T` is `0` or `± e_{S ∪ T}`. The algebra is a finite `R`-module (`2^{|O|}` basis vectors) and
`R` is Noetherian, so every left ideal, being an `R`-submodule, is finitely generated.

## Main declarations

* `SymPlGH.Algebra.SuperPoly.FreeSuper X`: the model algebra.
* `SymPlGH.Algebra.SuperPoly.freeModel X : Model X`.
* `SymPlGH.Algebra.SuperPoly.freeModel_monomialsIndependent`.
* `SymPlGH.Algebra.SuperPoly.existsModel : ExistsModel`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperPoly

open MvPolynomial

variable (X : SuperVars)

/-- The even variables. -/
abbrev EvenVar : Type := {v : X.V // X.deg v = 0}

/-- The odd variables. -/
abbrev OddVar : Type := {v : X.V // X.deg v = 1}

/-- The polynomial ring on the even variables. -/
abbrev EvenPoly : Type := MvPolynomial (EvenVar X) ℂ

/-- **The free graded-commutative algebra**: the exterior algebra over the polynomial ring on the
even variables of the free module on the odd variables. -/
abbrev FreeSuper : Type := ExteriorAlgebra (EvenPoly X) (OddVar X → EvenPoly X)

/-- Each generator has degree zero or one. -/
theorem deg_eq_zero_or_one (v : X.V) : X.deg v = 0 ∨ X.deg v = 1 := by
  generalize X.deg v = a
  revert a
  decide

/-- A generator of nonzero degree has degree one. -/
theorem deg_eq_one_of_ne_zero {v : X.V} (h : ¬X.deg v = 0) : X.deg v = 1 :=
  (deg_eq_zero_or_one X v).resolve_left h

/-- The odd variables ordered by the fixed enumeration `Fintype.equivFin` of all variables, the order
of the factors in `Model.monomial`. -/
@[instance_reducible]
def oddOrder : LinearOrder (OddVar X) :=
  LinearOrder.lift' (fun o => Fintype.equivFin X.V o.1)
    (fun _ _ h => Subtype.ext ((Fintype.equivFin X.V).injective h))

attribute [local instance] oddOrder

/-- The generators: `X v` for an even variable, `ι e_v` for an odd one. -/
def gen (v : X.V) : FreeSuper X :=
  if h : X.deg v = 0 then algebraMap (EvenPoly X) (FreeSuper X) (MvPolynomial.X ⟨v, h⟩)
  else ExteriorAlgebra.ι (EvenPoly X) (Pi.single ⟨v, deg_eq_one_of_ne_zero X h⟩ 1)

/-- An even generator is the image of the corresponding polynomial variable. -/
theorem gen_of_even {v : X.V} (h : X.deg v = 0) :
    gen X v = algebraMap (EvenPoly X) (FreeSuper X) (MvPolynomial.X ⟨v, h⟩) := by
  simp only [gen, h, dite_true]

/-- An odd generator is the image of the corresponding exterior generator. -/
theorem gen_of_odd {v : X.V} (h : X.deg v = 1) :
    gen X v = ExteriorAlgebra.ι (EvenPoly X) (Pi.single (⟨v, h⟩ : OddVar X) 1) := by
  have h0 : ¬X.deg v = 0 := by rw [h]; decide
  simp only [gen, h0, dite_false]

/-- Generators graded-commute with the Koszul sign of their degrees. -/
theorem gen_comm (v w : X.V) :
    gen X v * gen X w = bitSign (X.deg v * X.deg w) • (gen X w * gen X v) := by
  rcases deg_eq_zero_or_one X v with hv | hv
  · rw [hv, zero_mul, show bitSign 0 = 1 by simp [bitSign], one_smul, gen_of_even X hv]
    exact Algebra.commutes _ _
  rcases deg_eq_zero_or_one X w with hw | hw
  · rw [hw, mul_zero, show bitSign 0 = 1 by simp [bitSign], one_smul, gen_of_even X hw]
    exact (Algebra.commutes _ _).symm
  rw [hv, hw, one_mul, show bitSign 1 = -1 by simp [bitSign], neg_one_smul,
    gen_of_odd X hv, gen_of_odd X hw]
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-! ### The basis of ordered monomials -/

/-- The basis `e_S` of the exterior algebra over the even polynomials, indexed by sets of odd
variables. -/
def oddBasis : Module.Basis (Finset (OddVar X)) (EvenPoly X) (FreeSuper X) :=
  (Pi.basisFun (EvenPoly X) (OddVar X)).ExteriorAlgebra

/-- The complex basis `X^p e_S` of the free graded-commutative algebra. -/
def freeBasis : Module.Basis ((EvenVar X →₀ ℕ) × Finset (OddVar X)) ℂ (FreeSuper X) :=
  (MvPolynomial.basisMonomials (EvenVar X) ℂ).smulTower (oddBasis X)

/-- The free basis element indexed by a monomial and a set of odd variables is the monomial times
    the exterior product. -/
theorem freeBasis_apply (p : EvenVar X →₀ ℕ) (S : Finset (OddVar X)) :
    freeBasis X (p, S) = monomial p (1 : ℂ) • oddBasis X S := by
  rw [freeBasis, Module.Basis.smulTower_apply, MvPolynomial.coe_basisMonomials]

/-- `e_S` is the product of the `ι e_o`, `o ∈ S`, in increasing order. -/
theorem oddBasis_eq_prod (S : Finset (OddVar X)) :
    oddBasis X S =
      ((S.sort (· ≤ ·)).map fun o => ExteriorAlgebra.ι (EvenPoly X) (Pi.single o 1)).prod := by
  rw [oddBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : S.card = S.card),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.ofFn_eq_map,
    ← Finset.listMap_orderEmbOfFin_finRange S rfl, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, Pi.basisFun_apply]

/-- The class multidegree of the basis vector `X^p e_S`. -/
def basisDeg (k : (EvenVar X →₀ ℕ) × Finset (OddVar X)) : X.C → ℕ :=
  (k.1.sum fun e n => n • Pi.single (X.cls e.1) 1) + ∑ o ∈ k.2, Pi.single (X.cls o.1) 1

/-- The product of two odd basis monomials is zero or, for disjoint index sets, a signed odd basis
    monomial of the union. -/
theorem oddBasis_mul (S T : Finset (OddVar X)) :
    oddBasis X S * oddBasis X T = 0 ∨ ∃ (u : ℤˣ) (h : Disjoint S T),
      oddBasis X S * oddBasis X T = u • oddBasis X (S.disjUnion T h) := by
  by_cases h : Disjoint S T
  · have h' := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun (EvenPoly X) (OddVar X))
      (Set.powersetCard.ofCard (rfl : S.card = S.card))
      (Set.powersetCard.ofCard (rfl : T.card = T.card)) h
    exact Or.inr ⟨_, h, h'⟩
  · have h' := ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun (EvenPoly X) (OddVar X))
      (Set.powersetCard.ofCard (rfl : S.card = S.card))
      (Set.powersetCard.ofCard (rfl : T.card = T.card)) h
    exact Or.inl h'

/-- The degree of a product basis element is the sum of the degrees. -/
theorem basisDeg_disjUnion (p q : EvenVar X →₀ ℕ) (S T : Finset (OddVar X)) (h : Disjoint S T) :
    basisDeg X (p + q, S.disjUnion T h) = basisDeg X (p, S) + basisDeg X (q, T) := by
  simp only [basisDeg, Finset.sum_disjUnion]
  have key : ((p + q).sum fun e n => n • (Pi.single (X.cls e.1) 1 : X.C → ℕ)) =
      (p.sum fun e n => n • (Pi.single (X.cls e.1) 1 : X.C → ℕ)) +
        (q.sum fun e n => n • (Pi.single (X.cls e.1) 1 : X.C → ℕ)) :=
    Finsupp.sum_add_index' (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)
  rw [key, add_add_add_comm]

/-- The product of two basis vectors is homogeneous of the sum of their multidegrees. -/
theorem freeBasis_mul_mem (k l : (EvenVar X →₀ ℕ) × Finset (OddVar X)) :
    freeBasis X k * freeBasis X l ∈
      basisGrading (freeBasis X) (basisDeg X) (basisDeg X k + basisDeg X l) := by
  obtain ⟨p, S⟩ := k
  obtain ⟨q, T⟩ := l
  rw [freeBasis_apply, freeBasis_apply, smul_mul_smul_comm, monomial_mul_monomial, one_mul]
  rcases oddBasis_mul X S T with h0 | ⟨u, h, hu⟩
  · rw [h0, smul_zero]
    exact Submodule.zero_mem _
  · rw [hu, Units.smul_def, smul_comm, ← freeBasis_apply, ← basisDeg_disjUnion X p q S T h]
    exact zsmul_mem (basis_mem_basisGrading _ _ _) _

/-- The free basis element of the empty index is `1`. -/
theorem freeBasis_zero_empty : freeBasis X (0, ∅) = 1 := by
  simp [freeBasis_apply, oddBasis_eq_prod]

/-- The unit of the free superalgebra has degree zero. -/
theorem one_mem_freeGrading : (1 : FreeSuper X) ∈ basisGrading (freeBasis X) (basisDeg X) 0 := by
  have h := basis_mem_basisGrading (freeBasis X) (basisDeg X) (0, ∅)
  rwa [freeBasis_zero_empty, show basisDeg X (0, ∅) = 0 by simp [basisDeg]] at h

/-- **The grading by the multidegree of the classes.** -/
def freeGrading : (X.C → ℕ) → Submodule ℂ (FreeSuper X) :=
  basisGrading (freeBasis X) (basisDeg X)

/-- The graded algebra structure of `freeGrading`. -/
@[instance_reducible]
def freeGradedAlgebra : GradedAlgebra (freeGrading X) :=
  basisGradedAlgebra (freeBasis X) (basisDeg X) (one_mem_freeGrading X) (freeBasis_mul_mem X)

/-! ### Ordered monomials are the basis vectors -/

/-- The odd variables of a list with exponent one, in the order of the list. -/
def oddList (m : X.V → ℕ) (L : List X.V) : List (OddVar X) :=
  L.filterMap fun v => if h : X.deg v = 1 ∧ m v = 1 then some ⟨v, h.1⟩ else none

/-! ### The model -/

/-- The free graded-commutative algebra is a finite module over the even polynomials, a Noetherian
ring, and hence left Noetherian. -/
theorem isNoetherianRing_freeSuper : IsNoetherianRing (FreeSuper X) := by
  have : Module.Finite (EvenPoly X) (FreeSuper X) := Module.Finite.of_basis (oddBasis X)
  exact isNoetherian_of_tower (EvenPoly X) inferInstance

end SymPlGH.Algebra.SuperPoly
