module

public import SymPlGH.Problem.Rooted.RootedProducts

/-!
# Finite rooted-query polynomials

A term is a field coefficient and a finite list of planar rooted tests.
Its list of tests is one physical planar query. Finite sums and products
of such terms make the orbit indicator an explicit nonuniform query
combination for each fixed GH presentation.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom
open scoped Classical

noncomputable section

/-- A rooted query polynomial: a list of coefficients, each with a list of rooted planar tests. -/
abbrev RootedQueryPolynomial {q : ℕ} (P : Presentation q) :=
  List (P.field.K × List FiniteRootedPlanar)

/-- The value of a monomial at a colour: the product of the signatures of its tests at that colour. -/
def rootedMonomialValue {q : ℕ} (P : Presentation q)
    (tests : List FiniteRootedPlanar) (colour : Fin q) : P.field.K :=
  (tests.map (fun H => FiniteRootedPlanar.signature H
    P.interaction.table (fun _ => 1) colour)).prod

/-- The value of a rooted query polynomial at a colour. -/
def rootedPolynomialValue {q : ℕ} (P : Presentation q)
    (poly : RootedQueryPolynomial P) (colour : Fin q) : P.field.K :=
  (poly.map (fun term => term.1 *
    rootedMonomialValue P term.2 colour)).sum

/-- The constant rooted query polynomial. -/
def rootedPolynomialConst {q : ℕ} (P : Presentation q)
    (scalar : P.field.K) : RootedQueryPolynomial P :=
  [(scalar, [])]

/-- A rooted query polynomial multiplied by a scalar. -/
def rootedPolynomialScale {q : ℕ} (P : Presentation q)
    (scalar : P.field.K) (poly : RootedQueryPolynomial P) :
    RootedQueryPolynomial P :=
  poly.map (fun term => (scalar * term.1, term.2))

/-- The product of two rooted query polynomials. -/
def rootedPolynomialMul {q : ℕ} (P : Presentation q)
    (left right : RootedQueryPolynomial P) :
    RootedQueryPolynomial P :=
  left.flatMap (fun first => right.map (fun second =>
    (first.1 * second.1, first.2 ++ second.2)))

/-- The empty monomial has value one. -/
@[simp] theorem rootedMonomialValue_nil {q : ℕ}
    (P : Presentation q) (colour : Fin q) :
    rootedMonomialValue P [] colour = 1 := rfl

/-- Monomial values multiply under concatenation. -/
theorem rootedMonomialValue_append {q : ℕ}
    (P : Presentation q) (left right : List FiniteRootedPlanar)
    (colour : Fin q) :
    rootedMonomialValue P (left ++ right) colour =
      rootedMonomialValue P left colour *
        rootedMonomialValue P right colour := by
  simp [rootedMonomialValue, List.map_append, List.prod_append]

/-- A constant polynomial has its scalar as value. -/
@[simp] theorem rootedPolynomialValue_const {q : ℕ}
    (P : Presentation q) (scalar : P.field.K) (colour : Fin q) :
    rootedPolynomialValue P (rootedPolynomialConst P scalar) colour =
      scalar := by
  simp [rootedPolynomialValue, rootedPolynomialConst,
    rootedMonomialValue]

/-- The value of a sum of rooted query polynomials is the sum of their values. -/
theorem rootedPolynomialValue_append {q : ℕ}
    (P : Presentation q) (left right : RootedQueryPolynomial P)
    (colour : Fin q) :
    rootedPolynomialValue P (left ++ right) colour =
      rootedPolynomialValue P left colour +
        rootedPolynomialValue P right colour := by
  simp [rootedPolynomialValue, List.map_append, List.sum_append]

/-- Scaling a rooted query polynomial scales its value. -/
theorem rootedPolynomialValue_scale {q : ℕ}
    (P : Presentation q) (scalar : P.field.K)
    (poly : RootedQueryPolynomial P) (colour : Fin q) :
    rootedPolynomialValue P (rootedPolynomialScale P scalar poly)
        colour = scalar * rootedPolynomialValue P poly colour := by
  induction poly with
  | nil => simp [rootedPolynomialValue, rootedPolynomialScale]
  | cons term rest ih =>
      simp only [rootedPolynomialScale, List.map_cons,
        rootedPolynomialValue, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

private theorem rootedPolynomialValue_termMul {q : ℕ}
    (P : Presentation q) (first : P.field.K × List FiniteRootedPlanar)
    (right : RootedQueryPolynomial P) (colour : Fin q) :
    rootedPolynomialValue P
      (right.map (fun second =>
        (first.1 * second.1, first.2 ++ second.2))) colour =
      (first.1 * rootedMonomialValue P first.2 colour) *
        rootedPolynomialValue P right colour := by
  induction right with
  | nil => simp [rootedPolynomialValue]
  | cons second rest ih =>
      simp only [List.map_cons, rootedPolynomialValue,
        List.map_cons, List.sum_cons]
      rw [rootedMonomialValue_append]
      have hrest :
          (List.map (fun term => term.1 * rootedMonomialValue P term.2 colour)
            (List.map (fun second =>
              (first.1 * second.1, first.2 ++ second.2)) rest)).sum =
            (first.1 * rootedMonomialValue P first.2 colour) *
              rootedPolynomialValue P rest colour := ih
      simp only [rootedPolynomialValue] at hrest
      rw [hrest]
      ring

/-- Polynomial values multiply under the product. -/
theorem rootedPolynomialValue_mul {q : ℕ}
    (P : Presentation q) (left right : RootedQueryPolynomial P)
    (colour : Fin q) :
    rootedPolynomialValue P (rootedPolynomialMul P left right)
        colour = rootedPolynomialValue P left colour *
          rootedPolynomialValue P right colour := by
  induction left with
  | nil => simp [rootedPolynomialMul, rootedPolynomialValue]
  | cons first rest ih =>
      simp only [rootedPolynomialMul] at ih
      simp only [rootedPolynomialMul, List.flatMap_cons,
        rootedPolynomialValue_append]
      rw [rootedPolynomialValue_termMul, ih]
      simp only [rootedPolynomialValue, List.map_cons, List.sum_cons]
      ring

/-- A selected profile coordinate is a one-test polynomial, or zero
when its index pair belongs to the same orbit class. -/
def orbitCoordinatePolynomial {q : ℕ} (P : Presentation q)
    (pair : Fin q × Fin q) : RootedQueryPolynomial P := by
  classical
  exact if h : OrbitEquivalent P pair.1 pair.2 then []
    else [(1, [(rootedOrbitWitness P pair.1 pair.2 h).finiteRootedPlanar])]

/-- The coordinate polynomial has the orbit coordinate as value. -/
theorem rootedPolynomialValue_coordinate {q : ℕ}
    (P : Presentation q) (pair : Fin q × Fin q)
    (colour : Fin q) :
    rootedPolynomialValue P (orbitCoordinatePolynomial P pair)
        colour = orbitCoordinate P pair colour := by
  classical
  unfold orbitCoordinatePolynomial orbitCoordinate
  split_ifs with h
  · simp [rootedPolynomialValue]
  · simp [rootedPolynomialValue, rootedMonomialValue,
      RootedConnectedInput.finiteRootedPlanar_signature]

/-- The normalized orbit-separating difference as a polynomial in
actual planar rooted tests. -/
def orbitClassFactorPolynomial {q : ℕ}
    (P : Presentation q) (c : OrbitClass P)
    (outside : Fin q) : RootedQueryPolynomial P :=
  let pair := (Quotient.out c, outside)
  let at_outside := orbitCoordinate P pair outside
  let denominator := orbitCoordinate P pair (Quotient.out c) - at_outside
  rootedPolynomialScale P denominator⁻¹
    (orbitCoordinatePolynomial P pair ++
      rootedPolynomialConst P (-at_outside))

/-- The factor polynomial has the orbit class factor as value. -/
theorem rootedPolynomialValue_factor {q : ℕ}
    (P : Presentation q) (c : OrbitClass P)
    (outside colour : Fin q) :
    rootedPolynomialValue P
        (orbitClassFactorPolynomial P c outside) colour =
      orbitClassFactor P c outside colour := by
  unfold orbitClassFactorPolynomial orbitClassFactor
  rw [rootedPolynomialValue_scale,
    rootedPolynomialValue_append,
    rootedPolynomialValue_coordinate,
    rootedPolynomialValue_const]
  simp only [div_eq_mul_inv]
  ring

/-- A finite product of query polynomials is expanded into a finite
sum of monomials. -/
def rootedPolynomialProduct {q : ℕ}
    (P : Presentation q) (polys : List (RootedQueryPolynomial P)) :
    RootedQueryPolynomial P :=
  polys.foldl (rootedPolynomialMul P) (rootedPolynomialConst P 1)

private theorem rootedPolynomialValue_foldl {q : ℕ}
    (P : Presentation q) (polys : List (RootedQueryPolynomial P))
    (initial : RootedQueryPolynomial P) (colour : Fin q) :
    rootedPolynomialValue P
        (polys.foldl (rootedPolynomialMul P) initial) colour =
      rootedPolynomialValue P initial colour *
        (polys.map (fun poly => rootedPolynomialValue P poly colour)).prod := by
  induction polys generalizing initial with
  | nil => simp
  | cons first rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, rootedPolynomialValue_mul]
      ring

/-- The value of a product of polynomials is the product of the values. -/
theorem rootedPolynomialValue_product {q : ℕ}
    (P : Presentation q) (polys : List (RootedQueryPolynomial P))
    (colour : Fin q) :
    rootedPolynomialValue P (rootedPolynomialProduct P polys) colour =
      (polys.map (fun poly => rootedPolynomialValue P poly colour)).prod := by
  rw [rootedPolynomialProduct, rootedPolynomialValue_foldl,
    rootedPolynomialValue_const, one_mul]

/-- The fixed class indicator has a concrete finite list of scalar
coefficients and planar rooted-test monomials. -/
def orbitClassIndicatorPolynomial {q : ℕ}
    (P : Presentation q) (c : OrbitClass P) :
    RootedQueryPolynomial P := by
  classical
  exact rootedPolynomialProduct P
    (((Finset.univ : Finset (Fin q)).filter
      (fun outside => orbitClassOf P outside ≠ c)).toList.map
        (orbitClassFactorPolynomial P c))

/-- The orbit class indicator polynomial evaluates to the orbit class indicator. -/
theorem rootedPolynomialValue_indicator {q : ℕ}
    (P : Presentation q) (c : OrbitClass P)
    (colour : Fin q) :
    rootedPolynomialValue P (orbitClassIndicatorPolynomial P c)
        colour = orbitClassIndicator P c colour := by
  classical
  unfold orbitClassIndicatorPolynomial
  rw [rootedPolynomialValue_product]
  simp only [List.map_map, Function.comp_def,
    rootedPolynomialValue_factor]
  unfold orbitClassIndicator
  exact Finset.prod_map_toList _ _

/-- The value of a polynomial with a leading term adds the term value. -/
@[simp] theorem rootedPolynomialValue_cons {q : ℕ}
    (P : Presentation q)
    (term : P.field.K × List FiniteRootedPlanar)
    (rest : RootedQueryPolynomial P) (colour : Fin q) :
    rootedPolynomialValue P (term :: rest) colour =
      term.1 * rootedMonomialValue P term.2 colour +
        rootedPolynomialValue P rest colour := rfl

/-- Interpreting each polynomial monomial as one actual planar GH
query gives its pairing with the host's rooted value vector. -/
theorem rootedPolynomial_query_recovery {q : ℕ}
    (P : Presentation q) (poly : RootedQueryPolynomial P)
    (input : PlaneGraphInput) (root : Fin input.val.vertices) :
    (poly.map (fun term => term.1 *
      value P (attachRootedTests term.2 input root))).sum =
      ∑ colour : Fin q, rootedValueAt P input root colour *
        rootedPolynomialValue P poly colour := by
  induction poly with
  | nil => simp [rootedPolynomialValue]
  | cons term rest ih =>
      have hterm : term.1 * value P
          (attachRootedTests term.2 input root) =
          ∑ colour : Fin q,
            rootedValueAt P input root colour *
              (term.1 * rootedMonomialValue P term.2 colour) := by
        rw [value_attachRootedTests, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro colour _
        simp only [rootedMonomialValue]
        ring
      simp only [List.map_cons, List.sum_cons,
        rootedPolynomialValue_cons]
      rw [hterm, ih, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro colour _
      ring

/-- The contribution with root colour in one planar orbit class. -/
def orbitClassRootedValue {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (root : Fin input.val.vertices) (c : OrbitClass P) :
    P.field.K :=
  ∑ colour : Fin q,
    if orbitClassOf P colour = c then
      rootedValueAt P input root colour else 0

end
end SymPlGH.GHStatement
