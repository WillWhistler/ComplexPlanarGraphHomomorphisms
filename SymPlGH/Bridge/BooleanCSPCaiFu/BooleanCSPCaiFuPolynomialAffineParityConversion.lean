module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineParityPolynomialConversion
public import SymPlGH.Util.SharedFacts

/-!
# Converting Cai–Fu polynomials to affine parity terms

This is the reverse direction of the two published affine-class
descriptions. Unary mod-four coefficients are repeated coordinate
parities. An even mixed coefficient is a two-coordinate parity plus
three copies of each coordinate parity.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

private def affineTermValue {n : ℕ}
    (x : Fin n → ZMod 2) (term : AffineParityCoefficientTerm n) : ZMod 4 :=
  z4OfF2 (affineCoefficientLinear term.coeff x + term.offset)

private theorem affineCoefficientRawExponent_eq_listSum
    {n : ℕ} (terms : List (AffineParityCoefficientTerm n))
    (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent terms x =
      (terms.map (affineTermValue x)).sum := by
  rw [← List.ofFn_getElem_eq_map]
  rw [List.sum_ofFn]
  rfl

/-- Concatenating two lists of affine forms adds their phase exponents. -/
theorem affineCoefficientRawExponent_append
    {n : ℕ} (left right : List (AffineParityCoefficientTerm n))
    (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent (left ++ right) x =
      affineCoefficientRawExponent left x +
        affineCoefficientRawExponent right x := by
  simp only [affineCoefficientRawExponent_eq_listSum,
    List.map_append, List.sum_append]

/-- One affine Boolean coordinate form. -/
def affineCoordinateTerm {n : ℕ} (index : Fin n) :
    AffineParityCoefficientTerm n where
  coeff := Pi.single index 1
  offset := 0

/-- One affine Boolean constant form. -/
def affineConstantTerm (n : ℕ) : AffineParityCoefficientTerm n where
  coeff := 0
  offset := 1

/-- The two-coordinate parity form used to print an even cross term. -/
def affinePairTerm {n : ℕ} (first second : Fin n) :
    AffineParityCoefficientTerm n where
  coeff := Pi.single first 1 + Pi.single second 1
  offset := 0

private theorem affineCoefficientLinear_single {n : ℕ}
    (index : Fin n) (x : Fin n → ZMod 2) :
    affineCoefficientLinear (Pi.single index 1) x = x index := by
  simp [affineCoefficientLinear, Pi.single_apply]

private theorem affineCoefficientLinear_pair {n : ℕ}
    (first second : Fin n) (x : Fin n → ZMod 2) :
    affineCoefficientLinear
      (Pi.single first 1 + Pi.single second 1) x =
      x first + x second := by
  simp only [affineCoefficientLinear, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  rw [← affineCoefficientLinear_single first x,
    ← affineCoefficientLinear_single second x]
  rfl

private theorem affineCoordinateTerm_value {n : ℕ}
    (index : Fin n) (x : Fin n → ZMod 2) :
    affineTermValue x (affineCoordinateTerm index) =
      z4OfF2 (x index) := by
  simp [affineTermValue, affineCoordinateTerm,
    affineCoefficientLinear_single]

private theorem affineConstantTerm_value (n : ℕ)
    (x : Fin n → ZMod 2) :
    affineTermValue x (affineConstantTerm n) = 1 := by
  simp [affineTermValue, affineConstantTerm, affineCoefficientLinear]

private theorem affinePairTerm_value {n : ℕ}
    (first second : Fin n) (x : Fin n → ZMod 2) :
    affineTermValue x (affinePairTerm first second) =
      z4OfF2 (x first + x second) := by
  simp [affineTermValue, affinePairTerm,
    affineCoefficientLinear_pair]

private theorem affineCoefficientRawExponent_replicate
    {n : ℕ} (term : AffineParityCoefficientTerm n)
    (count : ℕ) (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent (List.replicate count term) x =
      (count : ZMod 4) * affineTermValue x term := by
  simp [affineCoefficientRawExponent_eq_listSum,
    List.sum_replicate, nsmul_eq_mul]

private theorem affineCoefficientRawExponent_flatMap
    {α : Type*} {n : ℕ} (items : List α)
    (terms : α → List (AffineParityCoefficientTerm n))
    (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent (items.flatMap terms) x =
      (items.map (fun item =>
        affineCoefficientRawExponent (terms item) x)).sum := by
  induction items with
  | nil => simp [affineCoefficientRawExponent_eq_listSum]
  | cons head tail ih =>
      simp [affineCoefficientRawExponent_append, ih]

private theorem affinePairCross_identity (first second : ZMod 2) :
    z4OfF2 (first + second) +
      3 * z4OfF2 first + 3 * z4OfF2 second =
    evenLift (first * second) := by
  fin_cases first <;> fin_cases second <;> decide

private alias polynomialBit_zero_or_one := SymPlGH.Shared.booleanBit_zero_or_one

/-- Seven parity terms realize one even mixed monomial when the
Boolean mixed coefficient is one. -/
def affineCrossTerms {n : ℕ} (first second : Fin n)
    (coefficient : ZMod 2) :
    List (AffineParityCoefficientTerm n) :=
  if coefficient = 1 then
    [affinePairTerm first second,
      affineCoordinateTerm first, affineCoordinateTerm first,
      affineCoordinateTerm first,
      affineCoordinateTerm second, affineCoordinateTerm second,
      affineCoordinateTerm second]
  else []

private theorem affineCrossTerms_value {n : ℕ}
    (first second : Fin n) (coefficient : ZMod 2)
    (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent
      (affineCrossTerms first second coefficient) x =
      evenLift (coefficient * x first * x second) := by
  rcases polynomialBit_zero_or_one coefficient with hzero | hone
  · rw [hzero]
    simp [affineCrossTerms, affineCoefficientRawExponent_eq_listSum]
  · rw [hone]
    simp only [one_mul, affineCrossTerms, ite_true,
      affineCoefficientRawExponent_eq_listSum, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil,
      affinePairTerm_value, affineCoordinateTerm_value]
    ring_nf
    simpa [mul_comm] using
      affinePairCross_identity (x first) (x second)

private theorem affineCoefficientRawExponent_finsetFlatMap
    {α : Type*} [DecidableEq α] {n : ℕ} (items : Finset α)
    (terms : α → List (AffineParityCoefficientTerm n))
    (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent (items.toList.flatMap terms) x =
      ∑ item ∈ items, affineCoefficientRawExponent (terms item) x := by
  rw [affineCoefficientRawExponent_flatMap]
  simp

/-- A literal list of affine parity terms for the constant, unary,
and even mixed coefficients of one Cai–Fu polynomial. -/
noncomputable def affinePolynomialTerms {n : ℕ}
    (coeff : CaiFuAffinePolynomial n) :
    List (AffineParityCoefficientTerm n) :=
  List.replicate coeff.constant.val (affineConstantTerm n) ++
    (Finset.univ : Finset (Fin n)).toList.flatMap
      (fun index => List.replicate (coeff.unary index).val
        (affineCoordinateTerm index)) ++
    (affinePolynomialPairs n).toList.flatMap
      (fun pair => affineCrossTerms pair.1 pair.2
        (coeff.cross pair.1 pair.2))

/-- Definition 2.9's printed polynomial equals Definition 2.10's
affine-form sum pointwise, before applying the fourth root of unity. -/
theorem affinePolynomialTerms_rawExponent {n : ℕ}
    (coeff : CaiFuAffinePolynomial n) (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent (affinePolynomialTerms coeff) x =
      coeff.rawExponent x := by
  unfold affinePolynomialTerms CaiFuAffinePolynomial.rawExponent
  rw [affineCoefficientRawExponent_append,
    affineCoefficientRawExponent_append]
  rw [affineCoefficientRawExponent_replicate,
    affineCoefficientRawExponent_finsetFlatMap,
    affineCoefficientRawExponent_finsetFlatMap]
  simp only [affineConstantTerm_value,
    affineCoefficientRawExponent_replicate,
    affineCoordinateTerm_value, affineCrossTerms_value,
    ZMod.natCast_zmod_val, mul_one]
  rw [add_assoc]

/-- Read a list of affine parity terms at the given source ports. -/
def affineParityTermsOnPorts {m n : ℕ} (ports : Fin m → Fin n)
    (terms : List (AffineParityCoefficientTerm m)) : List (AffineParityCoefficientTerm n) :=
  terms.map fun term => ⟨fun j => ∑ i : Fin m, if ports i = j then term.coeff i else 0, term.offset⟩

private theorem affineCoefficientLinear_onPorts {m n : ℕ} (ports : Fin m → Fin n)
    (coeff : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    affineCoefficientLinear (fun j => ∑ i : Fin m, if ports i = j then coeff i else 0) x =
      affineCoefficientLinear coeff (x ∘ ports) := by
  simp only [affineCoefficientLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (ports i)]
  · simp
  · intro j _ different
    simp [different.symm]
  · simp

/-- The raw phase at the source word equals the phase on its
selected coordinates. -/
theorem affineParityTermsOnPorts_rawExponent {m n : ℕ} (ports : Fin m → Fin n)
    (terms : List (AffineParityCoefficientTerm m)) (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent (affineParityTermsOnPorts ports terms) x =
      affineCoefficientRawExponent terms (x ∘ ports) := by
  simp only [affineCoefficientRawExponent_eq_listSum, affineParityTermsOnPorts, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  simp [affineTermValue, affineCoefficientLinear_onPorts]

end SymPlGH.Core

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

end SymPlGH.Bridge
