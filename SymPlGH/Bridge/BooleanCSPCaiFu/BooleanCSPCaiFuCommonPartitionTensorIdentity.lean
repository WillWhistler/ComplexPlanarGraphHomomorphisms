module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSimultaneousUnaryShrink
/-!
# Cai–Fu Theorem 3.5: common-partition tensor contraction

After the primitive common partition is chosen and every irrelevant
block is reduced to a unary factor, the remaining operation is a
product of independent Boolean sums. This module proves the exact
tensor contraction identity and its rank-two consequence. It starts
from explicit factor tables and their pointwise linear relation; the
extraction of those factors from Cai–Fu's primitive decomposition is
kept as a separate structural obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The product of `[1,choice index]` weights on an assignment to the
blocks being contracted. -/
def caiFuCommonBlockWeight
    {K Index : Type} [Field K] [Fintype Index]
    (choice : Index → K) (bits : Index → Fin 2) : K :=
  ∏ index : Index,
    if bits index = 0 then (1 : K) else choice index

/-- A product of factor values over the common partition. -/
def caiFuCommonBlockProduct
    {K Index : Type} [Field K] [Fintype Index]
    (factor : Index → Fin 2 → K) (bits : Index → Fin 2) : K :=
  ∏ index : Index, factor index (bits index)

/-- Sum over every assignment of the blocks being contracted. -/
noncomputable def caiFuCommonBlockContraction
    {K Index : Type} [Field K] [Fintype Index]
    (choice : Index → K) (factor : Index → Fin 2 → K) : K :=
  ∑ bits : Index → Fin 2,
    caiFuCommonBlockWeight choice bits *
      caiFuCommonBlockProduct factor bits

/-- Independent block contractions multiply. This is the exact
finite distributive law underlying Cai–Fu's scalar coefficients. -/
theorem caiFuCommonBlockContraction_eq_product
    {K Index : Type} [Field K] [Fintype Index]
    (choice : Index → K) (factor : Index → Fin 2 → K) :
    caiFuCommonBlockContraction choice factor =
      ∏ index : Index,
        caiFuUnaryValue (factor index) (choice index) := by
  classical
  unfold caiFuCommonBlockContraction
  calc
    (∑ bits : Index → Fin 2,
      caiFuCommonBlockWeight choice bits *
        caiFuCommonBlockProduct factor bits) =
        ∑ bits : Index → Fin 2,
          ∏ index : Index,
            (if bits index = 0 then (1 : K)
              else choice index) * factor index (bits index) := by
          apply Finset.sum_congr rfl
          intro bits _
          simp only [caiFuCommonBlockWeight,
            caiFuCommonBlockProduct, Finset.prod_mul_distrib]
    _ = ∏ index : Index,
          ∑ state : Fin 2,
            (if state = 0 then (1 : K)
              else choice index) * factor index state := by
          rw [Fintype.prod_sum]
    _ = ∏ index : Index,
          caiFuUnaryValue (factor index) (choice index) := by
          apply Finset.prod_congr rfl
          intro index _
          simp [Fin.sum_univ_two, caiFuUnaryValue]

/-- Contract a tensor with two retained factor blocks and a family
of unary blocks. -/
noncomputable def caiFuTwoBlockContractedTensor
    {K Index I J : Type} [Field K] [Fintype Index]
    (choice : Index → K)
    (first : I → K) (second : J → K)
    (factor : Index → Fin 2 → K)
    (i : I) (j : J) : K :=
  ∑ bits : Index → Fin 2,
    caiFuCommonBlockWeight choice bits *
      (first i * second j * caiFuCommonBlockProduct factor bits)

/-- The retained tensor factors leave the sum, while the contracted
blocks become the product of their two-entry unary contractions. -/
theorem caiFuTwoBlockContractedTensor_eq
    {K Index I J : Type} [Field K] [Fintype Index]
    (choice : Index → K)
    (first : I → K) (second : J → K)
    (factor : Index → Fin 2 → K)
    (i : I) (j : J) :
    caiFuTwoBlockContractedTensor choice first second factor i j =
      first i * second j *
        ∏ index : Index,
          caiFuUnaryValue (factor index) (choice index) := by
  classical
  unfold caiFuTwoBlockContractedTensor
  calc
    (∑ bits : Index → Fin 2,
      caiFuCommonBlockWeight choice bits *
        (first i * second j *
          caiFuCommonBlockProduct factor bits)) =
        (first i * second j) *
          caiFuCommonBlockContraction choice factor := by
          unfold caiFuCommonBlockContraction
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro bits _
          ring
    _ = _ := by rw [caiFuCommonBlockContraction_eq_product]

/-- A pointwise relation between three common-partition tensors
survives contraction with arbitrary normalized unary weights, with
the exact scalar products displayed. This is the tensor identity
invoked before the rank argument in Cai–Fu Theorem 3.5. -/
theorem caiFuCommonPartition_contractedRelation
    {K Index I J : Type} [Field K] [Fintype Index]
    (choice : Index → K)
    (p₁ q₁ r₁ : I → K) (p₂ q₂ r₂ : J → K)
    (p q r : Index → Fin 2 → K)
    (a b c : K)
    (hrelation : ∀ i j bits,
      (b - a) *
        (r₁ i * r₂ j * caiFuCommonBlockProduct r bits) =
      (b - c) *
        (p₁ i * p₂ j * caiFuCommonBlockProduct p bits) +
      (c - a) *
        (q₁ i * q₂ j * caiFuCommonBlockProduct q bits))
    (i : I) (j : J) :
    ((b - a) *
      ∏ index : Index,
        caiFuUnaryValue (r index) (choice index)) *
        r₁ i * r₂ j =
    ((b - c) *
      ∏ index : Index,
        caiFuUnaryValue (p index) (choice index)) *
        p₁ i * p₂ j +
    ((c - a) *
      ∏ index : Index,
        caiFuUnaryValue (q index) (choice index)) *
        q₁ i * q₂ j := by
  classical
  have hsum :
      (b - a) *
        caiFuTwoBlockContractedTensor choice r₁ r₂ r i j =
      (b - c) *
        caiFuTwoBlockContractedTensor choice p₁ p₂ p i j +
      (c - a) *
        caiFuTwoBlockContractedTensor choice q₁ q₂ q i j := by
    unfold caiFuTwoBlockContractedTensor
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro bits _
    have h := hrelation i j bits
    calc
      (b - a) *
          (caiFuCommonBlockWeight choice bits *
            (r₁ i * r₂ j * caiFuCommonBlockProduct r bits)) =
        caiFuCommonBlockWeight choice bits *
          ((b - a) *
            (r₁ i * r₂ j * caiFuCommonBlockProduct r bits)) := by ring
      _ = caiFuCommonBlockWeight choice bits *
          ((b - c) *
            (p₁ i * p₂ j * caiFuCommonBlockProduct p bits) +
          (c - a) *
            (q₁ i * q₂ j * caiFuCommonBlockProduct q bits)) := by
          rw [h]
      _ = (b - c) *
            (caiFuCommonBlockWeight choice bits *
              (p₁ i * p₂ j * caiFuCommonBlockProduct p bits)) +
          (c - a) *
            (caiFuCommonBlockWeight choice bits *
              (q₁ i * q₂ j * caiFuCommonBlockProduct q bits)) := by ring
  rw [caiFuTwoBlockContractedTensor_eq,
    caiFuTwoBlockContractedTensor_eq,
    caiFuTwoBlockContractedTensor_eq] at hsum
  calc
    ((b - a) *
      ∏ index : Index,
        caiFuUnaryValue (r index) (choice index)) *
        r₁ i * r₂ j =
      (b - a) *
        (r₁ i * r₂ j *
          ∏ index : Index,
            caiFuUnaryValue (r index) (choice index)) := by ring
    _ = (b - c) *
          (p₁ i * p₂ j *
            ∏ index : Index,
              caiFuUnaryValue (p index) (choice index)) +
        (c - a) *
          (q₁ i * q₂ j *
            ∏ index : Index,
              caiFuUnaryValue (q index) (choice index)) := hsum
    _ = _ := by ring

/-- Cai–Fu's two-independent-block contradiction at the level of an
explicit common factor decomposition. The exact contraction identity
is derived from the pointwise relation; the three available unary
weights are used to make both first and second coefficient products
nonzero. No hypothesis about the third coefficient is needed. -/
theorem caiFuCommonPartition_rankContradiction
    {K Index I J : Type} [Field K] [Fintype Index]
    (p₁ q₁ r₁ : I → K) (p₂ q₂ r₂ : J → K)
    (p q r : Index → Fin 2 → K)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpVector : ∀ index, p index 0 ≠ 0 ∨ p index 1 ≠ 0)
    (hqVector : ∀ index, q index 0 ≠ 0 ∨ q index 1 ≠ 0)
    (hfirstIndependent : ∀ x y : K,
      (∀ i, x * p₁ i + y * q₁ i = 0) → x = 0 ∧ y = 0)
    (hsecondIndependent : ∀ x y : K,
      (∀ j, x * p₂ j + y * q₂ j = 0) → x = 0 ∧ y = 0)
    (hrelation : ∀ i j bits,
      (b - a) *
        (r₁ i * r₂ j * caiFuCommonBlockProduct r bits) =
      (b - c) *
        (p₁ i * p₂ j * caiFuCommonBlockProduct p bits) +
      (c - a) *
        (q₁ i * q₂ j * caiFuCommonBlockProduct q bits)) : False := by
  classical
  obtain ⟨choice, _, hpProduct, hqProduct⟩ :=
    caiFuFiniteBlocks_simultaneousUnaryShrink
      (Finset.univ : Finset Index) p q a b c
      hab hac hbc hpVector hqVector
  have hpProduct' :
      (∏ index : Index,
        caiFuUnaryValue (p index) (choice index)) ≠ 0 := by
    simpa using hpProduct
  have hqProduct' :
      (∏ index : Index,
        caiFuUnaryValue (q index) (choice index)) ≠ 0 := by
    simpa using hqProduct
  apply caiFuTwoIndependentPairs_contradiction
    p₁ q₁ r₁ p₂ q₂ r₂
    ((b - c) *
      ∏ index : Index,
        caiFuUnaryValue (p index) (choice index))
    ((c - a) *
      ∏ index : Index,
        caiFuUnaryValue (q index) (choice index))
    ((b - a) *
      ∏ index : Index,
        caiFuUnaryValue (r index) (choice index))
    (mul_ne_zero (sub_ne_zero.mpr hbc) hpProduct')
    (mul_ne_zero (sub_ne_zero.mpr hac.symm) hqProduct')
    hfirstIndependent hsecondIndependent
  intro i j
  exact caiFuCommonPartition_contractedRelation
    choice p₁ q₁ r₁ p₂ q₂ r₂ p q r a b c
      hrelation i j

end SymPlGH.Bridge
