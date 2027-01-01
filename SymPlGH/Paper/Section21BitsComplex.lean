module

public import SymPlGH.Paper.Section22SeparationBits
public import SymPlGH.Paper.IsingTorus.Torus

/-!
# Lemma 21.3 at the complex points of the Ising torus

The Ising torus `𝒯` of Lemma 21.2 is the image of the tuples of nonzero complex numbers under a
monomial map whose exponents do not depend on the field. At the algebraic points the bit vectors
of Lemma 21.3 read every point of `𝒯` as an Ising product; the reading is a monomial identity in
the parameters, and a monomial identity that holds at all algebraic points is an identity of the
exponents (separate the exponents by distinct primes), so it holds at all complex points.

* `exponents_eq_of_forall_qbar`: exponents of a monomial identity at all algebraic points.
* `prod_zpow_cube`: the Ising product as a monomial.
* `isingProduct_complex`: the first assertion of Lemma 21.3 at every complex point of `𝒯`.
* `bits_of_block`: **Lemma 21.3** as printed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.BitsComplex

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.Paper.SeparationBits
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped BigOperators

/-- A monomial identity at all algebraic points is an identity of the exponents. -/
theorem exponents_eq_of_forall_qbar {n : ℕ} (a b : Fin n → ℤ)
    (h : ∀ z : Fin n → Qbarˣ, ∏ k, z k ^ a k = ∏ k, z k ^ b k) : a = b := by
  let lift : ℚˣ →* Qbarˣ := Units.map (algebraMap ℚ Qbar).toMonoidHom
  have liftInj : Function.Injective lift := by
    intro x y hxy
    apply Units.ext
    exact (algebraMap ℚ Qbar).injective (congrArg (fun u : Qbarˣ => (u : Qbar)) hxy)
  have read (c : Fin n → ℤ) : ∏ k, lift (rationalPrimeUnit (Fin n) k) ^ c k =
      lift (finiteRationalPrimeCharacter (Fin n) (fun k => Multiplicative.ofAdd (c k))) := by
    change _ = lift (∏ k, rationalPrimeUnit (Fin n) k ^ (Multiplicative.toAdd (Multiplicative.ofAdd (c k))))
    simp only [map_prod, map_zpow, toAdd_ofAdd]
  have eq := h (fun k => lift (rationalPrimeUnit (Fin n) k))
  rw [read, read] at eq
  have := finiteRationalPrimeCharacter_injective (Fin n) (liftInj eq)
  funext k
  exact Multiplicative.ofAdd.injective (congrFun this k)

theorem zpow_finsum {G : Type*} [CommGroup G] (a : G) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

/-- The Ising product of monomials as one monomial. -/
theorem prod_zpow_cube {G : Type*} [CommGroup G] {n e : ℕ} (z : Fin n → G) (b0 : Fin n → ℤ)
    (d : Fin e → Fin n → ℤ) (v w : Cube e) :
    ∏ k, z k ^ (b0 k + ∑ j, (if v j = w j then 0 else d j k)) =
      (∏ k, z k ^ b0 k) * ∏ j, (if v j = w j then 1 else ∏ k, z k ^ d j k) := by
  simp only [zpow_add, Finset.prod_mul_distrib, zpow_finsum]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
local notation "Dom" => crossDomains l r

/-- **Lemma 21.3, first assertion, at every complex point of the Ising torus.** For bit vectors
with the conclusion of Lemma 21.3 at the algebraic points, every complex point of the torus `𝒯` is
`c ∏_j η_j^{[s_j(x) ≠ s'_j(y)]}` with `c` and all `η_j` nonzero complex numbers. -/
theorem isingProduct_complex {e m : ℕ} {leftBits rightBits : Fin q ≃ Fin m × Cube e}
    (torus : IsingProductBits D leftBits rightBits) (reduced : D.HasReducedCore)
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    (P : Dom 0 × Dom 1 → ℂˣ) (hP : P ∈ isingTorus D 0 1 ℂ) :
    ∃ (c : ℂˣ) (η : Fin e → ℂˣ), ∀ x y, (P (x, y) : ℂ) =
      (c : ℂ) * cubeCoordinateProduct (fun j => (η j : ℂ))
        (leftBits (D.quotientClass x.val)).2 (rightBits (D.quotientClass y.val)).2 := by
  classical
  let x0 : Dom 0 := leftDomainEquiv l r ⟨0, positiveLeft⟩
  let y00 : Dom 1 := rightDomainEquiv l r ⟨0, positiveRight⟩
  let sx (x : Dom 0) := (leftBits (D.quotientClass x.val)).2
  let sy (y : Dom 1) := (rightBits (D.quotientClass y.val)).2
  by_cases large : ∃ shore : Fin 2, 1 < Fintype.card (Dom shore)
  · obtain ⟨shore, large⟩ := large
    obtain ⟨n, ε, param⟩ := isingTorus_monomialParametrisation.{0} D 0 1
    have hQ := param Qbar
    have hC := param ℂ
    let a0 := (leftBits (D.quotientClass x0.val)).1
    have onto := rightBits_onto (rightBits := rightBits) reduced a0
    let y0 : Dom 1 := Classical.choose (onto (sx x0))
    have hy0 : sy y0 = sx x0 := Classical.choose_spec (onto (sx x0))
    let yj (j : Fin e) : Dom 1 := Classical.choose (onto (Function.update (sx x0) j (!(sx x0 j))))
    have hyj (j : Fin e) : sy (yj j) = Function.update (sx x0) j (!(sx x0 j)) :=
      Classical.choose_spec (onto (Function.update (sx x0) j (!(sx x0 j))))
    let dvec (j : Fin e) (k : Fin n) : ℤ := ε (x0, yj j) k - ε (x0, y0) k
    let bvec (x : Dom 0) (y : Dom 1) (k : Fin n) : ℤ :=
      ε (x0, y0) k + ∑ j, (if sx x j = sy y j then 0 else dvec j k)
    -- the reading of the algebraic points is a monomial identity
    have key (x : Dom 0) (y : Dom 1) : ε (x, y) = bvec x y := by
      apply exponents_eq_of_forall_qbar
      intro z
      let N := monomialMap ε Qbarˣ z
      have hN : N ∈ isingTorus D 0 1 Qbar := (hQ.2.1) ▸ ⟨z, rfl⟩
      obtain ⟨c, η, read⟩ := torus N (respectsActualCrossRelations_of_mem_isingTorus D large hN)
      have hN' (x : Dom 0) (y : Dom 1) : ∏ k, z k ^ ε (x, y) k = N (x, y) := rfl
      have at0 : (N (x0, y0) : Qbar) = c := by
        rw [read]
        unfold cubeCoordinateProduct
        change (c : Qbar) * ∏ j, (if sx x0 j = sy y0 j then (1 : Qbar) else (η j : Qbar)) = c
        rw [hy0]
        simp
      have atj (j : Fin e) : (N (x0, yj j) : Qbar) = c * η j := by
        rw [read]
        unfold cubeCoordinateProduct
        rw [Fintype.prod_eq_single j (fun i hi => by
          change (if sx x0 i = sy (yj j) i then (1 : Qbar) else _) = 1
          rw [hyj j, Function.update_of_ne hi]; exact if_pos rfl)]
        change (c : Qbar) * (if sx x0 j = sy (yj j) j then (1 : Qbar) else (η j : Qbar)) = _
        rw [hyj j, Function.update_self]
        cases sx x0 j <;> simp
      apply Units.ext
      rw [prod_zpow_cube, hN', hN']
      simp only [Units.val_mul, Units.coe_prod, dvec]
      have ratio (j : Fin e) : ((∏ k, z k ^ (ε (x0, yj j) k - ε (x0, y0) k) : Qbarˣ) : Qbar) = η j := by
        have split : (∏ k, z k ^ (ε (x0, yj j) k - ε (x0, y0) k)) =
            (∏ k, z k ^ ε (x0, yj j) k) / ∏ k, z k ^ ε (x0, y0) k := by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun k _ => zpow_sub _ _ _
        rw [split, Units.val_div_eq_div_val, hN', hN', atj, at0]
        field_simp
      rw [read x y, at0]
      unfold cubeCoordinateProduct
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · exact (ratio j).symm
    obtain ⟨w, rfl⟩ := (hC.2.1).symm ▸ hP
    refine ⟨∏ k, w k ^ ε (x0, y0) k, fun j => ∏ k, w k ^ dvec j k, fun x y => ?_⟩
    have hw : monomialMap ε ℂˣ w (x, y) = ∏ k, w k ^ ε (x, y) k := rfl
    rw [hw, key x y, prod_zpow_cube, Units.val_mul]
    unfold cubeCoordinateProduct
    congr 1
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · push Not at large
    have one0 : Fintype.card (Dom 0) ≤ 1 := large 0
    have one1 : Fintype.card (Dom 1) ≤ 1 := large 1
    have sub0 : ∀ x : Dom 0, x = x0 := fun x =>
      Fintype.card_le_one_iff.mp one0 x x0
    have sub1 : ∀ y : Dom 1, y = y00 := fun y =>
      Fintype.card_le_one_iff.mp one1 y y00
    refine ⟨P (x0, y00), fun _ => 1, fun x y => ?_⟩
    rw [sub0 x, sub1 y]
    simp [cubeCoordinateProduct]

/-- **Lemma 21.3** (the bit vectors of a block), as printed. Suppose that the bipartite problem
of the block is not `#P`-hard, and let `exponent` be a monomial parametrisation of the saturated
cross relations (of the Ising torus). There are `e`, `m ≥ 1` and bijections of the twin classes of
the left and of the right side with `[m] × 𝔽₂^e` such that every point of the Ising torus `𝒯`
(every complex point, and in particular every algebraic point) is `c ∏_j η_j^{[s_j(x) ≠ s'_j(y)]}`
with `c` and all `η_j` nonzero, `s(x)`, `s'(y)` the bit-vector coordinates of the classes of `x`
and `y`; and at every prime sample `c` and all `η_j` are positive rational numbers, the `η_j`
different from `1`. -/
theorem bits_of_block_core {g : ℕ} {exponent : Fin l → Fin r → Fin g → ℤ}
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (complete : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
      ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) :
    ∃ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e), 1 ≤ m ∧
      (∀ P ∈ isingTorus D 0 1 ℂ, ∃ (c : ℂˣ) (η : Fin e → ℂˣ), ∀ x y, (P (x, y) : ℂ) =
        (c : ℂ) * cubeCoordinateProduct (fun j => (η j : ℂ))
          (leftBits (D.quotientClass x.val)).2 (rightBits (D.quotientClass y.val)).2) ∧
      IsingProductBits D leftBits rightBits ∧ PrimeSampleBits D exponent leftBits rightBits := by
  obtain ⟨e, m, leftBits, rightBits, torus, primes⟩ :=
    exists_bits_of_parametrisation positiveLeft positiveRight reduced zeroFree invertible notHard complete
  refine ⟨e, m, leftBits, rightBits, ?_, isingProduct_complex torus reduced positiveLeft positiveRight,
    torus, primes⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · exfalso
    subst h
    exact (leftBits (D.quotientClass (leftDomainEquiv l r ⟨0, positiveLeft⟩).val)).1.elim0
  · exact h

end SymPlGH.Paper.BitsComplex
