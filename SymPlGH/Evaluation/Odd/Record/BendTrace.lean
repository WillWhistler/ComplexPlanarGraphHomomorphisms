module

public import SymPlGH.Evaluation.Odd.Record.StandardBends
public import SymPlGH.Evaluation.Odd.Record.WordSnake

/-!
# The bend trace of a word is the ordinary trace (Section 15)

Lemma 15.17 and Section 13.

For a word `w` the bend trace of an opened endomorphism `A` of `w` is
`cup_w^* (A ⊗ 1_{w^v}) cup_w : [] → []`, with the nested cup `cup_w` (`cupWord`). With standard bends
and the snake identities:

* `capMat_eq_conj`, `cupMat_isometry`: the nested cap of a word is the conjugate transpose of its nested
  cup, and the nested cup is an isometry;
* `atUnit_cupWord`: the nested cup is `1_R ⊗ cup_w` at the unit (the unit passes every word,
  `wordC_unit`, and the nested cup is left-linear);
* `trace_bendTrace`: the trace of the bend trace is the trace of `A` (at the unit);
* `trace_bendTrace_comm`: **the bend trace is cyclic**, `tr cup^*(A B ⊗ 1) cup = tr cup^*(B A ⊗ 1) cup`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **With standard bends the nested cap is the conjugate transpose of the nested cup.** -/
theorem capMat_eq_conj (hb : R.StandardBends) :
    ∀ (w : List (Fin R.letters)) (y : WordIdx R.letterDim (R.revDual w)) (x : WordIdx R.letterDim w),
      R.capMat w y x = R.conj (R.cupMat w x y)
  | [], y, x => by
    have e : ∀ s t : Unit, (1 : Matrix Unit Unit L.K) s t = 1 := fun s t => by cases s; cases t; rfl
    exact (e y x).trans ((map_one R.conj).symm.trans (congrArg R.conj (e x y).symm))
  | a :: w, y, x => by
    change R.capMat w (R.revSplit a w y).1 x.2 * R.cap a () ((R.revSplit a w y).2, (x.1, ())) =
      R.conj (R.cup a (x.1, ((R.revSplit a w y).2, ())) () * R.cupMat w x.2 (R.revSplit a w y).1)
    rw [capMat_eq_conj hb w, hb, map_mul, mul_comm]

/-- **With standard bends the nested cup is an isometry.** -/
theorem cupMat_isometry (hs : R.Snake) (hb : R.StandardBends) (w : List (Fin R.letters))
    (x x' : WordIdx R.letterDim w) :
    ∑ y, R.cupMat w x y * R.conj (R.cupMat w x' y) = if x = x' then 1 else 0 := by
  have h := congrFun (congrFun (cupMat_mul_capMat hs w) x) x'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun y _ => by rw [capMat_eq_conj hb]

variable (laws : R.Laws)

include laws in
/-- **The unit passes every word**: `c_w (1 ⊗ y) = y ⊗ 1`. -/
theorem wordC_unit : ∀ (w : List (Fin R.letters)) (y' y : WordIdx R.letterDim w) (v : R.Reg),
    ∑ u, R.unit u * wordC R.passage w (y', v) (u, y) = if y' = y then R.unit v else 0
  | [], y', y, v => by
    simp only [wordC, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  | a :: w, y', y, v => by
    simp only [wordC, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ t, ∑ u, R.unit u * (R.passage a (y'.1, t) (u, y.1) * wordC R.passage w (y'.2, v) (t, y.2)) =
        (if y'.1 = y.1 then R.unit t else 0) * wordC R.passage w (y'.2, v) (t, y.2) := by
      intro t
      rw [← laws.passage_unit a y'.1 t y.1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by ring
    simp only [e]
    by_cases h1 : y'.1 = y.1
    · simp only [h1, ↓reduceIte]
      rw [wordC_unit w y'.2 y.2 v]
      by_cases h2 : y'.2 = y.2
      · have : y' = y := Prod.ext h1 h2
        simp [this]
      · have : y' ≠ y := fun h => h2 (by rw [h])
        simp [h2, this]
    · have : y' ≠ y := fun h => h1 (by rw [h])
      simp [h1, this]

/-- The opened identity is the identity at the unit. -/
theorem atUnit_oid_one (u : List (Fin R.letters)) : atUnit (R.regAlgebra laws) (oid laws u) = 1 := by
  rw [oid_eq_leftExtend, atUnit_leftExtend]

/-- **`A ⊗ 1` at the unit** is `A ⊗ 1` in the split coordinates. -/
theorem atUnit_otensor_oid {u v : List (Fin R.letters)} (A : R.OMap u v) (x : List (Fin R.letters))
    (p : R.Reg × WordIdx R.letterDim (v ++ x)) (q : R.Reg × WordIdx R.letterDim (u ++ x)) :
    atUnit (R.regAlgebra laws) (otensor laws A (oid laws x)) p q =
      atUnit (R.regAlgebra laws) A (p.1, (appendEquiv R.letterDim v x p.2).1)
          (q.1, (appendEquiv R.letterDim u x q.2).1) *
        (if (appendEquiv R.letterDim v x p.2).2 = (appendEquiv R.letterDim u x q.2).2 then 1 else 0) := by
  rw [atUnit_otensor]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, tensorConj,
    Matrix.of_apply, atUnit_oid_one, Matrix.one_apply, Prod.mk.injEq]
  set a := (appendEquiv R.letterDim v x p.2).1
  set b := (appendEquiv R.letterDim v x p.2).2
  set a' := (appendEquiv R.letterDim u x q.2).1
  set b' := (appendEquiv R.letterDim u x q.2).2
  set P := wordPassage (R.refPassage laws) u
  have hc : (atUnit (R.regAlgebra laws) A * P.cinv * P.c) (p.1, a) (q.1, a') =
      atUnit (R.regAlgebra laws) A (p.1, a) (q.1, a') := by
    rw [Matrix.mul_assoc, P.cinv_c, Matrix.mul_one]
  rw [← hc, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hb : b = b'
  · simp only [hb, and_true, ↓reduceIte, mul_one]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single s (fun s₂ _ h => by simp [h]) (by simp)]
    simp
  · simp only [hb, and_false, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]

/-- A left-linear state is determined by its value on the unit: two matrices `R ⊗ [] → R ⊗ V` commuting
with the left multiplications agree when they agree on the unit. -/
theorem eq_of_leftComm_unit {V : Type} [Fintype V] [DecidableEq V]
    (X Y : Matrix (R.Reg × V) (R.Reg × Unit) L.K)
    (hX : ∀ z, (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix V V L.K)) * X =
      X * (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix Unit Unit L.K)))
    (hY : ∀ z, (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix V V L.K)) * Y =
      Y * (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix Unit Unit L.K)))
    (h : X *ᵥ (fun q => R.unit q.1) = Y *ᵥ (fun q => R.unit q.1)) : X = Y := by
  have hu : ∀ z : R.Reg → L.K,
      (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix Unit Unit L.K)) *ᵥ (fun q => R.unit q.1) =
        fun q => z q.1 := by
    intro z
    funext ⟨i, ⟨⟩⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      leftMulR, Matrix.of_apply, Fintype.sum_unique, ↓reduceIte, mul_one]
    change ∑ b, (∑ a, R.mul i (a, b) * z a) * R.unit b = z i
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have := fun a => laws.mul_unit i a
    calc ∑ a, ∑ b, R.mul i (a, b) * z a * R.unit b = ∑ a, z a * ∑ b, R.unit b * R.mul i (a, b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = z i := by
          simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcol : ∀ z : R.Reg → L.K, X *ᵥ (fun q => z q.1) = Y *ᵥ (fun q => z q.1) := by
    intro z
    rw [← hu z, mulVec_mulVec, mulVec_mulVec, ← hX z, ← hY z, ← mulVec_mulVec, ← mulVec_mulVec, h]
  ext p ⟨r, ⟨⟩⟩
  have := congrFun (hcol (Pi.single r 1)) p
  simpa [mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply] using this

/-- **The nested cup at the unit** is `1_R ⊗ cup_w`. -/
theorem atUnit_cupWord (w : List (Fin R.letters)) :
    atUnit (R.regAlgebra laws) (cupWord laws w) =
      Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * R.cupFlat w p.2 q.2 := by
  apply eq_of_leftComm_unit laws
  · exact (obimod_cupWord laws w).2.1
  · intro z
    ext ⟨r₀, z₀⟩ ⟨r', ⟨⟩⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fintype.sum_unique]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact mul_comm _ _
  · rw [cupWord_eq, ocomplete, completion_eq_leftExtend, atUnit_leftExtend, conjugate]
    set P := wordPassage (R.refPassage laws) (w ++ R.revDual w)
    have hc : P.c *ᵥ (fun q : R.Reg × WordIdx R.letterDim (w ++ R.revDual w) => R.unit q.1 * R.cupFlat w q.2 ()) =
        fun q => R.cupFlat w q.1 () * R.unit q.2 := by
      funext ⟨z, v⟩
      simp only [P, wordPassage_c, mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have e : ∀ z₀, ∑ u, wordC (fun a => (R.refPassage laws a).c) (w ++ R.revDual w) (z, v) (u, z₀) *
          (R.unit u * R.cupFlat w z₀ ()) = (if z = z₀ then R.unit v else 0) * R.cupFlat w z₀ () := by
        intro z₀
        rw [← wordC_unit laws (w ++ R.revDual w) z z₀ v, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by
          change wordC R.passage _ _ _ * _ = _
          ring
      simp only [e, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have h1 : (wordPassage (R.refPassage laws) []).c *ᵥ (fun q : R.Reg × Unit => R.unit q.1) =
        fun q => R.unit q.2 := by
      funext ⟨⟨⟩, v⟩
      simp only [wordPassage_c, wordC, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_unique]
    have h2 : (R.cupFlat w ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *ᵥ (fun q : Unit × R.Reg => R.unit q.2) =
        fun q => R.cupFlat w q.1 () * R.unit q.2 := by
      funext ⟨z, v⟩
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Fintype.sum_unique]
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    change P.cinv *ᵥ ((R.cupFlat w ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *ᵥ
      ((wordPassage (R.refPassage laws) []).c *ᵥ fun q : R.Reg × Unit => R.unit q.1)) = _
    rw [h1, h2, ← hc, mulVec_mulVec, P.cinv_c, one_mulVec]
    funext ⟨r, z⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_unique]
    ring

/-- **The bend trace** `cup_w^* (A ⊗ 1) cup_w : [] → []` of an opened endomorphism of a word. -/
def bendTrace (w : List (Fin R.letters)) (A : R.OMap w w) : R.OMap [] [] :=
  ocomp laws (oadj laws (cupWord laws w)) (ocomp laws (otensor laws A (oid laws (R.revDual w))) (cupWord laws w))

/-- **The trace of the bend trace is the trace of the map** (Lemma 15.17: with standard bends the
contractions are ordinary traces). -/
theorem trace_bendTrace (hs : R.Snake) (hb : R.StandardBends) (w : List (Fin R.letters)) (A : R.OMap w w) :
    Matrix.trace (atUnit (R.regAlgebra laws) (bendTrace laws w A)) =
      Matrix.trace (atUnit (R.regAlgebra laws) A) := by
  set C := atUnit (R.regAlgebra laws) (cupWord laws w)
  set Z := atUnit (R.regAlgebra laws) (otensor laws A (oid laws (R.revDual w)))
  have e1 : atUnit (R.regAlgebra laws) (bendTrace laws w A) = R.adj C * (Z * C) := by
    unfold bendTrace ocomp
    rw [atUnit_compNode, atUnit_compNode, atUnit_oadj]
  have hC : ∀ q p, C q p = (if q.1 = p.1 then 1 else 0) * R.cupFlat w q.2 p.2 := fun q p => by
    show atUnit (R.regAlgebra laws) (cupWord laws w) q p = _
    rw [atUnit_cupWord laws w]
    rfl
  have key : ∀ r : R.Reg, (R.adj C * (Z * C)) (r, ()) (r, ()) =
      ∑ y, atUnit (R.regAlgebra laws) A (r, y) (r, y) := by
    intro r
    simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, hC]
    simp only [apply_ite R.conj, map_zero, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    set E := appendEquiv R.letterDim w (R.revDual w)
    set Aa : WordIdx R.letterDim w → WordIdx R.letterDim w → L.K :=
      fun y y' => atUnit (R.regAlgebra laws) A (r, y) (r, y')
    have hZ : ∀ z z', Z (r, z) (r, z') = Aa (E z).1 (E z').1 * (if (E z).2 = (E z').2 then 1 else 0) :=
      fun z z' => atUnit_otensor_oid laws A (R.revDual w) (r, z) (r, z')
    have hM : ∀ z, R.cupFlat w z () = R.cupMat w (E z).1 (E z).2 := fun z => rfl
    calc ∑ x, R.conj (R.cupFlat w x ()) * ∑ x_1, Z (r, x) (r, x_1) * R.cupFlat w x_1 ()
        = ∑ p : WordIdx R.letterDim w × WordIdx R.letterDim (R.revDual w), R.conj (R.cupMat w p.1 p.2) *
            ∑ q : WordIdx R.letterDim w × WordIdx R.letterDim (R.revDual w),
              (Aa p.1 q.1 * (if p.2 = q.2 then 1 else 0)) * R.cupMat w q.1 q.2 := by
          refine Fintype.sum_equiv E _ _ (fun x => ?_)
          rw [hM]
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          exact Fintype.sum_equiv E _ _ (fun x' => by rw [hZ, hM])
      _ = ∑ y, ∑ y', R.conj (R.cupMat w y y') * ∑ y₂, Aa y y₂ * R.cupMat w y₂ y' := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
          simp
      _ = ∑ y, ∑ y₂, Aa y y₂ * ∑ y', R.cupMat w y₂ y' * R.conj (R.cupMat w y y') := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y' _ => by ring
      _ = ∑ y, Aa y y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [cupMat_isometry hs hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
  rw [e1, Matrix.trace, Matrix.trace, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_unique]
  exact key r

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
