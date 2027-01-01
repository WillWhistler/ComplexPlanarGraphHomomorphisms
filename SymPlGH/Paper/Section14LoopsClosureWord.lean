module

public import SymPlGH.Paper.Section14LoopsWeightBridge
public import SymPlGH.Evaluation.Odd.Record.CupStates

/-!
# The closure of a map round the left of a string (Lemma 14.49, (14.closure))

At a record datum with Morita lines, lifted letters and the genuine cups and caps of their pair words (`LoopCaps`):
for a string `W` at a lift and a map `Ψ` of `F(Y_W) = R ⊗ Y_W` commuting with both actions, the closure of `Ψ` by
the cup and the pairing of the string drawn round its left is the partial trace over `Y_W` of `c Ψ c^{-1}`
(`wordLoop`). It is the multiplication by an element of the centre of `R` whose coordinate at the block `c'` is
`n_{c'}^{-2} tr(Ψ ρ(z_{c'}))` (`wordLoop_closure`).

* `closure1_comm`: the closure over one letter of a map commuting with the left multiplications commutes with them:
  it is the cup of the pair word, the map passed on the right letter, and the cap, all left-linear
  (`LoopCaps.cup_natural`, `LoopCaps.cap_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LoopsBridge

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}

theorem passLeft_lifted (T : LiftedLetters R n H) (w : List (Fin n)) (l : H) :
    (wordPassageAt T.σ (T.passage laws) w l).PassLeft (R.regAlgebra laws) :=
  passLeft_wordPassageAt T.σ _ (T.passage laws) (fun l a => (R.passLeft_letter laws _).reindex _) w l

include K in
theorem cup_twisted (hA : TwistLaws R A act) (ρ : H) (a : Fin n) (x : R.Reg → L.K) :
    conjugate (RefPassage.trivial R.Reg L.K) (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ)
        (pairCup (L := L) T.dim (K.dual a) a) *
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Unit Unit L.K)) =
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim [K.dual a, a]) (WordIdx T.dim [K.dual a, a]) L.K)) *
      conjugate (RefPassage.trivial R.Reg L.K) (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ)
        (pairCup (L := L) T.dim (K.dual a) a) := by
  have hN := LoopCaps.twistedBy_cast (K.cup_input a) (K.cup_output a) (K.cup_mat a) ρ (K.cup_natural a ρ)
  rw [K.nodeTwist_cup a ρ, hA.one, K.leftLift_pair a ρ] at hN
  have h := hN x
  rw [Matrix.one_mulVec] at h
  exact h

include K in
theorem cap_twisted (hA : TwistLaws R A act) (ρ : H) (a : Fin n) (x : R.Reg → L.K) :
    conjugate (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ) (RefPassage.trivial R.Reg L.K)
        (pairCap (L := L) T.dim (K.dual a) a) *
      (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx T.dim [K.dual a, a]) (WordIdx T.dim [K.dual a, a]) L.K)) =
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Unit Unit L.K)) *
      conjugate (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ) (RefPassage.trivial R.Reg L.K)
        (pairCap (L := L) T.dim (K.dual a) a) := by
  have hN := LoopCaps.twistedBy_cast (K.cap_input a) (K.cap_output a) (K.cap_mat a) ρ (K.cap_natural a ρ)
  rw [K.nodeTwist_cap a ρ, hA.one, K.leftLift_pair a ρ] at hN
  have h := hN x
  rw [Matrix.one_mulVec] at h
  exact h

/-- **The closure round the left by a passage**: the partial trace over `Y` of `c Ψ c^{-1}`. -/
def wordLoopP {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    (Ψ : Matrix (R.Reg × Y) (R.Reg × Y) L.K) : Matrix R.Reg R.Reg L.K :=
  Matrix.of fun s r => ∑ y, (P.c * Ψ * P.cinv) (y, s) (y, r)

include K in
theorem closure1_value (ρ : H) (a : Fin n) (Sm : Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)
    (s r : R.Reg) :
    (conjugate (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ) (RefPassage.trivial R.Reg L.K)
        (pairCap (L := L) T.dim (K.dual a) a) *
      ((R.loopMap (wordPassageAt T.σ (T.passage laws) [K.dual a] ρ) Sm).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim [K.dual a] [a]))
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim [K.dual a] [a])) :
          Matrix (R.Reg × WordIdx T.dim [K.dual a, a]) (R.Reg × WordIdx T.dim [K.dual a, a]) L.K) *
      conjugate (RefPassage.trivial R.Reg L.K) (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ)
        (pairCup (L := L) T.dim (K.dual a) a)) (s, ()) (r, ()) =
    wordLoopP (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] ρ)) Sm s r := by
  have hl : wordPerm T.σ [K.dual a] * ρ = leftLift T.σ [a] ρ := by
    have hx : T.σ (K.dual a) = (T.σ a)⁻¹ := eq_inv_of_mul_eq_one_right (K.sigma_dual a)
    simp only [leftLift, wordPerm_cons, wordPerm_nil, one_mul, hx]
  rw [RecordDatum.loop_value_trace (wordPassageAt T.σ (T.passage laws) [K.dual a] ρ)
    (wordPassageAt T.σ (T.passage laws) [a] (wordPerm T.σ [K.dual a] * ρ)) (appendEquiv T.dim [K.dual a] [a])
    (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ)
    (wordPassageAt_append_c T.σ (T.passage laws) [K.dual a] [a] ρ _ rfl)
    (wordPassageAt_append_cinv T.σ (T.passage laws) [K.dual a] [a] ρ _ rfl), hl]
  exact LoopCaps.sum_pairs (K.dual a) a (K.dim_dual a) (fun w w' =>
    ((wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] ρ)).c * Sm *
      (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] ρ)).cinv) (w, s) (w', r))

theorem loopMap_leftComm {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) (hP : P.PassLeft (R.regAlgebra laws)) {Sm : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * Sm =
      Sm * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K))) (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K)) * R.loopMap P Sm =
      R.loopMap P Sm * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K)) := by
  rw [R.kron_one_eq_firstOn]
  exact R.firstOn_passOn_comm P (leftMul_kron_rightLin P hP x) hS

theorem kron_one_submatrix_equiv {Y Z : Type} [DecidableEq Y] [DecidableEq Z] (N : Matrix R.Reg R.Reg L.K)
    (e : Z ≃ Y) :
    (N ⊗ₖ (1 : Matrix Z Z L.K)) =
      (N ⊗ₖ (1 : Matrix Y Y L.K)).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e)
        (Equiv.prodCongr (Equiv.refl R.Reg) e) := by
  ext ⟨i, z⟩ ⟨b, z'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]

include K in
/-- **The closure over one letter commutes with the left multiplications** when the closed map does: it is the cap
of the pair word, the map passed on the right letter, and the cup, all left-linear. -/
theorem closure1_comm (hA : TwistLaws R A act) (ρ : H) (a : Fin n)
    {Sm : Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) * Sm =
      Sm * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)))
    (x : R.Reg → L.K) :
    wordLoopP (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] ρ)) Sm * leftMulR (R.regAlgebra laws) x =
      leftMulR (R.regAlgebra laws) x * wordLoopP (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] ρ)) Sm := by
  set e' := Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim [K.dual a] [a])
  set mid : Matrix (R.Reg × WordIdx T.dim [K.dual a, a]) (R.Reg × WordIdx T.dim [K.dual a, a]) L.K :=
    (R.loopMap (wordPassageAt T.σ (T.passage laws) [K.dual a] ρ) Sm).submatrix e' e'
  set cup' := conjugate (RefPassage.trivial R.Reg L.K) (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ)
    (pairCup (L := L) T.dim (K.dual a) a)
  set cap' := conjugate (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ) (RefPassage.trivial R.Reg L.K)
    (pairCap (L := L) T.dim (K.dual a) a)
  have hmid : (leftMulR (R.regAlgebra laws) x ⊗ₖ
      (1 : Matrix (WordIdx T.dim [K.dual a, a]) (WordIdx T.dim [K.dual a, a]) L.K)) * mid =
      mid * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx T.dim [K.dual a, a]) (WordIdx T.dim [K.dual a, a]) L.K)) := by
    rw [kron_one_submatrix_equiv _ (appendEquiv T.dim [K.dual a] [a])]
    simp only [mid, e', Matrix.submatrix_mul_equiv]
    rw [loopMap_leftComm _ (passLeft_lifted T [K.dual a] ρ) hS x]
  have hU : cap' * mid * cup' * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Unit Unit L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Unit Unit L.K)) * (cap' * mid * cup') := by
    rw [Matrix.mul_assoc, cup_twisted K hA ρ a x, ← Matrix.mul_assoc, Matrix.mul_assoc cap', ← hmid,
      ← Matrix.mul_assoc, cap_twisted K hA ρ a x]
    simp only [Matrix.mul_assoc]
    rfl
  have hV : ∀ s r, wordLoopP (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] ρ)) Sm s r =
      (cap' * mid * cup') (s, ()) (r, ()) := fun s r => (closure1_value K ρ a Sm s r).symm
  generalize cap' * mid * cup' = U at hU hV
  ext s r
  have e := congrFun (congrFun hU (s, ())) (r, ())
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_true, mul_one, one_mul] at e
  simp only [Matrix.mul_apply, hV]
  exact e

section Cable

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- **The closure over the first factor** of a map of `R ⊗ (Y ⊗ W)`: the partial trace over `Y` of the map passed
through the passage of `Y`, a map of `R ⊗ W`. -/
def closeFirst (P : RefPassage R.Reg Y L.K) (Ψ : Matrix (R.Reg × (Y × W)) (R.Reg × (Y × W)) L.K) :
    Matrix (R.Reg × W) (R.Reg × W) L.K :=
  Matrix.of fun p q => ∑ y, (passFirst P W * Ψ * passFirstInv P W) (y, p) (y, q)

/-- **The closure round a string `Y W` is the closure round `W` of the closure over `Y`.** -/
theorem wordLoopP_cable (P : RefPassage R.Reg Y L.K) (P' : RefPassage R.Reg W L.K)
    (Ψ : Matrix (R.Reg × (Y × W)) (R.Reg × (Y × W)) L.K) :
    wordLoopP (P.cable P') Ψ = wordLoopP P' (closeFirst P Ψ) := by
  rw [wordLoopP, RecordDatum.cable_c_passFirst, RecordDatum.cable_cinv_passFirstInv]
  set Φ := passFirst P W * Ψ * passFirstInv P W with hΦ
  have hrw : ((1 : Matrix Y Y L.K) ⊗ₖ P'.c).submatrix (Equiv.prodAssoc Y W R.Reg) id * passFirst P W * Ψ *
      (passFirstInv P W * ((1 : Matrix Y Y L.K) ⊗ₖ P'.cinv).submatrix id (Equiv.prodAssoc Y W R.Reg)) =
      ((1 : Matrix Y Y L.K) ⊗ₖ P'.c).submatrix (Equiv.prodAssoc Y W R.Reg) id * Φ *
        ((1 : Matrix Y Y L.K) ⊗ₖ P'.cinv).submatrix id (Equiv.prodAssoc Y W R.Reg) := by
    simp only [hΦ, Matrix.mul_assoc]
  rw [hrw]
  ext s r
  simp only [wordLoopP, closeFirst, Matrix.of_apply, ← hΦ]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, id, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]

theorem passFirst_mul_passOn (P : RefPassage R.Reg Y L.K) (S' : Matrix (R.Reg × W) (R.Reg × W) L.K) :
    passFirst P W * passOn P S' = onSecond Y S' * passFirst P W := by
  rw [passOn, ← Matrix.mul_assoc, ← Matrix.mul_assoc, passFirst_mul_inv, Matrix.one_mul]

/-- The partial trace over `Y`. -/
def ptrFirst {X : Type} (Φ : Matrix (Y × X) (Y × X) L.K) : Matrix X X L.K := Matrix.of fun p q => ∑ y, Φ (y, p) (y, q)

omit [DecidableEq W] in
theorem ptrFirst_mul_onSecond [DecidableEq W] (Φ : Matrix (Y × (R.Reg × W)) (Y × (R.Reg × W)) L.K)
    (B : Matrix (R.Reg × W) (R.Reg × W) L.K) : ptrFirst (Φ * onSecond Y B) = ptrFirst Φ * B := by
  ext p q
  simp only [ptrFirst, onSecond, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_comm]

theorem onSecond_mul_ptrFirst (Φ : Matrix (Y × (R.Reg × W)) (Y × (R.Reg × W)) L.K)
    (B : Matrix (R.Reg × W) (R.Reg × W) L.K) : ptrFirst (onSecond Y B * Φ) = B * ptrFirst Φ := by
  ext p q
  simp only [ptrFirst, onSecond, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_comm]

theorem closeFirst_eq_ptrFirst (P : RefPassage R.Reg Y L.K) (Ψ : Matrix (R.Reg × (Y × W)) (R.Reg × (Y × W)) L.K) :
    closeFirst P Ψ = ptrFirst (passFirst P W * Ψ * passFirstInv P W) := rfl

/-- **The closure over the first factor is right-linear** for the passage of the rest of the string. -/
theorem closeFirst_rightLin (P : RefPassage R.Reg Y L.K) (P' : RefPassage R.Reg W L.K)
    {Ψ : Matrix (R.Reg × (Y × W)) (R.Reg × (Y × W)) L.K}
    (hΨ : RightLin (R.regAlgebra laws) (P.cable P') (P.cable P') Ψ) :
    RightLin (R.regAlgebra laws) P' P' (closeFirst P Ψ) := by
  intro z
  set B := passRightAct (R.regAlgebra laws) P' z
  have h : Ψ * passOn P B = passOn P B * Ψ := by
    have h0 := hΨ z
    rw [rightAct_cable_eq] at h0
    exact h0
  have k1 : passFirstInv P W * onSecond Y B = passOn P B * passFirstInv P W := by
    rw [passOn]; simp only [Matrix.mul_assoc, passFirst_mul_inv, Matrix.mul_one]
  have k2 : passFirst P W * passOn P B = onSecond Y B * passFirst P W := passFirst_mul_passOn P B
  have hΦ : passFirst P W * Ψ * passFirstInv P W * onSecond Y B =
      onSecond Y B * (passFirst P W * Ψ * passFirstInv P W) := by
    calc passFirst P W * Ψ * passFirstInv P W * onSecond Y B
        = passFirst P W * (Ψ * (passFirstInv P W * onSecond Y B)) := by simp only [Matrix.mul_assoc]
      _ = passFirst P W * (Ψ * passOn P B) * passFirstInv P W := by rw [k1]; simp only [Matrix.mul_assoc]
      _ = passFirst P W * (passOn P B * Ψ) * passFirstInv P W := by rw [h]
      _ = _ := by rw [← Matrix.mul_assoc, k2]; simp only [Matrix.mul_assoc]
  rw [closeFirst_eq_ptrFirst, ← ptrFirst_mul_onSecond, hΦ, onSecond_mul_ptrFirst]

/-- The block of a map of `R ⊗ (Y ⊗ W)` at a pair of coordinates of `W`, a map of `R ⊗ Y`. -/
def blkW (Ψ : Matrix (R.Reg × (Y × W)) (R.Reg × (Y × W)) L.K) (w' w : W) : Matrix (R.Reg × Y) (R.Reg × Y) L.K :=
  Matrix.of fun p q => Ψ (p.1, (p.2, w')) (q.1, (q.2, w))

theorem closeFirst_block (P : RefPassage R.Reg Y L.K) (Ψ : Matrix (R.Reg × (Y × W)) (R.Reg × (Y × W)) L.K)
    (s r : R.Reg) (w' w : W) :
    closeFirst P Ψ (s, w') (r, w) = wordLoopP P (blkW Ψ w' w) s r := by
  simp only [closeFirst, wordLoopP, blkW, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, passFirst,
    passFirstInv, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem blkW_leftComm {Ψ : Matrix (R.Reg × (Y × W)) (R.Reg × (Y × W)) L.K}
    (hΨ : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K)) * Ψ =
      Ψ * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K))) (w' w : W) (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) * blkW Ψ w' w =
      blkW Ψ w' w * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) := by
  ext ⟨s, y⟩ ⟨r, y'⟩
  have e := congrFun (congrFun (hΨ x) (s, (y, w'))) (r, (y', w))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and] at e
  simp only [blkW, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact e

end Cable

theorem wordLoopP_trivial (X : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) (s r : R.Reg) :
    wordLoopP (RefPassage.trivial R.Reg L.K) X s r = X (s, ()) (r, ()) := by
  simp [wordLoopP, RefPassage.trivial, Matrix.mul_apply, Fintype.sum_prod_type]

theorem leftLift_single (a : Fin n) (l : H) : leftLift T.σ [a] (T.σ a * l) = l := by
  simp [leftLift, wordPerm, mul_assoc]

include K in
/-- **The closure over one letter at a lift commutes with the left multiplications.** -/
theorem closure1_comm_passage (hA : TwistLaws R A act) (l : H) (a : Fin n)
    {Sm : Matrix (R.Reg × Fin (T.dim a)) (R.Reg × Fin (T.dim a)) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) * Sm =
      Sm * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)))
    (x : R.Reg → L.K) :
    wordLoopP (T.passage laws l a) Sm * leftMulR (R.regAlgebra laws) x =
      leftMulR (R.regAlgebra laws) x * wordLoopP (T.passage laws l a) Sm := by
  set Sm' : Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K :=
    Matrix.of fun p q => Sm (p.1, p.2.1) (q.1, q.2.1) with hSm'
  have hS' : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) * Sm' =
      Sm' * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) := by
    intro x
    ext ⟨s, y, ⟨⟩⟩ ⟨r, y', ⟨⟩⟩
    have e := congrFun (congrFun (hS x) (s, y)) (r, y')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    simp only [hSm', Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Prod.mk.injEq, and_true, Fintype.sum_unique, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact e
  have h1 := closure1_comm K hA (T.σ a * l) a hS' x
  rw [leftLift_single] at h1
  have heq : wordLoopP (wordPassageAt T.σ (T.passage laws) [a] l) Sm' = wordLoopP (T.passage laws l a) Sm := by
    change wordLoopP ((T.passage laws l a).cable (RefPassage.trivial R.Reg L.K)) Sm' = _
    rw [wordLoopP_cable]
    ext s r
    rw [wordLoopP_trivial, closeFirst_block]
    rfl
  rw [heq] at h1
  exact h1

include K in
/-- **The closure over the first letter of a map commuting with the left multiplications commutes with them.** -/
theorem closeFirst_leftComm (hA : TwistLaws R A act) (l : H) (a : Fin n) {W : Type} [Fintype W] [DecidableEq W]
    {Ψ : Matrix (R.Reg × (Fin (T.dim a) × W)) (R.Reg × (Fin (T.dim a) × W)) L.K}
    (hΨ : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (T.dim a) × W) (Fin (T.dim a) × W) L.K)) * Ψ =
      Ψ * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Fin (T.dim a) × W) (Fin (T.dim a) × W) L.K)))
    (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * closeFirst (T.passage laws l a) Ψ =
      closeFirst (T.passage laws l a) Ψ * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) := by
  ext ⟨s, w'⟩ ⟨r, w⟩
  have e := congrFun (congrFun (closure1_comm_passage K hA l a (blkW_leftComm hΨ w' w) x) s) r
  simp only [Matrix.mul_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, closeFirst_block]
  exact e.symm

include K in
/-- **The closure round a string commutes with the left multiplications** when the closed map commutes with both
actions. -/
theorem wordLoop_leftComm (hA : TwistLaws R A act) : ∀ (W : List (Fin n)) (l : H)
    (Ψ : Matrix (R.Reg × WordIdx T.dim W) (R.Reg × WordIdx T.dim W) L.K),
    (∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) * Ψ =
      Ψ * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K))) →
    RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) W l)
      (wordPassageAt T.σ (T.passage laws) W l) Ψ →
    ∀ x, wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ * leftMulR (R.regAlgebra laws) x =
      leftMulR (R.regAlgebra laws) x * wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ
  | [], l, Ψ, hL, _, x => by
      change wordLoopP (RefPassage.trivial R.Reg L.K) Ψ * _ = _ * wordLoopP (RefPassage.trivial R.Reg L.K) Ψ
      ext s r
      have e := congrFun (congrFun (hL x) (s, ())) (r, ())
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
        Matrix.one_apply, ite_true, mul_one] at e
      simp only [Matrix.mul_apply, wordLoopP_trivial]
      exact e.symm
  | a :: W, l, Ψ, hL, hR, x => by
      change wordLoopP ((T.passage laws l a).cable (wordPassageAt T.σ (T.passage laws) W (T.σ a * l))) Ψ * _ =
        _ * wordLoopP ((T.passage laws l a).cable (wordPassageAt T.σ (T.passage laws) W (T.σ a * l))) Ψ
      rw [wordLoopP_cable]
      exact wordLoop_leftComm hA W (T.σ a * l) _ (closeFirst_leftComm K hA l a hL)
        (closeFirst_rightLin _ _ hR) x

theorem wordLoopP_eq_sum {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    (Ψ : Matrix (R.Reg × Y) (R.Reg × Y) L.K) : wordLoopP P Ψ = ∑ y, passedBlock P Ψ y y := by
  ext s r
  simp [wordLoopP, passedBlock, passedConj, Matrix.sum_apply]

theorem wordLoopP_rightComm {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    {Ψ : Matrix (R.Reg × Y) (R.Reg × Y) L.K} (hR : RightLin (R.regAlgebra laws) P P Ψ) (w : R.Reg → L.K) :
    wordLoopP P Ψ * R.rightMul w = R.rightMul w * wordLoopP P Ψ := by
  rw [wordLoopP_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [passedBlock_eq P hR y y]
  exact (R.rightMul_comm_leftMul laws w _).symm

omit [Group H] in
theorem isCentral_of_comm {V : Matrix R.Reg R.Reg L.K} (hV : V = R.leftMul (V *ᵥ R.unit))
    (hc : ∀ y, V * leftMulR (R.regAlgebra laws) y = leftMulR (R.regAlgebra laws) y * V) :
    R.IsCentral (V *ᵥ R.unit) := by
  have hprod : ∀ y, R.prod (V *ᵥ R.unit) y = R.prod y (V *ᵥ R.unit) := by
    intro y
    have e := congrArg (· *ᵥ R.unit) (hc y)
    simp only [← Matrix.mulVec_mulVec, R.leftMulR_mulVec_unit laws] at e
    rw [MoritaRel.leftMulR_mulVec laws] at e
    rw [← e]
    conv_rhs => rw [hV]
    rw [← R.leftMulR_eq laws, MoritaRel.leftMulR_mulVec laws]
  unfold RecordDatum.IsCentral
  refine mat_ext_mulVec fun y => ?_
  rw [← R.leftMulR_eq laws, MoritaRel.leftMulR_mulVec laws, ← R.rightMulR_eq laws,
    MoritaRel.rightMulR_mulVec laws, hprod]

variable (M : MoritaLines R laws)

include K in
/-- **(14.closure)**: for a map `Ψ` of the string `F(Y_W)` at a lift commuting with both actions, its closure by
the cup and the pairing of the string drawn round its left, the partial trace of `c Ψ c^{-1}` over `Y_W`, is the
left multiplication by an element `z` of the centre of `R`, and its scalar at the block `c'` is
`n_{c'}^{-2} tr(Ψ ρ(z_{c'}))`, the trace of `Ψ` on the part `F(Y_W) · 1_{c'}`. -/
theorem wordLoop_closure (hA : TwistLaws R A act) (W : List (Fin n)) (l : H)
    {Ψ : Matrix (R.Reg × WordIdx T.dim W) (R.Reg × WordIdx T.dim W) L.K}
    (hL : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) * Ψ =
      Ψ * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)))
    (hR : RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) W l)
      (wordPassageAt T.σ (T.passage laws) W l) Ψ) :
    wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ =
        R.leftMul (wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ *ᵥ R.unit) ∧
      R.IsCentral (wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ *ᵥ R.unit) ∧
      ∀ c', M.coord (wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ *ᵥ R.unit) c' (M.i0 c') (M.i0 c') =
        ((M.size c' : L.K) ^ 2)⁻¹ *
          trace (Ψ * passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) W l) (M.blockUnit c')) := by
  have hV := eq_leftMul_of_comm_rightMul laws (wordLoopP_rightComm (wordPassageAt T.σ (T.passage laws) W l) hR)
  have hcent := isCentral_of_comm hV (wordLoop_leftComm K hA W l Ψ hL hR)
  refine ⟨hV, hcent, fun c' => ?_⟩
  have htr : trace (Ψ * passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) W l) (M.blockUnit c')) =
      trace (wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ * rightMulR (R.regAlgebra laws) (M.blockUnit c')) := by
    rw [trace_mul_passRightAct, wordLoopP_eq_sum, Matrix.sum_mul, Matrix.trace_sum]
  rw [htr]
  conv_rhs => rw [hV]
  rw [← R.leftMulR_eq laws, trace_leftMulR_blockUnit M]
  rw [Finset.sum_congr rfl fun j _ => by rw [M.coord_central hcent c' j j, if_pos rfl]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn := M.size_ne c'
  field_simp

end SymPlGH.Paper.LoopsBridge
