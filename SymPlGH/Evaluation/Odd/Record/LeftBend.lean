module

public import SymPlGH.Evaluation.Odd.Record.NaturalCompletion
public import SymPlGH.Evaluation.Odd.Record.PermittedLoop
public import SymPlGH.Evaluation.Odd.Record.ProbeLines

/-!
# The bend of a probe on the left of the reference, and a reader beside a two-sided map

Section 14 (the action graph: one further comparison is inserted on that segment, and its two
variables are retained. Both tests are nonnegative at every block; the comparison is read by a probe through the
reference segment of the coupon, in the labelled frame; the readers of a read letter are lines at every right block).

A probe strand on the left of a coupon is created, with the strands beside it, by the nested genuine cups of a word on
the left of the reference: the identity of the left half of the cups stands beside the map on their right half, the
reference passed through the left half. A nonzero map there stays nonzero after the cups (`leftBend_ne_zero`): the cups
pair every coordinate of the right half with one of the left half. A reader of the probe beside a nonzero map that is
twisted on the left and right-linear stays nonzero when the reader is nonzero at every right block
(`MoritaLines.onFirst_reader_onSecond_ne_zero`): the columns of the map span a left ideal, the vectors killed by the
reader through the passage a right ideal, so a block projection would be killed, against the line of the reader at
that block.

* `submatrix_equiv_ne_zero`, `nonempty_wordIdx_of_pos`: renumbering keeps a matrix nonzero; a word of letters of
  positive dimensions has a coordinate;
* `passFirst_mul_cable_cinv`, `leftBend_ne_zero`: **the left bend keeps a nonzero map nonzero**;
* `passFirstInv_onSecond_passFirst_ne_zero`, `mul_passFirst_ne_zero`, `mul_passage_ne_zero`: the identity of a word
  beside a nonzero map, the reference passed through the word, is nonzero, and the passages keep matrices nonzero;
* `tensorConjAt_mul_rightAct`: the tensor rule at two lifts followed by the right action on the cable of the input
  passages;
* `MoritaLines.onFirst_reader_onSecond_ne_zero`: **a reader nonzero at every right block keeps a two-sided map beside
  it nonzero**;
* `LiftedLetters.passRightAct_wordPassageAt_single`, `LiftedLetters.liftedReader_mul_passRightAct_ne_zero`: a reader of
  a typed letter with a line at a right block is nonzero at that block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-- A matrix renumbered along two bijections is nonzero when the matrix is. -/
theorem submatrix_equiv_ne_zero {l m o p α : Type} [Zero α] {N : Matrix m p α} (hN : N ≠ 0) (e₁ : l ≃ m)
    (e₂ : o ≃ p) : N.submatrix e₁ e₂ ≠ 0 := by
  intro h0
  apply hN
  ext i j
  have := congrFun (congrFun h0 (e₁.symm i)) (e₂.symm j)
  simpa using this

/-- A word of letters of positive dimensions has a coordinate. -/
theorem nonempty_wordIdx_of_pos {n : ℕ} {dim : Fin n → ℕ} (h : ∀ a, 0 < dim a) :
    ∀ w : List (Fin n), Nonempty (WordIdx dim w)
  | [] => ⟨()⟩
  | a :: w => ⟨(⟨0, h a⟩, (nonempty_wordIdx_of_pos h w).some)⟩

section LeftBend

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

omit [Fintype V'] [DecidableEq V'] in
/-- The passage through the first word followed by the inverse passage through the cable is the inverse passage through
the second word beside the identity of the first. -/
theorem passFirst_mul_cable_cinv (P : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜) :
    passFirst P Y' * (P.cable P').cinv =
      Matrix.of fun (p : Y × (Λ × Y')) (q : (Y × Y') × Λ) =>
        if p.1 = q.1.1 then P'.cinv (p.2.1, p.2.2) (q.1.2, q.2) else 0 := by
  ext ⟨y₁, s, y₁'⟩ ⟨⟨y, y'⟩, v⟩
  have h : ∀ t, ∑ u, ∑ z, P.c (y₁, s) (u, z) * P.cinv (u, z) (y, t) = if y₁ = y ∧ s = t then 1 else 0 := by
    intro t
    have := congrFun (congrFun P.c_cinv (y₁, s)) (y, t)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] using this
  simp only [passFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, RefPassage.cable_cinv_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e : ∀ u z, P.c (y₁, s) (u, z) * ∑ t, P.cinv (u, z) (y, t) * P'.cinv (t, y₁') (y', v) =
      ∑ t, P.c (y₁, s) (u, z) * P.cinv (u, z) (y, t) * P'.cinv (t, y₁') (y', v) := by
    intro u z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  simp only [e]
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  simp only [← Finset.sum_mul, h]
  by_cases hy : y₁ = y
  · simp [hy]
  · simp [hy]

/-- **The left bend keeps a nonzero map nonzero** (Section 14): the genuine cups of a word `Y Y'` pairing
every coordinate of `Y'` with one of `Y`, read through the inverse passage of the word, followed by the identity of
`Y`
beside a nonzero map `N` on `Y'`, the reference passed through `Y`, are nonzero. -/
theorem leftBend_ne_zero (PF PB : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜) (N : Matrix (Λ × V') (Λ × Y') 𝕜)
    (hN : N ≠ 0) (cv : Matrix (Y × Y') Unit 𝕜) (φ : Y' → Y) (hφ : Function.Injective φ)
    (hcv : ∀ y y', cv (y, y') () = if y = φ y' then 1 else 0) :
    onFirst PB.cinv V' * onSecond Y N * passFirst PF Y' * (PF.cable P').cinv * (cv ⊗ₖ (1 : Matrix Λ Λ 𝕜)) ≠ 0 := by
  intro h0
  apply hN
  have h1 : onSecond Y N * (passFirst PF Y' * (PF.cable P').cinv) * (cv ⊗ₖ (1 : Matrix Λ Λ 𝕜)) = 0 := by
    have e : passFirst PB V' * (onFirst PB.cinv V' * onSecond Y N * passFirst PF Y' * (PF.cable P').cinv *
        (cv ⊗ₖ (1 : Matrix Λ Λ 𝕜))) = onSecond Y N * (passFirst PF Y' * (PF.cable P').cinv) *
          (cv ⊗ₖ (1 : Matrix Λ Λ 𝕜)) := by
      rw [show onFirst PB.cinv V' = passFirstInv PB V' from rfl]
      simp only [← Matrix.mul_assoc]
      rw [passFirst_mul_inv PB, Matrix.one_mul]
    rw [← e, h0, Matrix.mul_zero]
  rw [passFirst_mul_cable_cinv] at h1
  have hM1 : onSecond Y N * (Matrix.of fun (p : Y × (Λ × Y')) (q : (Y × Y') × Λ) =>
      if p.1 = q.1.1 then P'.cinv (p.2.1, p.2.2) (q.1.2, q.2) else 0) =
      Matrix.of fun (p : Y × (Λ × V')) (q : (Y × Y') × Λ) =>
        if p.1 = q.1.1 then (N * P'.cinv) p.2 (q.1.2, q.2) else 0 := by
    ext ⟨y₁, r, v₁⟩ ⟨⟨y, y'⟩, v⟩
    rw [onSecond_mul_apply']
    by_cases hy : y₁ = y
    · simp [hy, Matrix.mul_apply]
    · simp [hy]
  rw [hM1] at h1
  have h2 : N * P'.cinv = 0 := by
    ext ⟨r, v₁⟩ ⟨y', v⟩
    have h3 := congrFun (congrFun h1 (φ y', (r, v₁))) ((), v)
    rw [mul_kron_one_apply_right, Fintype.sum_prod_type, Finset.sum_eq_single (φ y')] at h3
    · rw [Finset.sum_eq_single y'] at h3
      · simpa [hcv] using h3
      · intro y'' _ hy''
        simp [hcv, hφ.eq_iff, Ne.symm hy'']
      · simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun y'' _ => ?_
      simp [Ne.symm hy]
    · simp
  calc N = N * P'.cinv * P'.c := by rw [Matrix.mul_assoc, P'.cinv_c, Matrix.mul_one]
    _ = 0 := by rw [h2, Matrix.zero_mul]

/-- **The identity of a word beside a nonzero map**, the reference passed through the word forward and back, is
nonzero when the word has a coordinate. -/
theorem passFirstInv_onSecond_passFirst_ne_zero [Nonempty Y] (PF PB : RefPassage Λ Y 𝕜) {B C : Type} [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (N : Matrix (Λ × B) (Λ × C) 𝕜) (hN : N ≠ 0) :
    passFirstInv PB B * onSecond Y N * passFirst PF C ≠ 0 := by
  intro h0
  apply hN
  have h1 : onSecond Y N = 0 := by
    calc onSecond Y N = passFirst PB B * (passFirstInv PB B * onSecond Y N * passFirst PF C) * passFirstInv PF C := by
          simp only [← Matrix.mul_assoc]
          rw [passFirst_mul_inv PB, Matrix.one_mul, Matrix.mul_assoc, passFirst_mul_inv PF, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  ext p q
  have := congrFun (congrFun h1 (Classical.arbitrary Y, p)) (Classical.arbitrary Y, q)
  simpa [onSecond] using this

omit [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] in
/-- A nonzero matrix stays nonzero after the passage through the first word. -/
theorem mul_passFirst_ne_zero (PF : RefPassage Λ Y 𝕜) {D B : Type} [Fintype B] [DecidableEq B]
    {X : Matrix D (Y × (Λ × B)) 𝕜} (hX : X ≠ 0) : X * passFirst PF B ≠ 0 := by
  intro h0
  apply hX
  calc X = X * passFirst PF B * passFirstInv PF B := by rw [Matrix.mul_assoc, passFirst_mul_inv, Matrix.mul_one]
    _ = 0 := by rw [h0, Matrix.zero_mul]

omit [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] in
/-- A nonzero matrix stays nonzero after a passage. -/
theorem mul_passage_ne_zero (P : RefPassage Λ Y 𝕜) {D : Type} {X : Matrix D (Y × Λ) 𝕜} (hX : X ≠ 0) :
    X * P.c ≠ 0 := by
  intro h0
  apply hX
  calc X = X * P.c * P.cinv := by rw [Matrix.mul_assoc, P.c_cinv, Matrix.mul_one]
    _ = 0 := by rw [h0, Matrix.zero_mul]

/-- **The tensor rule at two lifts followed by the right action on the cable of the input passages**: the second
branch carries the right action, the reference passed through the first input word. -/
theorem tensorConjAt_mul_rightAct (A : RegAlgebra Λ 𝕜) {V : Type} [Fintype V] [DecidableEq V]
    (PF PB : RefPassage Λ Y 𝕜) (Pu' : RefPassage Λ Y' 𝕜) (Zt : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜)
    (Xt : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) (z : Λ → 𝕜) :
    tensorConjAt A PF PB Zt Xt * passRightAct A (PF.cable Pu') z =
      onFirst (atUnit A Zt * PB.cinv) V' * onSecond Y (atUnit A Xt * passRightAct A Pu' z) * passFirst PF Y' := by
  rw [tensorConjAt_eq, rightAct_cable_eq]
  calc onFirst (atUnit A Zt * PB.cinv) V' * onSecond Y (atUnit A Xt) * passFirst PF Y' *
        (passFirstInv PF Y' * onSecond Y (passRightAct A Pu' z) * passFirst PF Y')
        = onFirst (atUnit A Zt * PB.cinv) V' * onSecond Y (atUnit A Xt) * (passFirst PF Y' * passFirstInv PF Y') *
            onSecond Y (passRightAct A Pu' z) * passFirst PF Y' := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [passFirst_mul_inv, Matrix.mul_one, Matrix.mul_assoc (onFirst _ V'), onSecond_mul]

end LeftBend

section Reader

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **A reader nonzero at every right block keeps a two-sided map beside it nonzero** (Section 14; the readers of a
read letter are lines at every right block, Section 14): for a reader `Θ` right-linear through the passage `PB` and
nonzero on the right action of every block projection, and a nonzero map `N` twisted on the left by an invertible
matrix, the reader read through the inverse passage beside `N` is nonzero. The columns of `N` span a left ideal; the
vectors killed by the reader through the passage form a right ideal; a nonzero coordinate of a column cuts out a block
projection, which the reader would kill. -/
theorem onFirst_reader_onSecond_ne_zero {Ya V Y : Type} [Fintype Ya] [DecidableEq Ya] [Fintype V] [DecidableEq V]
    [Fintype Y] [DecidableEq Y] (PB : RefPassage R.Reg Ya L.K) (Θ : Matrix (R.Reg × Ya) (R.Reg × Ya) L.K)
    (hΘ : RightLin (R.regAlgebra laws) PB PB Θ)
    (hTot : ∀ b, Θ * passRightAct (R.regAlgebra laws) PB (M.blockUnit b) ≠ 0)
    (N : Matrix (R.Reg × V) (R.Reg × Y) L.K) (hN : N ≠ 0) {φ ψ : Matrix R.Reg R.Reg L.K}
    (hφ : R.TwistedBy laws φ N) (hψ : φ * ψ = 1) :
    onFirst (Θ * PB.cinv) V * onSecond Ya N ≠ 0 := by
  classical
  intro h0
  set T := Θ * PB.cinv with hTdef
  -- the reader carries the right multiplications to the right action
  have hT : ∀ w, T * ((1 : Matrix Ya Ya L.K) ⊗ₖ rightMulR (R.regAlgebra laws) w) =
      passRightAct (R.regAlgebra laws) PB w * T := by
    intro w
    rw [hTdef, Matrix.mul_assoc, cinv_mul_one_kron_rightMul, ← Matrix.mul_assoc, hΘ w, Matrix.mul_assoc]
  -- the slices of the reader at a coordinate of `Ya`, and of the map at a coordinate of `V`
  set Ts : Ya → Matrix (R.Reg × Ya) R.Reg L.K := fun y => Matrix.of fun p r => T p (y, r) with hTs
  set Ns : V → Matrix R.Reg (R.Reg × Y) L.K := fun v => Matrix.of fun r q => N (r, v) q with hNs
  have h1 : ∀ y v, Ts y * Ns v = 0 := by
    intro y v
    ext p q
    have := congrFun (congrFun h0 (p.1, (p.2, v))) (y, q)
    rw [onFirst_mul_apply'] at this
    have e : ∀ y₁ s, onSecond Ya N (y₁, (s, v)) (y, q) = if y₁ = y then N (s, v) q else 0 := fun _ _ => rfl
    simp only [e, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.zero_apply] at this
    simpa only [hTs, hNs, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] using this
  have h2 : ∀ y w, Ts y * rightMulR (R.regAlgebra laws) w = passRightAct (R.regAlgebra laws) PB w * Ts y := by
    intro y w
    ext p r
    have := congrFun (congrFun (hT w) p) (y, r)
    rw [mul_one_kron_apply_right, Matrix.mul_apply] at this
    simpa only [hTs, Matrix.mul_apply, Matrix.of_apply] using this
  have h3 : ∀ y' v, leftMulR (R.regAlgebra laws) y' * Ns v =
      Ns v * (leftMulR (R.regAlgebra laws) (ψ *ᵥ y') ⊗ₖ (1 : Matrix Y Y L.K)) := by
    intro y' v
    have e := hφ (ψ *ᵥ y')
    rw [Matrix.mulVec_mulVec, hψ, Matrix.one_mulVec] at e
    ext r ⟨r₂, y₂⟩
    have := congrFun (congrFun e (r, v)) (r₂, y₂)
    rw [mul_kron_one_apply_right, RecordDatum.kron_one_mul_apply] at this
    rw [Matrix.mul_apply, mul_kron_one_apply_right]
    simp only [hNs, Matrix.of_apply]
    exact this.symm
  -- a nonzero column of the map
  obtain ⟨⟨r₀, v₀⟩, q₀, hne⟩ : ∃ p q, N p q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hN (Matrix.ext hcon)
  set n₀ : R.Reg → L.K := fun r => N (r, v₀) q₀ with hn₀
  have hcolv : Ns v₀ *ᵥ Pi.single q₀ 1 = n₀ := by
    funext r
    simp [hNs, hn₀, Matrix.mulVec, dotProduct, Pi.single_apply]
  -- the two-sided ideal generated by the column is killed by the slices
  have hstar : ∀ y w y', Ts y *ᵥ R.prod (R.prod y' n₀) w = 0 := by
    intro y w y'
    rw [← RecordDatum.rightMulR_mulVec laws w (R.prod y' n₀), ← MoritaRel.leftMulR_mulVec laws y' n₀, ← hcolv,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2,
      Matrix.mul_assoc (passRightAct (R.regAlgebra laws) PB w) (Ts y),
      Matrix.mul_assoc (passRightAct (R.regAlgebra laws) PB w), Matrix.mul_assoc (Ts y), h3,
      ← Matrix.mul_assoc (Ts y), h1, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mulVec]
  -- a nonzero coordinate of the column
  obtain ⟨b, j, k, hc⟩ : ∃ b j k, M.coord n₀ b j k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    have e := M.expand n₀
    simp only [hcon, zero_smul, Finset.sum_const_zero] at e
    exact congrFun e r₀
  -- the block projection is killed
  have hz : ∀ y, Ts y *ᵥ M.blockUnit b = 0 := by
    intro y
    have e : M.coord n₀ b j k • M.blockUnit b = ∑ m, R.prod (R.prod (M.unit b m j) n₀) (M.unit b k m) := by
      rw [MoritaLines.blockUnit, Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ => (M.unit_sandwich b m j k m n₀).symm
    have h := congrArg (fun x => Ts y *ᵥ x) e
    simp only [Matrix.mulVec_smul, Matrix.mulVec_sum, hstar, Finset.sum_const_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hc
  have hz' : ∀ y w, Ts y *ᵥ R.prod (M.blockUnit b) w = 0 := by
    intro y w
    rw [← RecordDatum.rightMulR_mulVec laws, Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec, hz,
      Matrix.mulVec_zero]
  -- the reader kills the right action of the block projection
  apply hTot b
  have hT0 : T * ((1 : Matrix Ya Ya L.K) ⊗ₖ rightMulR (R.regAlgebra laws) (M.blockUnit b)) = 0 := by
    ext p ⟨y, r⟩
    have e : (fun r₁ => rightMulR (R.regAlgebra laws) (M.blockUnit b) r₁ r) =
        R.prod (M.blockUnit b) (Pi.single r 1) := by
      rw [(M.blockUnit_central b).prod_comm]
      funext r₁
      simp [rightMulR, RecordDatum.prod, RecordDatum.regAlgebra, Pi.single_apply]
    have h := congrFun (hz' y (Pi.single r 1)) p
    rw [← e] at h
    rw [mul_one_kron_apply_right, Matrix.zero_apply]
    simpa only [hTs, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] using h
  calc Θ * passRightAct (R.regAlgebra laws) PB (M.blockUnit b) =
        Θ * passRightAct (R.regAlgebra laws) PB (M.blockUnit b) * PB.cinv * PB.c := by
          rw [Matrix.mul_assoc _ PB.cinv, PB.cinv_c, Matrix.mul_one]
    _ = T * ((1 : Matrix Ya Ya L.K) ⊗ₖ rightMulR (R.regAlgebra laws) (M.blockUnit b)) * PB.c := by
          rw [hTdef, Matrix.mul_assoc Θ PB.cinv, cinv_mul_one_kron_rightMul]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hT0, Matrix.zero_mul]

end MoritaLines

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The right action through the passage of a one-letter word** is that through its typed letter. -/
theorem passRightAct_wordPassageAt_single (l : H) (a : Fin n) (z : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l) z =
      (passRightAct (R.regAlgebra laws) (R.refPassage laws (T.lo l a)) z).submatrix
        (Prod.map id (LoopCaps.wordE (T := T) l a)) (Prod.map id (LoopCaps.wordE (T := T) l a)) := by
  have h1 : ((1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) =
      ((1 : Matrix (Fin (R.letterDim (T.lo l a))) (Fin (R.letterDim (T.lo l a))) L.K) ⊗ₖ
        rightMulR (R.regAlgebra laws) z).submatrix
        (Prod.map (LoopCaps.wordE (T := T) l a) id) (Prod.map (LoopCaps.wordE (T := T) l a) id) := by
    ext ⟨w, s⟩ ⟨w', t⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Prod.map, id, Matrix.one_apply,
      (LoopCaps.wordE (T := T) l a).injective.eq_iff]
  unfold passRightAct
  rw [LoopCaps.wordPassageAt_single_c, LoopCaps.wordPassageAt_single_cinv, h1,
    show (Prod.map id (LoopCaps.wordE (T := T) l a) : R.Reg × WordIdx T.dim [a] → R.Reg × Fin (R.letterDim (T.lo l a)))
      = ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (LoopCaps.wordE (T := T) l a)) from rfl,
    show (Prod.map (LoopCaps.wordE (T := T) l a) id : WordIdx T.dim [a] × R.Reg → Fin (R.letterDim (T.lo l a)) × R.Reg)
      = ⇑(Equiv.prodCongr (LoopCaps.wordE (T := T) l a) (Equiv.refl R.Reg)) from rfl,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

variable (M : MoritaLines R laws)

/-- **A reader with a line at a right block is nonzero there** (Section 14): the line lies in the range of the reader
and is fixed by the right action of the block projection of its right block. -/
theorem liftedReader_mul_passRightAct_ne_zero (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (l : H) (a : Fin n) (j : Fin (readers a))
    (b : Fin M.blocks) (h : ∃ b', 0 < M.mult (T.lo l a) (Fin.cast (hreaders l a).symm j) b' b) :
    T.liftedReader readers hreaders l a j *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l) (M.blockUnit b) ≠ 0 := by
  obtain ⟨b', hb'⟩ := h
  set x := T.lo l a with hx
  set i := Fin.cast (hreaders l a).symm j with hi
  have hln0 : M.line x i b' b ⟨0, hb'⟩ (M.i0 b') (M.i0 b) ≠ 0 := by
    intro h0
    have hn := M.line_orthonormal x i b' b ⟨0, hb'⟩ (M.i0 b') (M.i0 b) b' b ⟨0, hb'⟩ (M.i0 b') (M.i0 b)
    rw [h0] at hn
    simp [MoritaRel.inner_zero_left] at hn
  have hv : (R.reader x i * passRightAct (R.regAlgebra laws) (R.refPassage laws x) (M.blockUnit b)) *ᵥ
      M.line x i b' b ⟨0, hb'⟩ (M.i0 b') (M.i0 b) = M.line x i b' b ⟨0, hb'⟩ (M.i0 b') (M.i0 b) := by
    rw [← Matrix.mulVec_mulVec, M.passRightAct_blockUnit_line, ite_eq_left rfl, M.line_reader]
  have hne : R.reader x i * passRightAct (R.regAlgebra laws) (R.refPassage laws x) (M.blockUnit b) ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_mulVec] at hv
    exact hln0 hv.symm
  rw [LoopCaps.liftedReader_eq_submatrix, passRightAct_wordPassageAt_single,
    show (Prod.map id (LoopCaps.wordE (T := T) l a) : R.Reg × WordIdx T.dim [a] → R.Reg × Fin (R.letterDim (T.lo l a)))
      = ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (LoopCaps.wordE (T := T) l a)) from rfl,
    Matrix.submatrix_mul_equiv]
  intro h0
  apply hne
  ext p q
  have := congrFun (congrFun h0 ((Equiv.prodCongr (Equiv.refl R.Reg) (LoopCaps.wordE (T := T) l a)).symm p))
    ((Equiv.prodCongr (Equiv.refl R.Reg) (LoopCaps.wordE (T := T) l a)).symm q)
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.zero_apply] using this

end LiftedLetters

end Reader

end SymPlGH.Evaluation.Odd.Record
