module

public import SymPlGH.Paper.Section14LoopsLetterWeight
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.RightLinVectors
public import SymPlGH.Evaluation.Odd.Record.VerificationClosed
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelTest

/-!
# Traces of the parts of a string (Lemma 14.49, the parts of a word)

At a record datum with Morita lines `M`:

* `traceL S x = tr((L_x ⊗ I) S)` for a map `S` of `R ⊗ W` commuting with the left multiplications is a trace on
  `R`: it vanishes off the diagonal matrix units and is constant on the diagonal ones of a block
  (`traceL_unit`), so `traceL S x = ∑_b tr_b(x) n_b^{-1} traceL S z_b` (`traceL_expand`);
* `trace_leftMulR_blockUnit`: `tr_R(L_{z_b} R_{z_c}) = [b = c] n_b²`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LoopsBridge

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The functional `x ↦ tr((L_x ⊗ I) S)` on `R`. -/
def traceL (laws : R.Laws) (S : Matrix (R.Reg × W) (R.Reg × W) L.K) (x : R.Reg → L.K) : L.K :=
  trace ((leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S)

theorem leftMulR_add (x x' : R.Reg → L.K) :
    leftMulR (R.regAlgebra laws) (x + x') = leftMulR (R.regAlgebra laws) x + leftMulR (R.regAlgebra laws) x' := by
  ext i b; simp [leftMulR, mul_add, Finset.sum_add_distrib]

theorem leftMulR_smul (s : L.K) (x : R.Reg → L.K) :
    leftMulR (R.regAlgebra laws) (s • x) = s • leftMulR (R.regAlgebra laws) x := by
  ext i b; simp [leftMulR, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem leftMulR_zero : leftMulR (R.regAlgebra laws) (0 : R.Reg → L.K) = 0 := by
  ext i b; simp [leftMulR]

theorem traceL_zero (S : Matrix (R.Reg × W) (R.Reg × W) L.K) : traceL laws S 0 = 0 := by
  simp [traceL, leftMulR_zero]

theorem traceL_sum {ι : Type} (s : Finset ι) (S : Matrix (R.Reg × W) (R.Reg × W) L.K) (f : ι → R.Reg → L.K) :
    traceL laws S (∑ i ∈ s, f i) = ∑ i ∈ s, traceL laws S (f i) := by
  simp only [traceL, R.leftMulR_finsum laws, sum_kronecker', Matrix.sum_mul, Matrix.trace_sum]

theorem traceL_smul (S : Matrix (R.Reg × W) (R.Reg × W) L.K) (s : L.K) (x : R.Reg → L.K) :
    traceL laws S (s • x) = s * traceL laws S x := by
  simp only [traceL, leftMulR_smul, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **The functional is a trace**: `traceL S (x y) = traceL S (y x)` when `S` commutes with the left
multiplications. -/
theorem traceL_comm {S : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K))) (x y : R.Reg → L.K) :
    traceL laws S (R.prod x y) = traceL laws S (R.prod y x) := by
  have hk : ∀ A B : Matrix R.Reg R.Reg L.K, (A * B) ⊗ₖ (1 : Matrix W W L.K) = (A ⊗ₖ 1) * (B ⊗ₖ 1) := by
    intro A B; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp only [traceL, R.leftMulR_prod laws, hk]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← hS x, ← Matrix.mul_assoc]

/-- The trace vanishes off the diagonal matrix units and is constant on the diagonal of a block. -/
theorem traceL_unit {S : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K))) (b : Fin M.blocks) (j k : Fin (M.size b)) :
    traceL laws S (M.unit b j k) = if j = k then traceL laws S (M.unit b (M.i0 b) (M.i0 b)) else 0 := by
  rw [← M.prod_unit_cancel b j (M.i0 b) k, traceL_comm hS, M.prod_unit_same]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact traceL_zero S

theorem traceL_blockUnit {S : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K))) (b : Fin M.blocks) :
    traceL laws S (M.blockUnit b) = M.size b * traceL laws S (M.unit b (M.i0 b) (M.i0 b)) := by
  rw [MoritaLines.blockUnit, traceL_sum]
  rw [Finset.sum_congr rfl fun j _ => by rw [traceL_unit M hS b j j, if_pos rfl]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The trace in the blocks**: `traceL S x = ∑_b (∑_j x_{b,jj}) n_b^{-1} traceL S z_b`. -/
theorem traceL_expand {S : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K))) (x : R.Reg → L.K) :
    traceL laws S x = ∑ b, (∑ j, M.coord x b j j) * ((M.size b : L.K)⁻¹ * traceL laws S (M.blockUnit b)) := by
  conv_lhs => rw [M.expand x]
  simp only [traceL_sum, traceL_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [traceL_blockUnit M hS, inv_mul_cancel_left₀ (M.size_ne b), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [traceL_unit M hS b j k, if_neg (Ne.symm hk), mul_zero])
    (by simp), traceL_unit M hS b j j, if_pos rfl]

omit [Fintype W] [DecidableEq W] in
/-- **The trace on `R` in the matrix units**: `tr A = ∑_{b,j,k} (A e_{b,j,k})_{b,j,k}`. -/
theorem trace_eq_sum_units (A : Matrix R.Reg R.Reg L.K) :
    trace A = ∑ b, ∑ j, ∑ k, M.coord (A *ᵥ M.unit b j k) b j k := by
  have hs : ∀ p, (Pi.single p (1 : L.K) : R.Reg → L.K) =
      ∑ b, ∑ j, ∑ k, (R.conj (M.unit b j k p) / M.size b) • M.unit b j k := by
    intro p
    conv_lhs => rw [M.expand_inner (Pi.single p 1)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [inner_single_right]
  have hcol : ∀ p, A p p = (A *ᵥ Pi.single p 1) p := fun p => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  unfold Matrix.trace Matrix.diag
  simp only [hcol]
  conv_lhs => arg 2; ext p; rw [hs p]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M.coord_eq,
    RecordDatum.inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype W] [DecidableEq W] in
theorem coord_prod_unit (x : R.Reg → L.K) (c : Fin M.blocks) (j k : Fin (M.size c)) :
    M.coord (R.prod x (M.unit c j k)) c j k = M.coord x c j j := by
  rw [M.coord_eq, M.coord_eq, R.inner_prod_right laws, M.unit_star, M.prod_unit_cancel]

omit [Fintype W] [DecidableEq W] in
/-- `tr_R(L_x R_{z_c}) = n_c ∑_j x_{c,jj}`. -/
theorem trace_leftMulR_blockUnit (x : R.Reg → L.K) (c : Fin M.blocks) :
    trace (leftMulR (R.regAlgebra laws) x * rightMulR (R.regAlgebra laws) (M.blockUnit c)) =
      M.size c * ∑ j, M.coord x c j j := by
  rw [trace_eq_sum_units M]
  have hcol : ∀ b (j k : Fin (M.size b)),
      (leftMulR (R.regAlgebra laws) x * rightMulR (R.regAlgebra laws) (M.blockUnit c)) *ᵥ M.unit b j k =
        if b = c then R.prod x (M.unit b j k) else 0 := by
    intro b j k
    have he : R.prod (M.unit b j k) (M.blockUnit c) = if b = c then M.unit b j k else 0 := by
      rw [MoritaLines.blockUnit, ← MoritaRel.leftMulR_mulVec laws (M.unit b j k), Matrix.mulVec_sum]
      simp only [MoritaRel.leftMulR_mulVec laws]
      by_cases h : b = c
      · subst h
        simp only [M.prod_unit_same, ite_true]
        rw [Finset.sum_ite_eq]
        simp
      · simp only [M.prod_unit_ne h, if_neg h, Finset.sum_const_zero]
    rw [← Matrix.mulVec_mulVec, MoritaRel.rightMulR_mulVec laws, he, MoritaRel.leftMulR_mulVec laws]
    split_ifs
    · rfl
    · funext t; simp [RecordDatum.prod]
  have hz : ∀ b (j k : Fin (M.size b)), M.coord (0 : R.Reg → L.K) b j k = 0 := fun b j k => by
    rw [M.coord_eq, MoritaRel.inner_zero_right, zero_div]
  simp only [hcol, apply_ite (fun v => M.coord v _ _ _), hz]
  rw [Finset.sum_eq_single c (fun b _ hb => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
    rw [if_neg hb, hz]) (by simp)]
  simp only [ite_true, coord_prod_unit M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

section Composition

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The passed operator `c X c^{-1}` on `Y ⊗ R`. -/
def passedConj (P : RefPassage R.Reg Y L.K) (X : Matrix (R.Reg × Y) (R.Reg × Y) L.K) : Matrix (Y × R.Reg) (Y × R.Reg) L.K :=
  P.c * X * P.cinv

/-- Its block at `(y', y)`, a map of `R`. -/
def passedBlock (P : RefPassage R.Reg Y L.K) (X : Matrix (R.Reg × Y) (R.Reg × Y) L.K) (y' y : Y) :
    Matrix R.Reg R.Reg L.K :=
  Matrix.of fun v s => passedConj P X (y', v) (y, s)

omit [Fintype W] [DecidableEq W] in
/-- **The blocks of a right-linear map passedConj through the letter are left multiplications.** -/
theorem passedBlock_eq (P : RefPassage R.Reg Y L.K) {X : Matrix (R.Reg × Y) (R.Reg × Y) L.K}
    (hX : RightLin (R.regAlgebra laws) P P X) (y' y : Y) :
    passedBlock P X y' y = R.leftMul (passedBlock P X y' y *ᵥ R.unit) := by
  refine eq_leftMul_of_comm_rightMul laws fun w => ?_
  have hK : passedConj P X * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) w) =
      ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) w) * passedConj P X := by
    have h := hX w
    unfold passRightAct at h
    unfold passedConj
    calc P.c * X * P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) w)
        = P.c * X * (P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) w) * P.c) * P.cinv := by
          simp only [Matrix.mul_assoc, P.c_cinv, Matrix.mul_one]
      _ = P.c * (P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) w) * P.c) * X * P.cinv := by
          rw [Matrix.mul_assoc P.c X, h]; simp only [Matrix.mul_assoc]
      _ = _ := by
          simp only [← Matrix.mul_assoc, P.c_cinv, Matrix.one_mul]
  ext v s
  have e := congrFun (congrFun hK (y', v)) (y, s)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  simp only [Matrix.mul_apply, passedBlock, Matrix.of_apply]
  exact e

omit [Fintype W] [DecidableEq W] in
theorem trace_mul_passRightAct (P : RefPassage R.Reg Y L.K) (X : Matrix (R.Reg × Y) (R.Reg × Y) L.K)
    (z : R.Reg → L.K) :
    trace (X * passRightAct (R.regAlgebra laws) P z) =
      ∑ y, trace (passedBlock P X y y * rightMulR (R.regAlgebra laws) z) := by
  have e : trace (X * passRightAct (R.regAlgebra laws) P z) =
      trace (passedConj P X * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z)) := by
    unfold passRightAct passedConj
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, passedBlock, Matrix.of_apply, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem passFirst_firstOn_passFirstInv (P : RefPassage R.Reg Y L.K) (X : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    passFirst P W * firstOn X W * passFirstInv P W =
      Matrix.of fun p q => passedConj P X (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0 := by
  ext ⟨y', v, w'⟩ ⟨y, s, w⟩
  simp only [passFirst, firstOn, passFirstInv, passedConj, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem trace_firstOn_passOn_blocks (P : RefPassage R.Reg Y L.K) (X : Matrix (R.Reg × Y) (R.Reg × Y) L.K)
    (S : Matrix (R.Reg × W) (R.Reg × W) L.K) :
    trace (firstOn X W * passOn P S) = ∑ y, trace ((passedBlock P X y y ⊗ₖ (1 : Matrix W W L.K)) * S) := by
  have e : trace (firstOn X W * passOn P S) =
      trace ((passFirst P W * firstOn X W * passFirstInv P W) * onSecond Y S) := by
    unfold passOn
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [e, passFirst_firstOn_passFirstInv]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, onSecond,
    Matrix.kroneckerMap_apply, Matrix.one_apply, passedBlock, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The trace of a part of a string `Y W` through the middle blocks**: for a right-linear map `X` of `R ⊗ Y`
and a map `S` of `R ⊗ W` commuting with the left multiplications,
`tr((X ⊗ I) (passedConj S)) = ∑_d n_d^{-2} tr(X ρ_Y(z_d)) tr((L_{z_d} ⊗ I) S)`. -/
theorem trace_firstOn_passOn (P : RefPassage R.Reg Y L.K) {X : Matrix (R.Reg × Y) (R.Reg × Y) L.K}
    (hX : RightLin (R.regAlgebra laws) P P X) {S : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K))) :
    trace (firstOn X W * passOn P S) = ∑ d, ((M.size d : L.K) * M.size d)⁻¹ *
      trace (X * passRightAct (R.regAlgebra laws) P (M.blockUnit d)) * traceL laws S (M.blockUnit d) := by
  rw [trace_firstOn_passOn_blocks]
  have hw : ∀ y, trace ((passedBlock P X y y ⊗ₖ (1 : Matrix W W L.K)) * S) =
      traceL laws S (passedBlock P X y y *ᵥ R.unit) := fun y => by
    show _ = trace ((R.leftMul (passedBlock P X y y *ᵥ R.unit) ⊗ₖ (1 : Matrix W W L.K)) * S)
    rw [← passedBlock_eq P hX y y]
  rw [Finset.sum_congr rfl fun y _ => (hw y).trans (traceL_expand M hS _)]
  have h2 : ∀ d, trace (X * passRightAct (R.regAlgebra laws) P (M.blockUnit d)) =
      M.size d * ∑ y, ∑ j, M.coord (passedBlock P X y y *ᵥ R.unit) d j j := fun d => by
    rw [trace_mul_passRightAct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← trace_leftMulR_blockUnit M]
    show _ = trace (R.leftMul (passedBlock P X y y *ᵥ R.unit) * _)
    rw [← passedBlock_eq P hX y y]
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hn := M.size_ne d
  rw [← Finset.sum_mul]
  field_simp

end Composition

end SymPlGH.Paper.LoopsBridge
