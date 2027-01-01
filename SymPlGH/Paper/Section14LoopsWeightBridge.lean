module

public import SymPlGH.Paper.Section14LoopsPartTrace
public import SymPlGH.Evaluation.Odd.Record.LoopTransportWords

/-!
# The loop weights of a string are dimensions (Lemma 14.49, the weights)

At a record datum with Morita lines `M`, for a string of letters `u` with the passage `P_u` of the reference through
it, the part of `F(Y_u) = R ⊗ Y_u` between the blocks `c, c'` is `M.blockPart P_u c c' = (L_{z_c} ⊗ I) ρ_u(z_{c'})`.

* `trace_blockPart_cons`: the trace of the part of `x u` is `∑_d n_d^{-2}` times the product of the traces of the
  parts of `x` between `c, d` and of `u` between `d, c'`;
* `trace_blockPart_nil`: on the empty string the part is `z_c R z_{c'}`, of trace `[c = c'] n_c²`;
* `unselWeight_eq_trace`: the weight of the nested loops of an unselected word is `n_{c'}^{-2}` times the trace of
  the part of the string between `c` and `c'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LoopsBridge

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

theorem leftMul_kron_rightLin {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    (hP : P.PassLeft (R.regAlgebra laws)) (x : R.Reg → L.K) :
    RightLin (R.regAlgebra laws) P P (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) := fun z =>
  leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) P hP x z

theorem blockPart_cable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) (P' : RefPassage R.Reg W L.K) (c c' : Fin M.blocks) :
    M.blockPart (P.cable P') c c' =
      firstOn (leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix Y Y L.K)) W *
        passOn P (passRightAct (R.regAlgebra laws) P' (M.blockUnit c')) := by
  rw [MoritaLines.blockPart, R.kron_one_eq_firstOn, rightAct_cable_eq]
  simp only [passOn, Matrix.mul_assoc]

/-- **The trace of a part of a string `x u`** through the middle blocks. -/
theorem trace_blockPart_cons (x : Fin R.letters) (u : List (Fin R.letters)) (c c' : Fin M.blocks) :
    trace (M.blockPart (wordPassage (R.refPassage laws) (x :: u)) c c') =
      ∑ d, ((M.size d : L.K) * M.size d)⁻¹ * trace (M.blockPart (R.refPassage laws x) c d) *
        trace (M.blockPart (wordPassage (R.refPassage laws) u) d c') := by
  change trace (M.blockPart ((R.refPassage laws x).cable (wordPassage (R.refPassage laws) u)) c c') = _
  rw [blockPart_cable]
  rw [trace_firstOn_passOn M _ (leftMul_kron_rightLin _ (R.passLeft_letter laws x) _)
    (fun y => leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) _ (R.passLeft_wordPassage laws u) y _)]
  rfl

theorem coord_blockUnit (c c' : Fin M.blocks) (j : Fin (M.size c')) :
    M.coord (M.blockUnit c) c' j j = if c = c' then 1 else 0 := by
  rw [M.coord_eq, MoritaLines.blockUnit, MoritaRel.inner_sum_right]
  by_cases h : c = c'
  · subst h
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [M.unit_inner_same]; simp [Ne.symm hl]) (by simp),
      M.unit_inner_self, if_pos rfl, div_self (M.size_ne c)]
  · rw [Finset.sum_eq_zero fun l _ => M.unit_inner_ne (Ne.symm h) _ _ _ _, if_neg h, zero_div]

/-- **The part of the empty string** `z_c R z_{c'}` has the trace `[c = c'] n_c²`. -/
theorem trace_blockPart_nil (c c' : Fin M.blocks) :
    trace (M.blockPart (wordPassage (R.refPassage laws) []) c c') =
      if c = c' then (M.size c : L.K) * M.size c else 0 := by
  rw [MoritaLines.blockPart, trace_mul_passRightAct]
  have hb : passedBlock (wordPassage (R.refPassage laws) []) (leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim ([] : List (Fin R.letters))) (WordIdx R.letterDim []) L.K)) () () =
      leftMulR (R.regAlgebra laws) (M.blockUnit c) := by
    ext v s
    simp [passedBlock, passedConj, wordPassage, RefPassage.trivial, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply]
  rw [Fintype.sum_unique, show (default : WordIdx R.letterDim ([] : List (Fin R.letters))) = () from rfl, hb,
    trace_leftMulR_blockUnit M]
  simp only [coord_blockUnit M, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  split_ifs with h
  · subst h; rfl
  · simp

/-- The weight of the loop of a letter through all its readers. -/
theorem loopWeight_univ (x : Fin R.letters) (b c : Fin M.blocks) :
    M.loopWeight x Finset.univ b c =
      ((M.size c : L.K) * M.size c)⁻¹ * trace (M.blockPart (R.refPassage laws x) b c) := by
  rw [loopWeight_eq_trace M x Finset.univ b c, laws.reader_sum, Matrix.mul_one]

theorem blockUnit_idem (c : Fin M.blocks) : R.prod (M.blockUnit c) (M.blockUnit c) = M.blockUnit c := by
  rw [MoritaLines.blockUnit, ← MoritaRel.leftMulR_mulVec laws, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [R.leftMulR_finsum laws, Matrix.sum_mulVec]
  simp only [MoritaRel.leftMulR_mulVec laws, M.prod_unit_same]
  rw [Finset.sum_ite_eq']
  simp

/-- **The part between two blocks is a projection.** -/
theorem blockPart_idem {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    (hP : P.PassLeft (R.regAlgebra laws)) (c c' : Fin M.blocks) :
    M.blockPart P c c' * M.blockPart P c c' = M.blockPart P c c' := by
  unfold MoritaLines.blockPart
  have hcomm := leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) P hP (M.blockUnit c) (M.blockUnit c')
  have hL : (leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix Y Y L.K)) *
      (leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix Y Y L.K)) =
      leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix Y Y L.K) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← R.leftMulR_prod laws, blockUnit_idem M]
  have hρ : passRightAct (R.regAlgebra laws) P (M.blockUnit c') * passRightAct (R.regAlgebra laws) P (M.blockUnit c') =
      passRightAct (R.regAlgebra laws) P (M.blockUnit c') := by
    rw [RightLinVec.passRightAct_mul laws, blockUnit_idem M]
  calc _ = (leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix Y Y L.K)) *
        (passRightAct (R.regAlgebra laws) P (M.blockUnit c') *
          (leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix Y Y L.K))) *
            passRightAct (R.regAlgebra laws) P (M.blockUnit c') := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hcomm, ← Matrix.mul_assoc, hL, Matrix.mul_assoc, hρ]

/-- **The dimension of an idempotent's range is its trace.** -/
theorem finrank_range_eq_trace {Y : Type} [Fintype Y] [DecidableEq Y] {Q : Matrix Y Y L.K} (hQ : Q * Q = Q) :
    (Module.finrank L.K (LinearMap.range (Matrix.toLin' Q)) : L.K) = trace Q := by
  have hI : IsIdempotentElem (Matrix.toLin' Q) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hQ]
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ hI).trace, Matrix.trace_toLin'_eq]

theorem trace_submatrix_equiv {Y Y' : Type} [Fintype Y] [Fintype Y'] (Q : Matrix Y Y L.K) (e : Y' ≃ Y) :
    trace (Q.submatrix e e) = trace Q := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun y => Q y y)

theorem blockPart_reindex {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (P : RefPassage R.Reg Y L.K) (e : Y' ≃ Y) (c c' : Fin M.blocks) :
    M.blockPart (P.reindex e) c c' =
      (M.blockPart P c c').submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) (Equiv.prodCongr (Equiv.refl R.Reg) e) := by
  unfold MoritaLines.blockPart
  rw [passRightAct_reindex _ P (P.reindex e) e rfl rfl, ← Matrix.submatrix_mul_equiv _ _ _
    (Equiv.prodCongr (Equiv.refl R.Reg) e)]
  congr 1
  ext ⟨i, y⟩ ⟨b, z⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]

/-! ### The numbered string -/

theorem blockPart_selAt_comm (u : List (Fin R.letters)) (p : ℕ → ℕ) (c c' : Fin M.blocks) :
    M.blockPart (wordPassage (R.refPassage laws) u) c c' * R.selAt laws u p =
      R.selAt laws u p * M.blockPart (wordPassage (R.refPassage laws) u) c c' := by
  unfold MoritaLines.blockPart
  rw [Matrix.mul_assoc, (R.selAt_rightLin laws u p (M.blockUnit c')).symm, ← Matrix.mul_assoc,
    R.selAt_leftLinear laws u p, Matrix.mul_assoc]

theorem trace_four {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) {Lc Q : Matrix (R.Reg × Y) (R.Reg × Y) L.K}
    {ρu S' : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hL : RightLin (R.regAlgebra laws) P P Lc) (hQ : RightLin (R.regAlgebra laws) P P Q)
    (hρu : ∀ y, (leftMulR (R.regAlgebra laws) y ⊗ₖ (1 : Matrix W W L.K)) * ρu =
      ρu * (leftMulR (R.regAlgebra laws) y ⊗ₖ (1 : Matrix W W L.K)))
    (hS' : ∀ y, (leftMulR (R.regAlgebra laws) y ⊗ₖ (1 : Matrix W W L.K)) * S' =
      S' * (leftMulR (R.regAlgebra laws) y ⊗ₖ (1 : Matrix W W L.K))) :
    trace (firstOn Lc W * passOn P ρu * (firstOn Q W * passOn P S')) =
      ∑ d, ((M.size d : L.K) * M.size d)⁻¹ *
        trace (Lc * passRightAct (R.regAlgebra laws) P (M.blockUnit d) * Q) *
        traceL laws (ρu * S') (M.blockUnit d) := by
  have hc := R.firstOn_passOn_comm P hQ hρu
  have e : firstOn Lc W * passOn P ρu * (firstOn Q W * passOn P S') =
      firstOn (Lc * Q) W * passOn P (ρu * S') := by
    rw [← firstOn_mul, ← passOn_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (passOn P ρu), ← hc]
    simp only [Matrix.mul_assoc]
  have hX : RightLin (R.regAlgebra laws) P P (Lc * Q) := fun z => by
    rw [Matrix.mul_assoc, hQ z, ← Matrix.mul_assoc, hL z, Matrix.mul_assoc]
  have hS : ∀ y, (leftMulR (R.regAlgebra laws) y ⊗ₖ (1 : Matrix W W L.K)) * (ρu * S') =
      (ρu * S') * (leftMulR (R.regAlgebra laws) y ⊗ₖ (1 : Matrix W W L.K)) := fun y => by
    rw [← Matrix.mul_assoc, hρu, Matrix.mul_assoc, hS' y, Matrix.mul_assoc]
  rw [e, trace_firstOn_passOn M P hX hS]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_assoc Lc Q, hQ, Matrix.mul_assoc]

/-- **The trace of a part of a numbered string `x u`** through the middle blocks. -/
theorem trace_blockPart_selAt_cons (x : Fin R.letters) (u : List (Fin R.letters)) (p : ℕ → ℕ)
    (c c' : Fin M.blocks) :
    trace (M.blockPart (wordPassage (R.refPassage laws) (x :: u)) c c' * R.selAt laws (x :: u) p) =
      ∑ d, ((M.size d : L.K) * M.size d)⁻¹ *
        trace (M.blockPart (R.refPassage laws x) c d * R.readerAt x (p 0)) *
        trace (M.blockPart (wordPassage (R.refPassage laws) u) d c' * R.selAt laws u (fun k => p (k + 1))) := by
  change trace (M.blockPart ((R.refPassage laws x).cable (wordPassage (R.refPassage laws) u)) c c' *
    (firstOn (R.readerAt x (p 0)) (WordIdx R.letterDim u) *
      passOn (R.refPassage laws x) (R.selAt laws u fun k => p (k + 1)))) = _
  rw [blockPart_cable, trace_four M _ (leftMul_kron_rightLin _ (R.passLeft_letter laws x) _)
    (R.readerAt_rightLin laws x (p 0))
    (fun y => leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) _ (R.passLeft_wordPassage laws u) y _)
    (fun y => R.selAt_leftLinear laws u _ y)]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold traceL MoritaLines.blockPart
  rw [Matrix.mul_assoc (leftMulR (R.regAlgebra laws) (M.blockUnit d) ⊗ₖ _)]

theorem readerAt_val (x : Fin R.letters) (i : Fin (R.readerCount x)) : R.readerAt x i.val = R.reader x i := by
  unfold RecordDatum.readerAt
  simp [i.isLt]

section Lifted

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

theorem sigma_leftLift_cons (a : Fin n) (W : List (Fin n)) (ρ : H) :
    T.σ a * leftLift T.σ (a :: W) ρ = leftLift T.σ W ρ := by
  simp [leftLift, wordPerm, mul_assoc]

/-- **The weight of the nested unselected loops of a word is `n_{c'}^{-2}` times the trace of the part of its
string between `c` and `c'`.** -/
theorem unselWeight_eq_trace : ∀ (W : List (Fin n)) (ρ : H) (c c' : Fin M.blocks),
    T.unselWeight M W ρ c c' = ((M.size c' : L.K) * M.size c')⁻¹ *
      trace (M.blockPart (wordPassage (R.refPassage laws) (T.word W (leftLift T.σ W ρ))) c c')
  | [], ρ, c, c' => by
      rw [LiftedLetters.unselWeight, leftLift_nil]
      change _ = _ * trace (M.blockPart (wordPassage (R.refPassage laws) []) c c')
      rw [trace_blockPart_nil M]
      split_ifs with h
      · subst h; rw [inv_mul_cancel₀ (mul_ne_zero (M.size_ne c) (M.size_ne c))]
      · rw [mul_zero]
  | a :: W, ρ, c, c' => by
      rw [LiftedLetters.unselWeight]
      change _ = _ * trace (M.blockPart (wordPassage (R.refPassage laws)
        (T.lo (leftLift T.σ (a :: W) ρ) a :: T.word W (T.σ a * leftLift T.σ (a :: W) ρ))) c c')
      rw [sigma_leftLift_cons, trace_blockPart_cons M, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [unselWeight_eq_trace W ρ b c', loopWeight_univ M]
      ring

/-- **Lemma 14.49, the weight of a string without numbers**: the weight of the nested loops of a word `W`
ending at the lift `ρ` from the block `c` to the block `c'` is
`m_{c c'} = n_{c'}^{-2} dim(the part of N ⊗ S between c and c')`, `S` the string of the word at the inner lift and
the part the range of `(L_{z_c} ⊗ I) ρ_S(z_{c'})`. -/
theorem unselWeight_eq_partDim (W : List (Fin n)) (ρ : H) (c c' : Fin M.blocks) :
    T.unselWeight M W ρ c c' = ((M.size c' : L.K) ^ 2)⁻¹ *
      (Module.finrank L.K (LinearMap.range (Matrix.toLin'
        (M.blockPart (wordPassageAt T.σ (T.passage laws) W (leftLift T.σ W ρ)) c c'))) : L.K) := by
  rw [T.wordPassageAt_eq_reindex laws, blockPart_reindex M]
  rw [finrank_range_eq_trace (by
    rw [Matrix.submatrix_mul_equiv, blockPart_idem M _ (R.passLeft_wordPassage laws _)]),
    trace_submatrix_equiv, unselWeight_eq_trace M T, sq]

/-- The reader slots of a numbered word as positions. -/
def posNat (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) : ℕ → ℕ :=
  fun k => if h : k < (T.word W l).length then (pos ⟨k, h⟩).val else 0

theorem posNat_zero (a : Fin n) (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word (a :: W) l).length) → Fin (R.readerCount ((T.word (a :: W) l).get i))) :
    posNat T (a :: W) l pos 0 = (T.posHead pos).val := by
  simp [posNat, LiftedLetters.posHead, LiftedLetters.word]

theorem posNat_succ (a : Fin n) (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word (a :: W) l).length) → Fin (R.readerCount ((T.word (a :: W) l).get i))) :
    (fun k => posNat T (a :: W) l pos (k + 1)) = posNat T W (T.σ a * l) (T.posTail pos) := by
  funext k
  simp only [posNat, LiftedLetters.posTail]
  by_cases h : k < (T.word W (T.σ a * l)).length
  · rw [dif_pos (show k + 1 < (T.word (a :: W) l).length by simp [LiftedLetters.word]; omega), dif_pos h]
    rfl
  · rw [dif_neg (show ¬ k + 1 < (T.word (a :: W) l).length by simp [LiftedLetters.word]; omega), dif_neg h]

/-- **The weight of the nested selected loops of a numbered word is `n_{c'}^{-2}` times the trace of the part of
its numbered string between `c` and `c'`.** -/
theorem selWeight_eq_trace : ∀ (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (c c' : Fin M.blocks),
    T.selWeight M W l pos c c' = ((M.size c' : L.K) * M.size c')⁻¹ *
      trace (M.blockPart (wordPassage (R.refPassage laws) (T.word W l)) c c' *
        R.selAt laws (T.word W l) (posNat T W l pos))
  | [], l, pos, c, c' => by
      rw [LiftedLetters.selWeight]
      change _ = _ * trace (M.blockPart (wordPassage (R.refPassage laws) ([] : List (Fin R.letters))) c c' *
        (1 : Matrix (R.Reg × WordIdx R.letterDim ([] : List (Fin R.letters)))
          (R.Reg × WordIdx R.letterDim ([] : List (Fin R.letters))) L.K))
      rw [Matrix.mul_one, trace_blockPart_nil M]
      split_ifs with h
      · subst h; rw [inv_mul_cancel₀ (mul_ne_zero (M.size_ne c) (M.size_ne c))]
      · rw [mul_zero]
  | a :: W, l, pos, c, c' => by
      rw [LiftedLetters.selWeight]
      change _ = _ * trace (M.blockPart (wordPassage (R.refPassage laws) (T.lo l a :: T.word W (T.σ a * l))) c c' *
        R.selAt laws (T.lo l a :: T.word W (T.σ a * l)) (posNat T (a :: W) l pos))
      rw [trace_blockPart_selAt_cons M, Finset.mul_sum, posNat_zero, posNat_succ]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [selWeight_eq_trace W (T.σ a * l) (T.posTail pos) b c', loopWeight_eq_trace M, Finset.sum_singleton,
        readerAt_val]
      ring

/-- **Lemma 14.49, the weight of a numbered string**: the weight of the nested selected loops of a word with
the reader slots `pos` from the block `c` to the block `c'` is `n_{c'}^{-2} dim(the part of the pure numbered
string between c and c')`, the part the range of `(L_{z_c} ⊗ I) ρ_S(z_{c'})` on the range of the transported
readers at the slots. -/
theorem selWeight_eq_partDim (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (c c' : Fin M.blocks) :
    T.selWeight M W l pos c c' = ((M.size c' : L.K) ^ 2)⁻¹ *
      (Module.finrank L.K (LinearMap.range (Matrix.toLin'
        (M.blockPart (wordPassageAt T.σ (T.passage laws) W l) c c' * T.selAtL laws W l (posNat T W l pos)))) : L.K) := by
  have hsel : T.selAtL laws W l (posNat T W l pos) =
      (R.selAt laws (T.word W l) (posNat T W l pos)).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv W l).symm)
        (Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv W l).symm) := by
    rfl
  rw [T.wordPassageAt_eq_reindex laws, blockPart_reindex M, hsel, Matrix.submatrix_mul_equiv]
  have hidem : (M.blockPart (wordPassage (R.refPassage laws) (T.word W l)) c c' *
      R.selAt laws (T.word W l) (posNat T W l pos)) * (M.blockPart (wordPassage (R.refPassage laws) (T.word W l)) c c' *
      R.selAt laws (T.word W l) (posNat T W l pos)) = M.blockPart (wordPassage (R.refPassage laws) (T.word W l)) c c' *
      R.selAt laws (T.word W l) (posNat T W l pos) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.selAt laws _ _), ← blockPart_selAt_comm M, Matrix.mul_assoc,
      R.selAt_idem laws, ← Matrix.mul_assoc, blockPart_idem M _ (R.passLeft_wordPassage laws _)]
  rw [finrank_range_eq_trace (by rw [Matrix.submatrix_mul_equiv, hidem]), trace_submatrix_equiv,
    selWeight_eq_trace M T, sq]

end Lifted

end SymPlGH.Paper.LoopsBridge
