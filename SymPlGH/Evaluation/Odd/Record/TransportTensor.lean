module

public import SymPlGH.Evaluation.Odd.Record.SelectedNodes

/-!
# Transports through the tensor rule

Lemma 14.24 (a letter keeps its position through a gate), Lemma 13.27 (across a branch with the list `h` the
position `i` becomes `h_c(i)`), Lemma 14.34.

A transport carries the selection at the input positions to the selection at the output positions
(`Transports`). Tensor products of transports are transports, the input positions of the first map moved
by the list of the second branch (`tensorConj_transport`, `transports_tensor`); composites of transports
are transports (`transports_comp`). Through a transport the selection at the output is pulled back to the
input (`Transports.pull_back`): inserting it after a cup of a word whose legs reach a reader layer through
transports leaves the composite unchanged (`Transports.insert`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

omit [Fintype V] [DecidableEq V] in
/-- **The tensor rule on a selected input** (Lemma 13.27): the first map sees its input selection moved
by the list of the second branch. -/
theorem tensorConj_selIn (laws : R.Laws) (PY : RefPassage R.Reg Y L.K) (hPY : R.SlotNatural PY) {h : R.Perms}
    {Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K} {X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K}
    {Ts Ths : Matrix (R.Reg × Y) (R.Reg × Y) L.K} {St : Matrix (R.Reg × Y') (R.Reg × Y') L.K}
    (hTs : RightLin (R.regAlgebra laws) PY PY Ts)
    (hconj : (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) * Ts = Ths * (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)))
    (hUg : R.Twisted laws h (atUnit (R.regAlgebra laws) X)) :
    tensorConj (R.regAlgebra laws) PY Z X * (firstOn Ts Y' * passOn PY St) =
      onFirst (atUnit (R.regAlgebra laws) Z * Ths * PY.cinv) V' *
        onSecond Y (atUnit (R.regAlgebra laws) X * St) * passFirst PY Y' := by
  obtain ⟨Uf, hUfd⟩ : ∃ U, U = atUnit (R.regAlgebra laws) Z := ⟨_, rfl⟩
  obtain ⟨Ug, hUgd⟩ : ∃ U, U = atUnit (R.regAlgebra laws) X := ⟨_, rfl⟩
  rw [← hUgd] at hUg
  -- `K = c T_s c^{-1}` is of left-multiplication type
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Y × R.Reg) (Y × R.Reg) L.K, K = PY.c * Ts * PY.cinv := ⟨_, rfl⟩
  have hKc : ∀ z, K * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) =
      ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * K := by
    rw [hK]; exact R.comm_rightMul_of_rightLin PY PY hTs
  have hKw := eq_leftType_of_comm_rightMul (R.regAlgebra laws) hKc
  obtain ⟨w, hwd⟩ : ∃ w : Y → Y → R.Reg → L.K, w = fun v y t => ∑ u, R.unit u * K (v, t) (y, u) :=
    ⟨_, rfl⟩
  have hw : ∀ y' v y s, K (y', v) (y, s) = ∑ t, w y' y t * R.mul v (t, s) := by
    intro y' v y s; rw [hwd]; exact hKw y' v y s
  obtain ⟨Kh, hKhd⟩ : ∃ Kh : Matrix (Y × R.Reg) (Y × R.Reg) L.K,
      Kh = Matrix.of fun p q => ∑ t, (R.slotAction h *ᵥ w p.1 q.1) t * R.mul p.2 (t, q.2) := ⟨_, rfl⟩
  -- `c^{-1} K^h = T_{hs} c^{-1}`
  have hKh : PY.cinv * Kh = Ths * PY.cinv := by
    have hc := R.leftType_conj_slotAction laws h w hw
    rw [← hKhd] at hc
    calc PY.cinv * Kh
          = PY.cinv * (((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h) * (PY.c * Ts * PY.cinv) *
              ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h⁻¹)) := by rw [hc, hK]
      _ = PY.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h) * PY.c * Ts *
              (PY.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) * PY.cinv * PY.c * Ts *
              ((R.slotAction h⁻¹ ⊗ₖ (1 : Matrix Y Y L.K)) * PY.cinv) := by rw [hPY.cinv h, hPY.cinv h⁻¹]
      _ = (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) * Ts *
              ((R.slotAction h⁻¹ ⊗ₖ (1 : Matrix Y Y L.K)) * PY.cinv) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc PY.cinv PY.c, PY.cinv_c, Matrix.one_mul]
      _ = Ths * ((R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) * (R.slotAction h⁻¹ ⊗ₖ (1 : Matrix Y Y L.K))) *
              PY.cinv := by rw [hconj]; simp only [Matrix.mul_assoc]
      _ = Ths * PY.cinv := by
            rw [← Matrix.mul_kronecker_mul, ← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one,
              Matrix.one_mul, one_kronecker_one, Matrix.mul_one]
  -- the tensor rule on the selected input
  have hin : tensorConj (R.regAlgebra laws) PY Z X * (firstOn Ts Y' * passOn PY St) =
      onFirst (Uf * Ths * PY.cinv) V' * onSecond Y (Ug * St) * passFirst PY Y' := by
    have e1 := passFirst_firstOn (R := R) (Y' := Y') PY Ts
    rw [← hK] at e1
    have e2 := R.onSecond_kronFirst_twisted (Y' := Y') hUg w hw
    rw [← hKhd] at e2
    calc tensorConj (R.regAlgebra laws) PY Z X * (firstOn Ts Y' * passOn PY St)
          = onFirst (Uf * PY.cinv) V' * onSecond Y Ug * (passFirst PY Y' * firstOn Ts Y') *
              passOn PY St := by
            rw [tensorConj_eq, ← hUfd, ← hUgd]; simp only [Matrix.mul_assoc]
      _ = onFirst (Uf * PY.cinv) V' * (onSecond Y Ug * kronFirst K Y') *
              (passFirst PY Y' * passOn PY St) := by
            rw [e1]; simp only [Matrix.mul_assoc]
      _ = onFirst (Uf * PY.cinv) V' * (kronFirst Kh V' * onSecond Y Ug) *
              (onSecond Y St * passFirst PY Y') := by
            rw [e2, passFirst_passOn (R := R)]
      _ = onFirst (Uf * PY.cinv * Kh) V' * (onSecond Y Ug * onSecond Y St) * passFirst PY Y' := by
            rw [← R.onFirst_mul_kronFirst]; simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [onSecond_mul, Matrix.mul_assoc Uf, hKh, ← Matrix.mul_assoc]
  rw [hin, hUfd, hUgd]

/-- The passed selection of the second output word commutes past the first factor of the tensor rule. -/
theorem passOn_onFirst_comm (laws : R.Laws) (PY : RefPassage R.Reg Y L.K) (PV : RefPassage R.Reg V L.K)
    {M : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hM : RightLin (R.regAlgebra laws) PY PV M)
    {Sq : Matrix (R.Reg × V') (R.Reg × V') L.K}
    (hSq : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V' V' L.K)) * Sq =
      Sq * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V' V' L.K))) :
    passOn PV Sq * onFirst (M * PY.cinv) V' = onFirst (M * PY.cinv) V' * onSecond Y Sq := by
  have hTc := R.comm_rightMul_of_rightLin PY PV hM
  have hTw := eq_leftType_of_comm_rightMul (R.regAlgebra laws) hTc
  have e3 := onSecond_kronFirst_comm (V' := V') (R.regAlgebra laws) _ (fun v a y b => hTw v a y b) hSq
  have e4 := passFirst_onFirst (V' := V') PV (PV.c * (M) * PY.cinv)
  have hT' : PV.c * (M * PY.cinv) = PV.c * (M) * PY.cinv := by
    simp only [Matrix.mul_assoc]
  have hT'' : PV.cinv * (PV.c * (M) * PY.cinv) = M * PY.cinv := by
    simp only [← Matrix.mul_assoc, PV.cinv_c, Matrix.one_mul]
  rw [hT''] at e4
  calc passOn PV Sq * onFirst (M * PY.cinv) V'
        = passFirstInv PV V' * onSecond V Sq * (passFirst PV V' * onFirst (M * PY.cinv) V') := by
          unfold passOn; simp only [Matrix.mul_assoc]
    _ = passFirstInv PV V' * (onSecond V Sq * kronFirst (PV.c * (M) * PY.cinv) V') := by
          rw [passFirst_mul_onFirst, hT', Matrix.mul_assoc]
    _ = passFirstInv PV V' * kronFirst (PV.c * (M) * PY.cinv) V' * onSecond Y Sq := by
          rw [e3, ← Matrix.mul_assoc]
    _ = _ := by rw [← e4]

/-- **Tensor products of transports are transports** (Lemma 13.27). -/
theorem tensorConj_transport (laws : R.Laws) (PY : RefPassage R.Reg Y L.K) (PV : RefPassage R.Reg V L.K)
    (hPY : R.SlotNatural PY) {h : R.Perms}
    {Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K} {X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K}
    {Ts Ths : Matrix (R.Reg × Y) (R.Reg × Y) L.K} {Tq : Matrix (R.Reg × V) (R.Reg × V) L.K}
    {St : Matrix (R.Reg × Y') (R.Reg × Y') L.K} {Sq : Matrix (R.Reg × V') (R.Reg × V') L.K}
    (hTs : RightLin (R.regAlgebra laws) PY PY Ts)
    (hconj : (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) * Ts = Ths * (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)))
    (hUf : RightLin (R.regAlgebra laws) PY PV (atUnit (R.regAlgebra laws) Z))
    (hUg : R.Twisted laws h (atUnit (R.regAlgebra laws) X))
    (hSq : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V' V' L.K)) * Sq =
      Sq * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V' V' L.K)))
    (tf : atUnit (R.regAlgebra laws) Z * Ths = Tq * atUnit (R.regAlgebra laws) Z)
    (tg : atUnit (R.regAlgebra laws) X * St = Sq * atUnit (R.regAlgebra laws) X) :
    tensorConj (R.regAlgebra laws) PY Z X * (firstOn Ts Y' * passOn PY St) =
      (firstOn Tq V' * passOn PV Sq) * tensorConj (R.regAlgebra laws) PY Z X := by
  rw [R.tensorConj_selIn laws PY hPY hTs hconj hUg, tf, tg, tensorConj_eq]
  calc onFirst (Tq * atUnit (R.regAlgebra laws) Z * PY.cinv) V' *
        onSecond Y (Sq * atUnit (R.regAlgebra laws) X) * passFirst PY Y'
        = onFirst (Tq * (atUnit (R.regAlgebra laws) Z * PY.cinv)) V' *
            (onSecond Y Sq * onSecond Y (atUnit (R.regAlgebra laws) X)) * passFirst PY Y' := by
          rw [onSecond_mul]; simp only [Matrix.mul_assoc]
    _ = firstOn Tq V' * (onFirst (atUnit (R.regAlgebra laws) Z * PY.cinv) V' * onSecond Y Sq) *
            onSecond Y (atUnit (R.regAlgebra laws) X) * passFirst PY Y' := by
          rw [← firstOn_mul_onFirst (R := R)]; simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [← R.passOn_onFirst_comm laws PY PV hUf hSq]
          simp only [Matrix.mul_assoc]

/-! ## Transports at the nodes of an expression -/

/-- Composites of transports are transports. -/
theorem transports_comp (laws : R.Laws) {u v w : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature v w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g))
    (hc : R.ConsistentNode laws (Expr.comp f g) ℓ) {p q r : ℕ → ℕ}
    (hf : R.Transports laws (R.unitOf laws f ℓ.2.1) p q) (hg : R.Transports laws (R.unitOf laws g ℓ.2.2) q r) :
    R.Transports laws (R.unitOf laws (Expr.comp f g) ℓ) p r := by
  rw [R.unitOf_comp laws f g ℓ hc]
  exact hf.comp hg

/-! ## Pulling a selection back through a transport -/

/-- **The selection at the output of a transport is the selection at its input, pulled back.** -/
theorem Transports.pull_back {laws : R.Laws} {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} {p q : ℕ → ℕ}
    (h : R.Transports laws X p q) : R.selAt laws v q * X = X * R.selAt laws u p := h.symm

/-- **Inserting the pulled-back selection after a cup** (Lemma 14.34, the readers at the travelling
positions of the legs of a cup): for a transport `T` from the output word of `C` to a reader layer at
`q`, inserting the selection at the pulled-back positions `p` between `C` and `T` does not change the
composite read at `q`. -/
theorem Transports.insert {laws : R.Laws} {u v : List (Fin R.letters)} {W : Type} [Fintype W]
    {T : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} {p q : ℕ → ℕ}
    (h : R.Transports laws T p q) (C : Matrix (R.Reg × WordIdx R.letterDim u) W L.K) :
    R.selAt laws v q * (T * (R.selAt laws u p * C)) = R.selAt laws v q * (T * C) := by
  calc R.selAt laws v q * (T * (R.selAt laws u p * C))
        = R.selAt laws v q * T * (R.selAt laws u p * C) := (Matrix.mul_assoc _ _ _).symm
    _ = T * (R.selAt laws u p * R.selAt laws u p * C) := by
          rw [h.pull_back]; simp only [Matrix.mul_assoc]
    _ = R.selAt laws v q * T * C := by
          rw [R.selAt_idem, h.pull_back, Matrix.mul_assoc]
    _ = _ := Matrix.mul_assoc _ _ _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
