module

public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.TermSlotMove

/-!
# The interchange law of opened maps with a twisted second factor

Lemma 13.25 (the tensor rule and the interchange law of opened maps); Theorem 15.20 (a
subtree inserted in a gap, extracted as an actual map from its slot line, after orienting the cut).

For opened maps `f, g` on a first word and `f', g'` on a second word, with `f` right-linear and the value of `g'` at
the unit twisted by the slot permutation `α_h` (`g' L_x = L_{α_h x} g'`, `Twisted`), the composite of the tensor
products is the tensor product of the composites with the first factor `f` moved by `α_h`:
`(g ⊠ g') (f ⊠ f') = (g ∘ moveRef h f) ⊠ (g' ∘ f')` (`otensor_ocomp_twisted`). At `h = 1` this is `otensor_ocomp`.
The proof is that of `tensorConj_mul`: the left-multiplication type operator `c_V F̂ c_Y⁻¹` passes `I ⊗ Ĝ'` with its
coefficients moved by `α_h` (`onSecond_kronFirst_twistedBy_rect`), which is conjugation by `I ⊗ α_h`
(`leftType_conj_rect`), and the slot naturality of the passages turns it into the move of `F̂`.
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

section Rect

variable {Y V W' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype W'] [DecidableEq W'] [Fintype V'] [DecidableEq V']

/-- **An operator of left-multiplication type passes `I ⊗ S` for `S` twisted by `φ`**, its coefficients moved by
`φ` (rectangular form). -/
theorem onSecond_kronFirst_twistedBy_rect {laws : R.Laws} {φ : Matrix R.Reg R.Reg L.K}
    {S : Matrix (R.Reg × W') (R.Reg × V') L.K} (hS : R.TwistedBy laws φ S)
    {K : Matrix (V × R.Reg) (Y × R.Reg) L.K} (w : V → Y → R.Reg → L.K)
    (hw : ∀ v a y b, K (v, a) (y, b) = ∑ t, w v y t * R.mul a (t, b)) :
    onSecond V S * kronFirst K V' =
      kronFirst (Matrix.of fun p q => ∑ t, (φ *ᵥ w p.1 q.1) t * R.mul p.2 (t, q.2) :
        Matrix (V × R.Reg) (Y × R.Reg) L.K) W' * onSecond Y S := by
  ext ⟨v, a, w'⟩ ⟨y, b, v'⟩
  have ht := congrFun (congrFun (hS (w v y)) (a, w')) (b, v')
  rw [mul_kron_one_apply', kron_one_mul_apply''] at ht
  simp only [onSecond, kronFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hw]
  simp only [leftMulR, regAlgebra, Matrix.of_apply] at ht
  calc ∑ a₁, S (a, w') (a₁, v') * ∑ t, w v y t * R.mul a₁ (t, b)
        = ∑ a₁, S (a, w') (a₁, v') * ∑ t, R.mul a₁ (t, b) * w v y t :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a₁, (∑ t, R.mul a (t, a₁) * (φ *ᵥ w v y) t) * S (a₁, w') (b, v') := ht
    _ = _ := Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring

/-- **An operator of left-multiplication type conjugated by `I ⊗ φ`**, for a multiplicative `φ` with right inverse
`ψ`: its coefficients are moved by `φ` (rectangular form). -/
theorem leftType_conj_rect (laws : R.Laws) {φ ψ : Matrix R.Reg R.Reg L.K} (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ))
    (hψ : φ * ψ = 1) {K : Matrix (V × R.Reg) (Y × R.Reg) L.K} (w : V → Y → R.Reg → L.K)
    (hw : ∀ v a y b, K (v, a) (y, b) = ∑ t, w v y t * R.mul a (t, b)) :
    (Matrix.of fun p q => ∑ t, (φ *ᵥ w p.1 q.1) t * R.mul p.2 (t, q.2) :
        Matrix (V × R.Reg) (Y × R.Reg) L.K) =
      ((1 : Matrix V V L.K) ⊗ₖ φ) * K * ((1 : Matrix Y Y L.K) ⊗ₖ ψ) := by
  ext ⟨v, a⟩ ⟨y, b⟩
  rw [mul_one_kron_apply]
  simp only [one_kron_mul_apply, hw, Matrix.of_apply]
  have hconj : ∀ t, φ * leftMulR (R.regAlgebra laws) (Pi.single t 1) * ψ =
      leftMulR (R.regAlgebra laws) (φ *ᵥ Pi.single t 1) := by
    intro t
    rw [R.leftMul_of_mul_eq laws hφ, Matrix.mul_assoc, hψ, Matrix.mul_one]
  have he : ∀ t, ∑ s', (∑ v₁, φ a v₁ * R.mul v₁ (t, s')) * ψ s' b =
      ∑ r, R.mul a (r, b) * φ r t := by
    intro t
    have := congrFun (congrFun (hconj t) a) b
    simp only [Matrix.mul_apply, leftMulR_single, regAlgebra] at this
    rw [this]
    simp only [leftMulR, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc ∑ t, (φ *ᵥ w v y) t * R.mul a (t, b)
        = ∑ t, w v y t * ∑ r, R.mul a (r, b) * φ r t := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, w v y t * ∑ s', (∑ v₁, φ a v₁ * R.mul v₁ (t, s')) * ψ s' b := by
          simp only [he]
    _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Rect

section Interchange

variable {Y V W Y' V' W' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']
  [Fintype W'] [DecidableEq W']

/-- **The interchange law at the unit with a twisted second outer factor**: the tensor rule composed with the
tensor rule is the tensor rule of the composites, the first inner factor moved by the twist of the second outer
factor. -/
theorem tensorConj_mul_twisted (laws : R.Laws) (PY : RefPassage R.Reg Y L.K) (PV : RefPassage R.Reg V L.K)
    (hPY : R.SlotNatural PY) (hPV : R.SlotNatural PV) (h : R.Perms)
    (G : Matrix (R.Reg × W) ((R.Reg × R.Reg) × V) L.K) (G' : Matrix (R.Reg × W') ((R.Reg × R.Reg) × V') L.K)
    (F : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) (F' : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K)
    (hF : RightLin (R.regAlgebra laws) PY PV (atUnit (R.regAlgebra laws) F))
    (hG' : R.Twisted laws h (atUnit (R.regAlgebra laws) G')) :
    tensorConj (R.regAlgebra laws) PV G G' * tensorConj (R.regAlgebra laws) PY F F' =
      tensorConj (R.regAlgebra laws) PY (compNode (R.regAlgebra laws) G (R.moveRef h F))
        (compNode (R.regAlgebra laws) G' F') := by
  set A := R.regAlgebra laws with hA
  set Tt := PV.c * atUnit A F * PY.cinv with hTtdef
  have hTt : ∀ z', Tt * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR A z') =
      ((1 : Matrix V V L.K) ⊗ₖ rightMulR A z') * Tt := by
    intro z'
    have hz := hF z'
    unfold passRightAct at hz
    calc PV.c * atUnit A F * PY.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR A z')
          = PV.c * (atUnit A F * (PY.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR A z') * PY.c)) *
              PY.cinv := by
            simp only [Matrix.mul_assoc, PY.c_cinv, Matrix.mul_one]
      _ = PV.c * (PV.cinv * ((1 : Matrix V V L.K) ⊗ₖ rightMulR A z') * PV.c * atUnit A F) *
              PY.cinv := by rw [hz]
      _ = ((1 : Matrix V V L.K) ⊗ₖ rightMulR A z') * (PV.c * atUnit A F * PY.cinv) := by
            simp only [← Matrix.mul_assoc, PV.c_cinv, Matrix.one_mul]
  have hFhat : atUnit A F * PY.cinv = PV.cinv * Tt := by
    simp only [Tt, ← Matrix.mul_assoc, PV.cinv_c, Matrix.one_mul]
  have hTe := eq_leftType_of_comm_rightMul A hTt
  set w : V → Y → R.Reg → L.K := fun v y t => ∑ u, A.unit u * Tt (v, t) (y, u) with hwdef
  have hcomm := onSecond_kronFirst_twistedBy_rect (V' := V') ((twisted_iff_twistedBy).mp hG') w hTe
  have hconj := leftType_conj_rect laws (R.slotAction_mul_eq laws h)
    (by rw [← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one]) w hTe
  rw [hconj] at hcomm
  -- the moved inner factor
  have hmove : atUnit A (R.moveRef h F) * PY.cinv =
      PV.cinv * (((1 : Matrix V V L.K) ⊗ₖ R.slotAction h) * Tt * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h⁻¹)) := by
    rw [hA, atUnit_moveRef]
    simp only [moveRef₁, Tt, Matrix.mul_assoc]
    rw [hPY.cinv h⁻¹]
    rw [← Matrix.mul_assoc PV.cinv ((1 : Matrix V V L.K) ⊗ₖ R.slotAction h), ← hPV.cinv h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R.slotAction h ⊗ₖ (1 : Matrix V V L.K)) PV.cinv, ← Matrix.mul_assoc _ PV.c,
      Matrix.mul_assoc (R.slotAction h ⊗ₖ (1 : Matrix V V L.K)) PV.cinv PV.c, PV.cinv_c, Matrix.mul_one]
  rw [tensorConj_eq, tensorConj_eq, tensorConj_eq, atUnit_compNode, atUnit_compNode, hFhat,
    passFirst_onFirst, Matrix.mul_assoc (atUnit A G), hmove]
  calc onFirst (atUnit A G * PV.cinv) W' * onSecond V (atUnit A G') * passFirst PV V' *
        (passFirstInv PV V' * kronFirst Tt V' * onSecond Y (atUnit A F') * passFirst PY Y')
        = onFirst (atUnit A G * PV.cinv) W' * (onSecond V (atUnit A G') * kronFirst Tt V') *
            onSecond Y (atUnit A F') * passFirst PY Y' := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (passFirst PV V'), passFirst_mul_inv, Matrix.one_mul]
    _ = onFirst (atUnit A G * PV.cinv) W' *
            kronFirst (((1 : Matrix V V L.K) ⊗ₖ R.slotAction h) * Tt *
              ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h⁻¹)) W' *
            onSecond Y (atUnit A G' * atUnit A F') * passFirst PY Y' := by
          rw [hcomm, ← onSecond_mul]
          simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [SymPlGH.Evaluation.Odd.Record.onFirst_mul_kronFirst]
          simp only [Matrix.mul_assoc]

/-- **The interchange law of opened maps with a twisted second outer factor**: for a right-linear first inner factor
`f` and a second outer factor `g'` twisted by `α_h`, `(g ⊠ g') (f ⊠ f') = (g ∘ moveRef h f) ⊠ (g' ∘ f')`. -/
theorem otensor_ocomp_twisted (laws : R.Laws) {u v w u' v' w' : List (Fin R.letters)} (h : R.Perms)
    (g : R.OMap v w) (g' : R.OMap v' w') (f : R.OMap u v) (f' : R.OMap u' v')
    (hf : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) v) (atUnit (R.regAlgebra laws) f))
    (hg' : R.Twisted laws h (atUnit (R.regAlgebra laws) g')) :
    ocomp laws (otensor laws g g') (otensor laws f f') =
      otensor laws (ocomp laws g (R.moveRef h f)) (ocomp laws g' f') := by
  simp only [ocomp, otensor]
  rw [compNode_submatrix, tensorNode, tensorNode, compNode_leftExtend_leftExtend,
    tensorConj_mul_twisted laws _ _ (R.slotNatural_wordPassage laws u) (R.slotNatural_wordPassage laws v) h
      g g' f f' hf hg']
  rfl

end Interchange

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
