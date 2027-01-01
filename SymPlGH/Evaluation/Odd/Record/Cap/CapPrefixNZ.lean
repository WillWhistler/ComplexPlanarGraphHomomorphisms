module

public import SymPlGH.Evaluation.Odd.Record.PrefixCupDensities
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitAct
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnit
public import SymPlGH.Evaluation.Odd.Record.Reflection
public import SymPlGH.Evaluation.Odd.Record.ElemAction
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.TransportPasses
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.RecordFamily

public import SymPlGH.Evaluation.Odd.Record.FamilySteps
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwists
public import SymPlGH.Evaluation.Odd.Record.RouteTransport
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSameFibre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The density of a prefix of a cap system does not vanish exactly when its caps do not

Theorem 15.20 and Lemma 15.23 (each connected interval of removed positions carries a full cup diagram, with the
identity on the remaining positions; the inserted state of a cap is read at the member reached at its gap),
Lemmas 13.27, 15.17 and 15.24.

Tools in the fibre: an operator put in the gap of another is nonzero when both are (`gapOpOf_ne_zero`), the density of
a spinor vanishes only with the spinor (`vecMulVec_star_ne_zero_iff`), the passage unitaries of the label `1` keep a
nonzero sum of spinor densities nonzero (`transportOp_sum_ne_zero`). The density after a cap layer is the insertion of
the cap's adjoint state in the density of the rest (`mapDensity_capStep`). The block state of the cap is the cut of
one uncut state `B` at every member (`VerFamily.FreshUniform`): `e_j B` acts at the member `j` reached at its gap, and
the operator in the gap is the fibre of `e_i B` at the member `i` where the cap is keyed. The insertion law
(`insertDensity_physWPOp`) with the faithfulness of the action and of the fibre gives: the inserted density is nonzero
exactly when the scalar of the cap's density is and the operator in the gap is (`insertDensity_ne_zero_iff`). Hence the
density of a prefix does not vanish exactly when the labels of its nodes are `1`, its caps do not vanish at the members
reached at their gaps and their fresh blocks do not vanish at the members where they are keyed
(`prefixDensity_ne_zero_iff`, `capFreshNZ`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum Bend

/-! ### The labels of a cap layer -/

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

section Codes

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **The labels of a cap node whose codes are `1`.** -/
theorem labels_of_nodeOnes {l r u : List (Fin R.letters)} (X : Expr R.signature u []) (hX : Expr.arity X = 1)
    {w : List (Fin R.letters)} (rest : Expr R.signature (l ++ [] ++ r) w)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest))
    (h : R.nodeOnes code hr (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest) ℓ 0) :
    ℓ.1 = 1 ∧ ℓ.2.1.1 = 1 ∧ ℓ.2.1.2.1.1 = 1 ∧ ℓ.2.1.2.1.2.1 = 1 ∧ R.topLabel X ℓ.2.1.2.1.2.2 = 1 ∧
      ℓ.2.1.2.2 = 1 ∧ R.topLabel rest ℓ.2.2 = 1 := by
  have hlen : ∀ i < 7, i < 2 + Expr.arity (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r) :
      Expr R.signature (l ++ u ++ r) (l ++ [] ++ r)) := by
    intro i hi
    simp only [Expr.arity, hX]
    omega
  have hc : ∀ i (hi : i < 7), [code ℓ.1, code ℓ.2.1.1, code ℓ.2.1.2.1.1, code ℓ.2.1.2.1.2.1,
      code (R.topLabel X ℓ.2.1.2.1.2.2), code ℓ.2.1.2.2, code (R.topLabel rest ℓ.2.2)].getD i (code 1) = code 1 :=
    fun i hi => (R.layerCodes_capLayer code hr X hX rest ℓ i (hlen i hi)).symm.trans (h ⟨i, hlen i hi⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hc 0 (by norm_num)
  · simpa using hc 1 (by norm_num)
  · simpa using hc 2 (by norm_num)
  · simpa using hc 3 (by norm_num)
  · simpa using hc 4 (by norm_num)
  · simpa using hc 5 (by norm_num)
  · simpa using hc 6 (by norm_num)

end Codes

open Classical in
/-- **The term of the prefix after a cap layer whose labels are `1`** is the term of the shorter prefix of the rest
after the opened `1_l ⊗ term(X) ⊗ 1_r`. -/
theorem termOf_capPrefix_succ {l r u : List (Fin R.letters)} (X : Expr R.signature u [])
    {w : List (Fin R.letters)} (rest : Expr R.signature (l ++ [] ++ r) w) (n : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest))
    (h0 : ℓ.1 = 1) (h1 : ℓ.2.1.1 = 1) (h2 : ℓ.2.1.2.1.1 = 1) (h3 : ℓ.2.1.2.1.2.1 = 1)
    (h4 : R.topLabel X ℓ.2.1.2.1.2.2 = 1) (h5 : ℓ.2.1.2.2 = 1) (h6 : R.topLabel rest ℓ.2.2 = 1) :
    Record.termOf R laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) (R.spinePrefix rest n).2)
        (ℓ.1, ℓ.2.1, R.spinePrefixLabels rest ℓ.2.2 n) =
      ocomp laws (Record.termOf R laws (R.spinePrefix rest n).2 (R.spinePrefixLabels rest ℓ.2.2 n))
        (midOp laws l (Record.termOf R laws X ℓ.2.1.2.1.2.2) r) := by
  have hL : R.LeftLinear (Record.termOf R laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r))
      (R.spinePrefix rest n).2) (ℓ.1, ℓ.2.1, R.spinePrefixLabels rest ℓ.2.2 n)) := R.term_leftLinear laws _ _
  have hRl : R.LeftLinear (ocomp laws (Record.termOf R laws (R.spinePrefix rest n).2 (R.spinePrefixLabels rest ℓ.2.2 n))
      (midOp laws l (Record.termOf R laws X ℓ.2.1.2.1.2.2) r)) :=
    R.leftLinear_compNode laws (R.term_leftLinear laws _ _) _
  rw [R.eq_leftExtend_atUnit laws hL, R.eq_leftExtend_atUnit laws hRl]
  congr 1
  change R.termX laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) (R.spinePrefix rest n).2)
    (ℓ.1, ℓ.2.1, R.spinePrefixLabels rest ℓ.2.2 n) = _
  rw [R.atUnit_term_comp laws, ocomp, atUnit_compNode, R.atUnit_midOp laws]
  have htp : R.topLabel (R.spinePrefix rest n).2 (R.spinePrefixLabels rest ℓ.2.2 n) = 1 := by
    rw [R.topLabel_spinePrefix]
    exact h6
  have hcond : R.topLabel (R.spinePrefix rest n).2 (R.spinePrefixLabels rest ℓ.2.2 n) *
      R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ.2.1 = ℓ.1 := by
    change _ * ℓ.2.1.1 = ℓ.1
    rw [htp, h1, h0, one_mul]
  rw [ite_eq_left hcond, R.termX_capLayer laws X ℓ.2.1]
  have hconds : ℓ.2.1.2.1.1 * ℓ.2.1.2.2 = ℓ.2.1.1 ∧ ℓ.2.1.2.1.2.1 * R.topLabel X ℓ.2.1.2.1.2.2 = ℓ.2.1.2.1.1 ∧
      (1 : R.Perms) = ℓ.2.1.2.1.2.1 ∧ (1 : R.Perms) = ℓ.2.1.2.2 := by
    refine ⟨?_, ?_, h3.symm, h5.symm⟩
    · rw [h2, h5, h1, one_mul]
    · rw [h3, h4, h2, one_mul]
  rw [ite_eq_left hconds]
  rfl

end RecordDatum

/-! ### The caps of a cap system after its first cap -/

section Caps

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- A cap vertex with its positions moved by `orig`. -/
def CapVertex.moveBy (orig : List ℕ) (x : CapVertex S G) : CapVertex S G :=
  ⟨x.coupon, x.labels, x.positions.map fun q => orig.getD q 0⟩

end Caps

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

/-! ### Operators in the fibre -/

section Fibre

variable {p : ℕ} {spin : Fin p → ℕ}

/-- **The density of a spinor vanishes only with the spinor.** -/
theorem vecMulVec_star_ne_zero_iff {X : Type} (v : X → ℂ) : Matrix.vecMulVec v (star v) ≠ 0 ↔ ∃ t, v t ≠ 0 := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    apply h
    ext a b
    simp [Matrix.vecMulVec_apply, hall a]
  · rintro ⟨t, ht⟩ h0
    have h1 := congrFun (congrFun h0 t) t
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact ht h2
    · exact ht (star_eq_zero.mp h2)

end Fibre

namespace VerificationData
open VerShared (opCoords_injective)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

/-! ### The density of a prefix -/

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (Kc : V.CapKeyTableP) (Ec : V.CapParityTable)

end VerificationData

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (Kc : V.CapKeyTableP) (Ec : V.CapParityTable)

omit V Kc Ec in
/-- **A term with top label `1` commutes with left multiplication.** -/
theorem leftComm_termOf_one {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (htop : R.topLabel e ℓ = 1) : R.LeftComm laws (termOf R laws e ℓ) :=
  fun x => by
    have h := R.term_twistedLeft laws e ℓ x
    rw [htop, laws.slotAction_one, Matrix.one_mulVec] at h
    exact h.symm

end VerificationData

namespace VerificationData
open VerShared (exists_opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (Kc : V.CapKeyTableP) (Ec : V.CapParityTable)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
