module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs
public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnitConds

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit laws of the coupon maps at the cut with odd matrix units

Lemmas 17.20 and 17.27 (matrix summands with a parity). The inputs at the cut
state the unit laws of the edge with the sign of the supertranspose and the power of the parity operator of its output
as a product of operators at one position, and those of the line endpoints and the line exchanges with the power of
the parity operator of the line before them. A line has one coordinate at a pair of labels joined by it and none
elsewhere, so the power of its parity operator is the sign of the parity of that coordinate (`cutLineParity`,
`cutParPow_line`); the operators at one position multiply (`shapeAt_mul`, `shapeAt_smul`), so the laws of the inputs
are the laws `CouponUnitLaws` with the parities of the matrix indices, of the letters and of the lines
(`cutCouponUnitLaws`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

section HeadScalar

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- **The operator at the head of a word of a family scalar on the head letter** is the scalar. -/
theorem shapeAt_head_smul_one
    (H : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)
    (x : Fin n) (u : List (Fin n)) (k : J₀ → ℂ) (hH : ∀ a b, H x a b = k a • 1) (a c : J₀) :
    shapeAt Φ σ H (x :: u) 0 a c = k a • 1 := by
  have e : relKron Φ (H x) (fun a b => (1 : Matrix (Φ.Idx (ofList σ u) a b) (Φ.Idx (ofList σ u) a b) ℂ)) a c =
      k a • 1 := by
    ext ⟨b, i, j⟩ ⟨b', i', j'⟩
    simp only [relKron, hH, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_apply, smul_eq_mul]
    by_cases hb : b = b'
    · subst hb
      simp only [Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Sigma.mk.injEq,
        heq_eq_eq, true_and]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hb, Matrix.one_apply_ne (fun h => hb (congrArg Sigma.fst h)),
        mul_zero]
  simp only [shapeAt]
  rw [e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (Φ.j_unitary _ _ a c).2]

end HeadScalar

section Coupon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

/-- **The parity of a line at a label**: the parity of its coordinate between the label and its image under the
line, zero when it has none. -/
def cutLineParity [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
    (ℓ : LineLetter Lf.period) (a : I.J₀) : ZMod 2 :=
  haveI := Classical.propDecidable (Nonempty (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a (I.lineR ℓ a)))
  if h : Nonempty (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a (I.lineR ℓ a)) then
    I.par _ a _ (Classical.choice h)
  else 0

/-- **The power of the parity operator of a line is the sign of its parity.** -/
theorem cutLine_gradingOp [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
    (ℓ : LineLetter Lf.period) (e : ZMod 2) (a b : I.J₀) :
    gradingOp (fun s : I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a b => e * I.par _ a b s) =
      sgn (e * cutLineParity I ℓ a) • 1 := by
  ext i j
  by_cases hb : b = I.lineR ℓ a
  · subst hb
    have hc := I.hlines ℓ a (I.lineR ℓ a)
    simp only [↓reduceIte] at hc
    have hs : Subsingleton (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a (I.lineR ℓ a)) :=
      Fintype.card_le_one_iff_subsingleton.mp hc.le
    have hn : Nonempty (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a (I.lineR ℓ a)) := ⟨i⟩
    obtain rfl : i = j := Subsingleton.elim i j
    have hch : Classical.choice hn = i := Subsingleton.elim _ _
    simp only [gradingOp, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      cutLineParity, hn, ↓reduceDIte, hch]
  · have hc := I.hlines ℓ a b
    simp only [hb, ↓reduceIte] at hc
    exact absurd (Fintype.card_pos_iff.mpr ⟨i⟩) (by omega)

/-- **The power of the parity operator of the head of a word starting with a line** is the sign of the parity of the
line at the left label. -/
theorem cutParPow_line [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) (e : ZMod 2)
    (u : List (Fin (physTables T R).letters)) (w : List (Fin (physTables T R).letters))
    (hw : w = (physRoles T R).letter (CompiledLetter.ofLine ℓ) :: u) (a c : I.J₀) :
    cutParPow T R I.Pp I.par e w a c = sgn (e * cutLineParity I ℓ a) • 1 := by
  subst hw
  exact shapeAt_head_smul_one I.Pp.fibre _ _ _ u (fun a => sgn (e * cutLineParity I ℓ a))
    (fun a b => cutLine_gradingOp I ℓ e a b) a c


/-- **The unit laws of the coupon maps at the cut with odd matrix units** (Lemmas 17.20 and 17.27, matrix summands
with a parity): the laws of the inputs at the cut are the laws `CouponUnitLaws` with the parities of the matrix
indices, of the letters and of the lines. -/
theorem cutCouponUnitLaws [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) :
    CouponUnitLaws T R (cutPalB I.toCutPalData) I.Pp (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R) I.mL I.mR I.impl
      I.upar (fun y => I.par (.letter y)) (cutLineParity I.toCutRecordCore) := by
  have hs2 : ∀ z : ZMod 2, sgn z * sgn z = 1 := SymPlGH.Algebra.Super.sgn_mul_self
  have hlen1 : ∀ (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
      (x : CompiledLetter Lf.period),
      cutSigOut T R k = [(physRoles T R).letter x] → 0 < (cutSigOut T R k).length := fun k x h => by
    rw [h]; simp
  have hlen2 : ∀ (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
      (x y : CompiledLetter Lf.period),
      cutSigIn T R k = [(physRoles T R).letter x, (physRoles T R).letter y] → 1 < (cutSigIn T R k).length :=
    fun k x y h => by rw [h]; simp
  refine ⟨fun h a c i p q => ⟨(I.hmCopy R h i p q a c).2.1, (I.hmCopy R h i p q a c).2.2⟩,
    fun b h a c i p q => I.hmSplit R b h i p q a c, fun b h a c i p q => I.hmCup R b h i p q a c,
    fun b h a c i p q => I.hmCap R b h i p q a c, fun b h a c i p q => ?_, fun b h a c => ?_,
    fun r h a c i p q => ?_, fun r b h a c i p q => ?_, fun r b h a c i p q => ?_,
    fun bw h a c i p q => I.hmBlock R bw h i p q a c, fun ℓ b h a c i p q => ?_⟩
  · -- the edge
    have hw : cutSigOut T R (.edge b) = [(physRoles T R).letter (.odd b)] := by
      show (physTables T R).signature.output _ = _
      rw [(physRoles T R).output_eq]; rfl
    obtain ⟨h1, h2⟩ := I.hmEdge R b h i p q a c
    constructor
    · rw [shapeAt_smul I.Pp.fibre _ _ _ _ 0 (hlen1 _ _ hw),
        ← shapeAt_mul I.Pp.fibre _
          (fun x a' b' => unitConjF (I.impl.edgeΨ b a c) I.mL (someL (physLetterT T R) x) i p q a' b')
          (fun x a' b' => gradingOp fun s =>
            (I.upar i p + I.upar i q) * I.par (.letter (someL (physLetterT T R) x)) a' b' s),
        Matrix.smul_mul]
      exact h1.symm
    · rw [shapeAt_smul I.Pp.fibre _ _ _ _ 0 (hlen1 _ _ hw),
        ← shapeAt_mul I.Pp.fibre _
          (fun x a' b' => unitConjF (I.impl.edgeΦ b a c) I.mR (someL (physLetterT T R) x) i p q a' b')
          (fun x a' b' => gradingOp fun s =>
            (I.upar i p + I.upar i q) * I.par (.letter (someL (physLetterT T R) x)) a' b' s),
        Matrix.smul_mul]
      exact h2.symm
  · -- the evenness of the edge
    have e : ∀ w : List (Fin (physTables T R).letters), cutParPow T R I.Pp I.par 1 w a c =
        shapeAt I.Pp.fibre (someL (physLetterT T R))
          (fun x a' b' => gradingOp (I.par (.letter (someL (physLetterT T R) x)) a' b')) w 0 a c := fun w => by
      simp only [cutParPow, one_mul]
    rw [← e, ← e]
    exact (I.toCutRecordCore.hmEdgeEven R b h a c).symm
  · -- an even field
    have hwo : cutSigOut T R (.evenField r) = [(physRoles T R).letter .even] := by
      show (physTables T R).signature.output _ = _
      rw [(physRoles T R).output_eq]; rfl
    have hwi : cutSigIn T R (.evenField r) =
        (physRoles T R).letter (CompiledLetter.ofLine (r, false)) :: [(physRoles T R).letter .even] := by
      show (physTables T R).signature.input _ = _
      rw [(physRoles T R).input_eq]; rfl
    obtain ⟨h1, h2⟩ := I.hmEvenField R r h i p q a c
    rw [cutParPow_line I.toCutRecordCore R (r, false) _ _ _ hwi a c, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul] at h1
    refine ⟨?_, h2⟩
    rw [shapeAt_smul I.Pp.fibre _ _ _ _ 0 (hlen1 _ _ hwo), Matrix.smul_mul]
    show _ • (cutShape T R I.Pp (unitConjF (I.impl.evenFieldL r a c) I.mL) (cutSigOut T R (.evenField r)) 0 i p q a c *
      cutRoleF T R I.Pp (.evenField r) h a c) = _
    rw [h1, smul_smul, mul_comm (cutLineParity _ _ _), hs2, one_smul]
  · -- an odd field
    have hwo : cutSigOut T R (.oddField r b) = [(physRoles T R).letter (.odd b)] := by
      show (physTables T R).signature.output _ = _
      rw [(physRoles T R).output_eq]; rfl
    have hwi : cutSigIn T R (.oddField r b) =
        (physRoles T R).letter (CompiledLetter.ofLine (r, !b)) :: [(physRoles T R).letter .even] := by
      show (physTables T R).signature.input _ = _
      rw [(physRoles T R).input_eq]; rfl
    obtain ⟨h1, h2⟩ := I.hmOddField R r b h i p q a c
    rw [cutParPow_line I.toCutRecordCore R (r, !b) _ _ _ hwi a c, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul] at h1
    refine ⟨?_, h2⟩
    rw [shapeAt_smul I.Pp.fibre _ _ _ _ 0 (hlen1 _ _ hwo), Matrix.smul_mul]
    show _ • (cutShape T R I.Pp (unitConjF (I.impl.oddFieldL r b a c) I.mL) (cutSigOut T R (.oddField r b)) 0 i p q
      a c *
      cutRoleF T R I.Pp (.oddField r b) h a c) = _
    rw [h1, smul_smul, mul_comm (cutLineParity _ _ _), hs2, one_smul]
  · -- an odd leaf
    have hwi : cutSigIn T R (.oddLeaf r b) =
        (physRoles T R).letter (CompiledLetter.ofLine (r, b)) :: [(physRoles T R).letter (.odd b)] := by
      show (physTables T R).signature.input _ = _
      rw [(physRoles T R).input_eq]; rfl
    have h1 := I.hmOddLeaf R r b h i p q a c
    rw [cutParPow_line I.toCutRecordCore R (r, b) _ _ _ hwi a c, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul] at h1
    rw [shapeAt_smul I.Pp.fibre _ _ _ _ 1 (hlen2 _ _ _ hwi), Matrix.mul_smul]
    show _ • (cutRoleF T R I.Pp (.oddLeaf r b) h a c *
      cutShape T R I.Pp (unitConjF (I.impl.oddLeaf r b a c) I.mL) (cutSigIn T R (.oddLeaf r b)) 1 i p q a c) = _
    rw [← h1, mul_comm (cutLineParity _ _ _)]
  · -- a line exchange
    have hwo : cutSigOut T R (.exch ℓ b) =
        [(physRoles T R).letter (.odd b), (physRoles T R).letter (CompiledLetter.ofLine ℓ)] := by
      show (physTables T R).signature.output _ = _
      rw [(physRoles T R).output_eq]; rfl
    have hwi : cutSigIn T R (.exch ℓ b) =
        (physRoles T R).letter (CompiledLetter.ofLine ℓ) :: [(physRoles T R).letter (.odd b)] := by
      show (physTables T R).signature.input _ = _
      rw [(physRoles T R).input_eq]; rfl
    have hlo : 0 < (cutSigOut T R (.exch ℓ b)).length := by rw [hwo]; simp
    obtain ⟨h1, h2⟩ := I.hmExch R ℓ b h i p q a c
    rw [cutParPow_line I.toCutRecordCore R ℓ _ _ _ hwi a c, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul] at h1 h2
    constructor
    · rw [shapeAt_smul I.Pp.fibre _ _ _ _ 0 hlo, Matrix.smul_mul]
      show _ • (cutShape T R I.Pp (unitConjF (I.impl.exchL ℓ b a c) I.mL) (cutSigOut T R (.exch ℓ b)) 0 i p q a c *
        cutRoleF T R I.Pp (.exch ℓ b) h a c) = _
      rw [h1, smul_smul, mul_comm (cutLineParity _ _ _), hs2, one_smul]
    · rw [shapeAt_smul I.Pp.fibre _ _ _ _ 0 hlo, Matrix.smul_mul]
      show _ • (cutShape T R I.Pp (unitConjF (I.impl.exchR ℓ b a c) I.mR) (cutSigOut T R (.exch ℓ b)) 0 i p q a c *
        cutRoleF T R I.Pp (.exch ℓ b) h a c) = _
      rw [h2, smul_smul, mul_comm (cutLineParity _ _ _), hs2, one_smul]

end Coupon

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
