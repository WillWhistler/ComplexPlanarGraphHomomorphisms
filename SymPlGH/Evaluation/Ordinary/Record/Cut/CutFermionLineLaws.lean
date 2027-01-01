module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionLines

/-!
# The unit laws of the line gates at the cut, over the pairs

Lemmas 17.8 and 17.27.

On the fibre over the pairs at the cut, the exchange of the strand past a line carries each unit vector `x_{ipq}` at
`τ a` to `α_a x_{ipq}` at `a` (`fibreLinePass_passes`). With the module laws of the coupons Lemma 17.8 the line
exchange carries the left unit of its odd input past its input line to the left multiplication by `α_a x_{ipq}` on its
odd output, and the right unit through the exchange past its output line (`pass_head_comm`, `pass_tail_out`); the even
and the odd weight carry the left unit of their input `A` likewise, and the right unit unchanged (`tail_comm`). The
implementer of `α_a`, twisted by the signs of the line coordinate at `(a, τ a)`, turns `α_a x_{ipq}` into the
conjugated unit times the parity of the input line to the power `π_p + π_q` (`cutParPow_line`): the fields `hmExch`
(`cutF_unitExch`), `hmEvenField` (`cutF_unitEvenField`) and `hmOddField` (`cutF_unitOddField`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp sgn)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

namespace Ribbon

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
  (τ : LineLetter Lf.period → J₀ ≃ J₀)
  (hτ : ∀ (ℓ : LineLetter Lf.period) (b c : J₀),
    Fintype.card ((cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) b c) = if c = τ ℓ b then 1 else 0)
  (upar : Blk → Fin B → ZMod 2)

/-! ## The parity of the line and its emptiness -/

/-- **The parity operator of a line letter at `(a, b)` is the sign of its coordinate at `(a, τ a)`.** -/
theorem line_grading (ℓ : LineLetter Lf.period) (e : ZMod 2) (a b : J₀) :
    gradingOp (fun s : (cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a b =>
        e * (cutFermionFibre pd R Mv).pairPar _ a b s) =
      sgn (e * lineParF pd R Mv τ hτ ℓ a) • 1 := by
  by_cases hb : b = τ ℓ a
  · subst hb
    ext i j
    obtain rfl := (cutFibreF pd R Mv).line_eq (τ ℓ) (hτ ℓ) a i
    obtain rfl := (cutFibreF pd R Mv).line_eq (τ ℓ) (hτ ℓ) a j
    simp only [gradingOp, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rfl
  · have : IsEmpty ((cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a b) :=
      Fintype.card_eq_zero_iff.mp (by rw [hτ, ite_eq_right hb])
    exact Subsingleton.elim _ _

include hτ in
/-- **The line beside the empty word has no coordinate away from its permutation.** -/
theorem line_empty_isEmpty (ℓ : LineLetter Lf.period) (b c : J₀) (hc : c ≠ τ ℓ b) :
    IsEmpty ((cutFibreF pd R Mv).Idx (.tensor (.letter (cutL (.line ℓ.1 ℓ.2))) .empty) b c) := by
  refine ⟨fun k => ?_⟩
  have hE : IsEmpty (Σ m : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) b m ×
      (cutFibreF pd R Mv).Idx .empty m c) := ⟨fun ⟨m, t, e⟩ => by
    by_cases hm : m = c
    · subst hm
      exact hc ((cutFibreF pd R Mv).line_right (τ ℓ) (hτ ℓ) b m t)
    · have h0 := (cutFibreF pd R Mv).unit_dim m c
      rw [ite_eq_right hm] at h0
      exact (Fintype.card_eq_zero_iff.mp h0).false e⟩
  have h1 : (Pi.single k 1 : _ → ℂ) = (cutFibreF pd R Mv).J _ _ b c *ᵥ
      (((cutFibreF pd R Mv).J _ _ b c)ᴴ *ᵥ Pi.single k 1) := by
    rw [mulVec_mulVec, ((cutFibreF pd R Mv).j_unitary _ _ b c).2, one_mulVec]
  have h2 : (((cutFibreF pd R Mv).J (.letter (cutL (.line ℓ.1 ℓ.2))) .empty b c)ᴴ *ᵥ Pi.single k 1) = 0 :=
    funext fun p => hE.elim p
  rw [h2, mulVec_zero] at h1
  have h3 := congrFun h1 k
  simp only [Pi.single_eq_same, Pi.zero_apply] at h3
  exact one_ne_zero h3

/-! ## The implementers of the line gates -/

/-- The implementer of a line on the left of a gate at `(a, c)`: the line implementer at `a`, twisted by the sign of
the line coordinate at `(a, τ a)`. -/
abbrev lineImplL (ℓ : LineLetter Lf.period) (a : J₀) : UnitImpl Blk B :=
  (lineImplF pd R Mv x τ hτ upar ℓ a).twist upar (lineParF pd R Mv τ hτ ℓ a)

/-- The implementer of a line exchange on the right at `(a, c)`: the line implementer at `τ⁻¹ c`, twisted by the sign
of the line coordinate at `(a, τ a)`. -/
abbrev lineImplR (ℓ : LineLetter Lf.period) (a c : J₀) : UnitImpl Blk B :=
  (lineImplF pd R Mv x τ hτ upar ℓ ((τ ℓ).symm c)).twist upar (lineParF pd R Mv τ hτ ℓ a)

/-- The image of a unit under the neutral isomorphism of a line. -/
abbrev unitLinePass (ℓ : LineLetter Lf.period) (i : Blk) (p q : Fin B) (b : J₀) :
    (cutFibreF pd R Mv).Idx (.letter qStrandL) b b → ℂ :=
  (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) b (x i p q (τ ℓ b))

variable {x}
  (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
    ((cutFibreF pd R Mv).unitVec (unitF pd)) x)
  {Q : ∀ a : J₀, Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a)
    ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ℂ}
  (hC : NeutralChart pd R Mv x Q) (hL : LinePassesNeutral pd R Mv τ hτ Q)
  (hxpar : ∀ i p q a, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ x i p q a =
    sgn (upar i p + upar i q) • x i p q a)
  (hB : 0 < B)

include hx hC hL hxpar hB in
/-- **A left unit conjugated by the twisted line implementer is the multiplication by the image of the unit**, up
to the sign of the line. -/
theorem conj_unitL (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) (y : PLetter Lf.period)
    (hy : CutCarrier y) (i : Blk) (p q : Fin B) (a b : J₀) :
    unitConjF (lineImplL pd R Mv x τ hτ upar ℓ a) (cutUnitLF pd R Mv x) y i p q a b =
      sgn ((upar i p + upar i q) * lineParF pd R Mv τ hτ ℓ a) •
        (cutFibreF pd R Mv).leftMulMat (qActL pd y) (unitLinePass pd R Mv x τ hτ ℓ i p q a) b := by
  have e : (fun (j : Blk) (r s : Fin B) => cutUnitLF pd R Mv x y j r s a b) =
      fun j r s => (cutFibreF pd R Mv).leftMulMat (qActL pd y) (x j r s a) b :=
    funext fun j => funext fun r => funext fun s => vecUnitL_carrier hy j r s a b
  simp only [unitConjF]
  rw [e, UnitImpl.twist_conj, leftMulMat_conj,
    ← lineImplF_spec pd R Mv τ hτ upar hx hC hL hxpar hB ℓ (strandSwap_swapLaws pd R T Rf ℓ)]

include hx hC hL hxpar hB in
/-- **A right unit conjugated by the twisted right implementer is the multiplication by the image of the unit at
`τ⁻¹ c`**, up to the sign of the line at `(a, τ a)`. -/
theorem conj_unitR (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) (y : PLetter Lf.period)
    (hy : CutCarrier y) (i : Blk) (p q : Fin B) (a b c : J₀) (hb : b = (τ ℓ).symm c) :
    unitConjF (lineImplR pd R Mv x τ hτ upar ℓ a c) (cutUnitRF pd R Mv x) y i p q a b =
      sgn ((upar i p + upar i q) * lineParF pd R Mv τ hτ ℓ a) •
        (cutFibreF pd R Mv).rightMulMat (qActR pd y) (unitLinePass pd R Mv x τ hτ ℓ i p q b) a := by
  subst hb
  have e : (fun (j : Blk) (r s : Fin B) => cutUnitRF pd R Mv x y j r s a ((τ ℓ).symm c)) =
      fun j r s => (cutFibreF pd R Mv).rightMulMat (qActR pd y) (x j r s ((τ ℓ).symm c)) a :=
    funext fun j => funext fun r => funext fun s => vecUnitR_carrier hy j r s a _
  simp only [unitConjF]
  rw [e, UnitImpl.twist_conj, rightMulMat_conj,
    ← lineImplF_spec pd R Mv τ hτ upar hx hC hL hxpar hB ℓ (strandSwap_swapLaws pd R T Rf ℓ)]

/-- **The exchange of the strand past a line carries every unit vector to its image.** -/
theorem qPass_unit (ℓ : LineLetter Lf.period) (i : Blk)
    (p q : Fin B) (a m : J₀) (t : (cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a m → ℂ) :
    (cutFibreF pd R Mv).map (qPass pd (cutL (.line ℓ.1 ℓ.2))) a m *ᵥ
        ((cutFibreF pd R Mv).J (.letter (cutL (.line ℓ.1 ℓ.2))) (.letter qStrandL) a m *ᵥ
          relTensorVec m t (x i p q m)) =
      (cutFibreF pd R Mv).J (.letter qStrandL) (.letter (cutL (.line ℓ.1 ℓ.2))) a m *ᵥ
        relTensorVec a (unitLinePass pd R Mv x τ hτ ℓ i p q a) t := by
  rw [qPass_line]
  exact (cutFibreF pd R Mv).fibreLinePass_passes (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) (x i p q) a m t

/-! ## The laws -/

include hx hC hL hxpar hB in
/-- **The line exchange carries the units of its odd input to the conjugated units of its odd output** (the field
`hmExch`; Lemmas 17.8 and 17.27). -/
theorem cutF_unitExch (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.exch ℓ o)))) (i : Blk) (p q : Fin B) (a c : J₀) :
    cutShape T Rf (cutPlainF pd R Mv) (unitConjF (lineImplL pd R Mv x τ hτ upar ℓ a) (cutUnitLF pd R Mv x))
        (cutSigOut T Rf (.exch ℓ o)) 0 i p q a c * cutRoleF T Rf (cutPlainF pd R Mv) (.exch ℓ o) h a c =
      cutRoleF T Rf (cutPlainF pd R Mv) (.exch ℓ o) h a c *
        (cutParPow T Rf (cutPlainF pd R Mv) (cutFermionFibre pd R Mv).pairPar (upar i p + upar i q)
            (cutSigIn T Rf (.exch ℓ o)) a c *
          cutShape T Rf (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutSigIn T Rf (.exch ℓ o)) 1 i p q a c) ∧
    cutShape T Rf (cutPlainF pd R Mv) (unitConjF (lineImplR pd R Mv x τ hτ upar ℓ a c) (cutUnitRF pd R Mv x))
        (cutSigOut T Rf (.exch ℓ o)) 0 i p q a c * cutRoleF T Rf (cutPlainF pd R Mv) (.exch ℓ o) h a c =
      cutRoleF T Rf (cutPlainF pd R Mv) (.exch ℓ o) h a c *
        (cutParPow T Rf (cutPlainF pd R Mv) (cutFermionFibre pd R Mv).pairPar (upar i p + upar i q)
            (cutSigIn T Rf (.exch ℓ o)) a c *
          cutShape T Rf (cutPlainF pd R Mv) (cutUnitRF pd R Mv x) (cutSigIn T Rf (.exch ℓ o)) 1 i p q a c) := by
  set sg := sgn ((upar i p + upar i q) * lineParF pd R Mv τ hτ ℓ a)
  have hP : cutParPow T Rf (cutPlainF pd R Mv) (cutFermionFibre pd R Mv).pairPar (upar i p + upar i q)
      (cutSigIn T Rf (.exch ℓ o)) a c = sg • 1 :=
    shapeAt_zero_scalar _ _ _ _ _ _ (cutSigIn_exch T Rf ℓ o) _ a c fun b =>
      line_grading pd R Mv τ hτ ℓ (upar i p + upar i q) a b
  simp only [hP, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  constructor
  · have key := RegularFibre.pass_head_comm (cutFibreF pd R Mv) (someL (physLetterT T Rf)) (cutPlainF pd R Mv)
      (fun z a b => cutUnitLF pd R Mv x (someL (physLetterT T Rf) z) i p q a b)
      (fun z => qActL pd (someL (physLetterT T Rf) z)) (fun z => qPass pd (someL (physLetterT T Rf) z))
      (x i p q) (unitLinePass pd R Mv x τ hτ ℓ i p q)
      (fun z a b => (cutFibreF pd R Mv).leftMulMat (qActL pd (someL (physLetterT T Rf) z))
        (unitLinePass pd R Mv x τ hτ ℓ i p q a) b)
      (cutCoupon T Rf (.exch ℓ o) h) (cut_exch_passHead pd R T Rf (qActL pd) (qActL_odd pd) ℓ o h) _ _ _ _ _
      (cutSigIn_exch T Rf ℓ o) (cutSigOut_exch T Rf ℓ o) (qPass_unit pd R Mv τ hτ ℓ i p q)
      (fun a b => vecUnitL_carrier (cutCarrier_odd o) i p q a b) (fun _ _ => rfl) a c
    have hc := shapeAt_zero_congr (cutPlainF pd R Mv).fibre (someL (physLetterT T Rf))
      (fun z a' b => unitConjF (lineImplL pd R Mv x τ hτ upar ℓ a) (cutUnitLF pd R Mv x)
        (someL (physLetterT T Rf) z) i p q a' b)
      (fun z a' b => sg • (cutFibreF pd R Mv).leftMulMat (qActL pd (someL (physLetterT T Rf) z))
        (unitLinePass pd R Mv x τ hτ ℓ i p q a') b) _ _ _ (cutSigOut_exch T Rf ℓ o) a c
      fun b => Or.inr (conj_unitL pd R Mv τ hτ upar hx hC hL hxpar hB T Rf ℓ _ (cutCarrier_odd o) i p q a b)
    simp only [cutShape] at hc ⊢
    rw [hc, shapeAt_zero_smul _ _ _ _ _ _ (cutSigOut_exch T Rf ℓ o), Matrix.smul_mul]
    exact congrArg (sg • ·) key
  · have key := RegularFibre.pass_tail_out (cutFibreF pd R Mv) (someL (physLetterT T Rf)) (cutPlainF pd R Mv)
      (fun z => qActR pd (someL (physLetterT T Rf) z)) (fun z => qPass pd (someL (physLetterT T Rf) z))
      (x i p q) (unitLinePass pd R Mv x τ hτ ℓ i p q)
      (fun z a b => cutUnitRF pd R Mv x (someL (physLetterT T Rf) z) i p q a b)
      (fun z a b => (cutFibreF pd R Mv).rightMulMat (qActR pd (someL (physLetterT T Rf) z))
        (unitLinePass pd R Mv x τ hτ ℓ i p q b) a)
      (cutCoupon T Rf (.exch ℓ o) h) (cut_exch_passOut pd R T Rf (qActR pd) (qActR_odd pd) ℓ o h) _ _ _
      [(physRoles T Rf).letter (.line ℓ.1 ℓ.2)] (cutSigIn_exch T Rf ℓ o) (cutSigOut_exch T Rf ℓ o)
      (fun a b => vecUnitR_carrier (cutCarrier_odd o) i p q a b) (fun _ _ => rfl)
      (qPass_unit pd R Mv τ hτ ℓ i p q) a c
    rw [show [(physRoles T Rf).letter (.line ℓ.1 ℓ.2)].length = 1 from rfl] at key
    have hc := shapeAt_zero_congr (cutPlainF pd R Mv).fibre (someL (physLetterT T Rf))
      (fun z a' b => unitConjF (lineImplR pd R Mv x τ hτ upar ℓ a c) (cutUnitRF pd R Mv x)
        (someL (physLetterT T Rf) z) i p q a' b)
      (fun z a' b => sg • (cutFibreF pd R Mv).rightMulMat (qActR pd (someL (physLetterT T Rf) z))
        (unitLinePass pd R Mv x τ hτ ℓ i p q b) a') _ _ _ (cutSigOut_exch T Rf ℓ o) a c fun b => by
        by_cases hcb : c = τ ℓ b
        · refine Or.inr (conj_unitR pd R Mv τ hτ upar hx hC hL hxpar hB T Rf ℓ _ (cutCarrier_odd o) i p q a b c ?_)
          rw [hcb, Equiv.symm_apply_apply]
        · exact Or.inl (line_empty_isEmpty pd R Mv τ hτ ℓ b c hcb)
    simp only [cutShape] at hc ⊢
    rw [hc, shapeAt_zero_smul _ _ _ _ _ _ (cutSigOut_exch T Rf ℓ o), Matrix.smul_mul]
    exact congrArg (sg • ·) key

include hx hC hL hxpar hB in
/-- **The even weight carries the left units of its input `A` past its line to the conjugated units, and the right
units unchanged** (the field `hmEvenField`; Lemma 17.8). -/
theorem cutF_unitEvenField (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.evenField r)))) (i : Blk) (p q : Fin B) (a c : J₀) :
    cutShape T Rf (cutPlainF pd R Mv) (unitConjF (lineImplL pd R Mv x τ hτ upar (r, false) a) (cutUnitLF pd R Mv x))
        (cutSigOut T Rf (.evenField r)) 0 i p q a c * cutRoleF T Rf (cutPlainF pd R Mv) (.evenField r) h a c =
      cutRoleF T Rf (cutPlainF pd R Mv) (.evenField r) h a c *
        (cutParPow T Rf (cutPlainF pd R Mv) (cutFermionFibre pd R Mv).pairPar (upar i p + upar i q)
            (cutSigIn T Rf (.evenField r)) a c *
          cutShape T Rf (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutSigIn T Rf (.evenField r)) 1 i p q a c) ∧
    cutShape T Rf (cutPlainF pd R Mv) (unitConjF (UnitImpl.refl Blk B) (cutUnitRF pd R Mv x))
        (cutSigOut T Rf (.evenField r)) 0 i p q a c * cutRoleF T Rf (cutPlainF pd R Mv) (.evenField r) h a c =
      cutRoleF T Rf (cutPlainF pd R Mv) (.evenField r) h a c *
        cutShape T Rf (cutPlainF pd R Mv) (cutUnitRF pd R Mv x) (cutSigIn T Rf (.evenField r)) 1 i p q a c := by
  set sg := sgn ((upar i p + upar i q) * lineParF pd R Mv τ hτ (r, false) a)
  have hP : cutParPow T Rf (cutPlainF pd R Mv) (cutFermionFibre pd R Mv).pairPar (upar i p + upar i q)
      (cutSigIn T Rf (.evenField r)) a c = sg • 1 :=
    shapeAt_zero_scalar _ _ _ _ _ _ (cutSigIn_evenField T Rf r) _ a c fun b =>
      line_grading pd R Mv τ hτ (r, false) (upar i p + upar i q) a b
  simp only [hP, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, unitConjF_refl]
  constructor
  · have key := RegularFibre.pass_head_comm (cutFibreF pd R Mv) (someL (physLetterT T Rf)) (cutPlainF pd R Mv)
      (fun z a b => cutUnitLF pd R Mv x (someL (physLetterT T Rf) z) i p q a b)
      (fun z => qActL pd (someL (physLetterT T Rf) z)) (fun z => qPass pd (someL (physLetterT T Rf) z))
      (x i p q) (unitLinePass pd R Mv x τ hτ (r, false) i p q)
      (fun z a b => (cutFibreF pd R Mv).leftMulMat (qActL pd (someL (physLetterT T Rf) z))
        (unitLinePass pd R Mv x τ hτ (r, false) i p q a) b)
      (cutCoupon T Rf (.evenField r) h) (cut_evenField_passHead pd R T Rf (qActL pd) (qActL_even pd) r h)
      _ _ _ _ [] (cutSigIn_evenField T Rf r) (cutSigOut_evenField T Rf r)
      (qPass_unit pd R Mv τ hτ (r, false) i p q)
      (fun a b => vecUnitL_carrier cutCarrier_even i p q a b) (fun _ _ => rfl) a c
    have hc := shapeAt_zero_congr (cutPlainF pd R Mv).fibre (someL (physLetterT T Rf))
      (fun z a' b => unitConjF (lineImplL pd R Mv x τ hτ upar (r, false) a) (cutUnitLF pd R Mv x)
        (someL (physLetterT T Rf) z) i p q a' b)
      (fun z a' b => sg • (cutFibreF pd R Mv).leftMulMat (qActL pd (someL (physLetterT T Rf) z))
        (unitLinePass pd R Mv x τ hτ (r, false) i p q a') b) _ _ _ (cutSigOut_evenField T Rf r) a c
      fun b => Or.inr (conj_unitL pd R Mv τ hτ upar hx hC hL hxpar hB T Rf (r, false) _ cutCarrier_even i p q a b)
    simp only [cutShape] at hc ⊢
    rw [hc, shapeAt_zero_smul _ _ _ _ _ _ (cutSigOut_evenField T Rf r), Matrix.smul_mul]
    exact congrArg (sg • ·) key
  · exact RegularFibre.tail_comm (cutFibreF pd R Mv) (someL (physLetterT T Rf)) (cutPlainF pd R Mv) _
      (fun z => qActR pd (someL (physLetterT T Rf) z)) (x i p q) (cutCoupon T Rf (.evenField r) h)
      (cut_evenField_tail pd R T Rf (qActR pd) (qActR_even pd) r h) _ _ [(physRoles T Rf).letter (.line r false)] []
      (cutSigIn_evenField T Rf r) (cutSigOut_evenField T Rf r)
      (fun a b => vecUnitR_carrier cutCarrier_even i p q a b) (fun a b => vecUnitR_carrier cutCarrier_even i p q a b)
      a c

include hx hC hL hxpar hB in
/-- **The odd weight carries the left units of its input `A` past its line to the conjugated units of its odd output,
and the right units unchanged** (the field `hmOddField`; Lemma 17.8). -/
theorem cutF_unitOddField (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.oddField r o)))) (i : Blk) (p q : Fin B)
    (a c : J₀) :
    cutShape T Rf (cutPlainF pd R Mv) (unitConjF (lineImplL pd R Mv x τ hτ upar (r, !o) a) (cutUnitLF pd R Mv x))
        (cutSigOut T Rf (.oddField r o)) 0 i p q a c * cutRoleF T Rf (cutPlainF pd R Mv) (.oddField r o) h a c =
      cutRoleF T Rf (cutPlainF pd R Mv) (.oddField r o) h a c *
        (cutParPow T Rf (cutPlainF pd R Mv) (cutFermionFibre pd R Mv).pairPar (upar i p + upar i q)
            (cutSigIn T Rf (.oddField r o)) a c *
          cutShape T Rf (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutSigIn T Rf (.oddField r o)) 1 i p q a c) ∧
    cutShape T Rf (cutPlainF pd R Mv) (unitConjF (UnitImpl.refl Blk B) (cutUnitRF pd R Mv x))
        (cutSigOut T Rf (.oddField r o)) 0 i p q a c * cutRoleF T Rf (cutPlainF pd R Mv) (.oddField r o) h a c =
      cutRoleF T Rf (cutPlainF pd R Mv) (.oddField r o) h a c *
        cutShape T Rf (cutPlainF pd R Mv) (cutUnitRF pd R Mv x) (cutSigIn T Rf (.oddField r o)) 1 i p q a c := by
  set sg := sgn ((upar i p + upar i q) * lineParF pd R Mv τ hτ (r, !o) a)
  have hP : cutParPow T Rf (cutPlainF pd R Mv) (cutFermionFibre pd R Mv).pairPar (upar i p + upar i q)
      (cutSigIn T Rf (.oddField r o)) a c = sg • 1 :=
    shapeAt_zero_scalar _ _ _ _ _ _ (cutSigIn_oddField T Rf r o) _ a c fun b =>
      line_grading pd R Mv τ hτ (r, !o) (upar i p + upar i q) a b
  simp only [hP, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, unitConjF_refl]
  constructor
  · have key := RegularFibre.pass_head_comm (cutFibreF pd R Mv) (someL (physLetterT T Rf)) (cutPlainF pd R Mv)
      (fun z a b => cutUnitLF pd R Mv x (someL (physLetterT T Rf) z) i p q a b)
      (fun z => qActL pd (someL (physLetterT T Rf) z)) (fun z => qPass pd (someL (physLetterT T Rf) z))
      (x i p q) (unitLinePass pd R Mv x τ hτ (r, !o) i p q)
      (fun z a b => (cutFibreF pd R Mv).leftMulMat (qActL pd (someL (physLetterT T Rf) z))
        (unitLinePass pd R Mv x τ hτ (r, !o) i p q a) b)
      (cutCoupon T Rf (.oddField r o) h)
      (cut_oddField_passHead pd R T Rf (qActL pd) (qActL_even pd) (qActL_odd pd) r o h)
      _ _ _ _ [] (cutSigIn_oddField T Rf r o) (cutSigOut_oddField T Rf r o)
      (qPass_unit pd R Mv τ hτ (r, !o) i p q)
      (fun a b => vecUnitL_carrier cutCarrier_even i p q a b) (fun _ _ => rfl) a c
    have hc := shapeAt_zero_congr (cutPlainF pd R Mv).fibre (someL (physLetterT T Rf))
      (fun z a' b => unitConjF (lineImplL pd R Mv x τ hτ upar (r, !o) a) (cutUnitLF pd R Mv x)
        (someL (physLetterT T Rf) z) i p q a' b)
      (fun z a' b => sg • (cutFibreF pd R Mv).leftMulMat (qActL pd (someL (physLetterT T Rf) z))
        (unitLinePass pd R Mv x τ hτ (r, !o) i p q a') b) _ _ _ (cutSigOut_oddField T Rf r o) a c
      fun b => Or.inr (conj_unitL pd R Mv τ hτ upar hx hC hL hxpar hB T Rf (r, !o) _ (cutCarrier_odd o) i p q a b)
    simp only [cutShape] at hc ⊢
    rw [hc, shapeAt_zero_smul _ _ _ _ _ _ (cutSigOut_oddField T Rf r o), Matrix.smul_mul]
    exact congrArg (sg • ·) key
  · exact RegularFibre.tail_comm (cutFibreF pd R Mv) (someL (physLetterT T Rf)) (cutPlainF pd R Mv) _
      (fun z => qActR pd (someL (physLetterT T Rf) z)) (x i p q) (cutCoupon T Rf (.oddField r o) h)
      (cut_oddField_tail pd R T Rf (qActR pd) (qActR_even pd) (qActR_odd pd) r o h) _ _
      [(physRoles T Rf).letter (.line r (!o))] [] (cutSigIn_oddField T Rf r o) (cutSigOut_oddField T Rf r o)
      (fun a b => vecUnitR_carrier cutCarrier_even i p q a b)
      (fun a b => vecUnitR_carrier (cutCarrier_odd o) i p q a b) a c

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
