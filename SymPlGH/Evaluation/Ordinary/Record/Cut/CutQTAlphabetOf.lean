module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTFrameInputsOf
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupSecCutA
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsSCutFrame
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The alphabet data of a T-frame of type Q at the cut from its slot frames

Lemma 17.27 (the blocks of type Q).

The alphabet data of a T-frame of type Q at the cut (`CutQTAlphabetData`) are the slot frames of the cut and their
sectors with the strand matrices of the split at the law paths (`CutQTSlotFrames`), the transitions `cutTrXL`, the
sectors `secV` of the read sectors (`CutQCupSecsAt.secV`), the first-strand sector `εACut` of `A` (`εSCut_even`,
`εACut_jinv`, `εSCut_ne`) and `i` read on the range of the embedding (`cutQTAlphabetDataOf`,
`cutQTAlphabetDataExist_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

section Over

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R)

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2
  Notation.BF Notation.HQ Notation.GG Notation.PΦ_2 Notation.HS Notation.PEx_2 Notation.PGr_2

variable {I hμ R G} (d : CutQSplitDataG I hμ R G)

open scoped Notation.CC Notation.QSQ Notation.QSA Notation.RdF Notation.FamR Notation.QBfG_2 Notation.IdxC

variable (rdS : ∀ y, Fin ((CC).sd ^ sOf PRo y) → Fin 2)
  (εCup : ∀ a' : Fin (physTables T R).letters, Config I.D → I.J₀ → LabVal I.D (1 + 2 * Lf.period) →
    LabVal I.D (1 + 2 * Lf.period) → SecW PRo [qDualLetter PRo a', a'] [])

open scoped Notation.M0C

/-- **The slot frames of the T-frame of type Q at the cut**: the slot frames `frL`, `frRL` with their sectors `secF`,
`secR` and the plain matrices `plainML`, at which the matrix parts of the split at the law paths of the atoms with
their readers on the sort letters are the strand matrices at the twists (`hphys`). -/
structure CutQTSlotFrames where
  frL : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → Fin I.D → Fin I.D →
    I.J₀ → Matrix (Fin (CC).k) (Fin (CC).k) R.L.K
  frRL : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → I.Gl → I.J₀ →
    Matrix (Fin (CC).k) (Fin (CC).k) R.L.K
  plainML : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → I.J₀ →
    Matrix (Fin (CC).sd) (Fin (CC).sd) R.L.K
  secF : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → Fin I.D → Fin I.D →
    I.J₀ → Fin (CC).k × Fin (CC).k → Fin 2
  secR : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → I.Gl → I.J₀ →
    Fin (CC).k × Fin (CC).k → Fin 2
  hphys : ∀ (G' : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G')) → Fin I.D) (a : RefAtom PSig)
    (p : Path I.J₀ ((PSig).input a.1)) (q : Path I.J₀ ((PSig).output a.1)) (τ : Fin 2),
    (∀ x, a.1 = Fin.natAdd (physTables T R).signature.coupons x → IsSortT PRo x) →
    fibreLawP I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p = some q →
      qM₀TableK ((CC).Q.W₀ (CC).crd) R.L.complexEmbedding ((CutQSplitData.split d).Sq G' t) a p q τ =
        if xFlagC PRo (physRoleOf T R) a.1 = none ∧ τ = 1 then 0 else
          atomMatAtP PRo (physRoleOf T R) I.tagTr I.lineR cutTrXL (CC).crd (twFrL (qCar PRo) secF τ frL)
            (twFrRL (qCar PRo) secR τ frRL) (fun _ _ _ => 0) plainML R.σ 0 t (p 0) a

/-- **The alphabet data of a T-frame of type Q at the cut from its slot frames**: the transitions `cutTrXL`, the
sectors of the read sectors, the first-strand sector `εACut` of `A` and `i` read on the range of the embedding. -/
def cutQTAlphabetDataOf (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I) (Rd : CutQCupSecsAt d)
    (F : CutQTSlotFrames d) : CutQTAlphabetData d Rd.rdS where
  nzK := inferInstance
  trXL := cutTrXL
  frL := F.frL
  frRL := F.frRL
  plainML := F.plainML
  secF := F.secF
  secR := F.secR
  secV := Rd.secV
  εA := CutGaugeQ.εACut (P := I.Pp) (LB := cutLB T R) (V := G.V) (famA := G.famA) PRo PσL (CC).crd
  hRI := hRI
  hsec := Rd.hsec
  hεj := fun m l v => CutGaugeQ.εACut_jinv (P := I.Pp) (LB := cutLB T R) (V := G.V) (famA := G.famA) PRo PσL
    (CC).crd m l v
  hrd0 := Rd.h0
  hrdX := Rd.hX
  hε := fun y l m c hy => CutGaugeQ.εSCut_ne (P := I.Pp) (LB := cutLB T R) (V := G.V) (famA := G.famA) PRo PσL
    (CC).crd y l m c hy
  hεA := fun m l u => CutGaugeQ.εSCut_even (P := I.Pp) (LB := cutLB T R) (V := G.V) (famA := G.famA) PRo PσL
    (CC).crd m l u
  hphys := F.hphys

end Over

section ExistS

/-- **The slot frames of T-frames of type Q exist at every split.** -/
def CutQTSlotFramesExist : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R) (d : CutQSplitDataG I hμ R G),
    Nonempty (CutQTSlotFrames d)

/-- **The alphabet data of T-frames of type Q exist** (`cutQTAlphabetDataOf`) from the slot frames. -/
theorem cutQTAlphabetDataExist_of (h : CutQTSlotFramesExist) : CutQTAlphabetDataExist := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ extra R hRI G d Rd _
  exact (h T I hμ R G d).map (cutQTAlphabetDataOf d hRI Rd)

end ExistS

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
