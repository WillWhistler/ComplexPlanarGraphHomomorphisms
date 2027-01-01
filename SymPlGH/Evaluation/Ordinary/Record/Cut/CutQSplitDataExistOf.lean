module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitDataR
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQDataAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGenFacts
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQCommLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQReaderComm
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTwistPorts
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTwistBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineTwists
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# Every gauge of type Q at the cut carries split data

Lemmas 17.26 and 17.27 (the blocks of type Q).

At a coherent matrix-unit gauge of type Q of the inputs at the cut (`CutQGauge`) on a record field covering the
assembly (`CutQEntries`), with the twists `s`, `φ` of the odd generator and the bit laws of the coupon maps at it
(`CutQTwists`, `CutQBitLaws`), the split data (`CutQSplitData`) are those of `cutQSplitDataOfR` at the odd generators
`cutQL`, `cutQR` of the generator `CutRecordInputs.qU`, which are the multiplications of the gauge (`cutQ_hHAL`,
`cutQ_hHAR`, `cutQ_hHX`, `cutQ_hHo`), the grading `cutQPar`, the unit vector `cutQUnitA` of `A` reading the bits of the
twists, and the unit laws of the bit laws. The involution and square laws of the left multiplications are
`cutQ_hlA2`, `cutQ_hlX2`. The reader projectors and the readers commute with the generators in the gauge
(`cutQ_hcommAt`, `cutQ_hrdG`) when the components of the controlled projectors commute with the letter operators and
the grading on the letters of type Q, which they do by the laws of the generator (`cutQReaderCommLaws`); with the port
laws of the roles with a twisted generator at every tuple of tags (`CutQTwistPortLaws`) every gauge carries split data
(`cutQSplitDataExist_of`).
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

section Gauge

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- `cutKXQ I` is nonzero. -/
instance cutKXQ_neZero : NeZero (cutKXQ I) := ⟨Nat.succ_ne_zero _⟩

/-- **The unit vector of `A` at the cut**: the unit of the strand at each label. -/
def cutQUnitA : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ :=
  I.Rg.unitVec (cutUnitG I.toCutPalData T R (cutRole_parity T R .root trivial) (cutSigIn_root T R)
    (cutSigOut_root T R))

set_option hygiene false in
local notation "QLAW" a:max => ((I.qU_laws hμ).1 R (cutRole_parity T R .copy trivial)
  (cutRole_parity T R .root trivial) (cutSigIn_copy T R) (cutSigOut_copy T R) (cutSigIn_root T R)
  (cutSigOut_root T R) a)

/-- **The left multiplication by the odd generator on `A` is an involution** (`cutOddL_sq`). -/
theorem cutQ_hlA2 (l m : I.J₀) :
    I.Rg.leftMulMat (cutMulG I.toCutPalData T R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R)
        (cutSigOut_copy T R)) (I.qU hμ l) m *
      I.Rg.leftMulMat (cutMulG I.toCutPalData T R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R)
        (cutSigOut_copy T R)) (I.qU hμ l) m = 1 :=
  cutOddL_sq I.toCutRecordCore R (cutRole_parity T R .copy trivial) (cutRole_parity T R .root trivial)
    (cutSigIn_copy T R) (cutSigOut_copy T R) (cutSigIn_root T R) (cutSigOut_root T R) (I.qU hμ)
    (fun a => (QLAW a).2.2.1) l m

/-- **The left multiplication by the odd generator on the typed `X` and its dual squares to the read projection**
(`CutRecordInputs.qU_sqL`). -/
theorem cutQ_hlX2 (b : Bool) (l m : I.J₀) :
    I.Rg.leftMulMat (cutActLXG I.toCutPalData T R b (cutRole_parity T R (.cup b) trivial)
        (cutRole_parity T R (.cap (!b)) trivial) (cutSigIn_cup T R b) (cutSigOut_cup T R b) (cutSigIn_cap_not T R b)
        (cutSigOut_cap T R (!b))) (I.qU hμ l) m *
      I.Rg.leftMulMat (cutActLXG I.toCutPalData T R b (cutRole_parity T R (.cup b) trivial)
        (cutRole_parity T R (.cap (!b)) trivial) (cutSigIn_cup T R b) (cutSigOut_cup T R b) (cutSigIn_cap_not T R b)
        (cutSigOut_cap T R (!b))) (I.qU hμ l) m = I.readProjL R (.odd b) l m :=
  I.qU_sqL hμ R (cutRole_parity T R .copy trivial) (cutRole_parity T R .root trivial) (cutSigIn_copy T R)
    (cutSigOut_copy T R) (cutSigIn_root T R) (cutSigOut_root T R) (fun o => cutRole_parity T R (.split o) trivial)
    (cutSigIn_split T R) (cutSigOut_split T R) (fun o => cutRole_parity T R (.cup o) trivial)
    (fun o => cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R) (cutSigOut_cup T R) (cutSigIn_cap_not T R)
    (fun o => cutSigOut_cap T R (!o)) b l m

/-- **The grading at the cut is the grading of the gauge off the identity**: one off the letters of type Q. -/
theorem cutQPar_notQ (y : PLetter Lf.period)
    (hy : ¬ CutGaugeQ.IsQY (ρ := physRoles T R) (σ' := physLetterT T R) y) (l m : I.J₀) :
    cutQPar I.toCutRecordCore y l m = 1 :=
  cutQPar_other I.toCutRecordCore y (not_mem_qCarrier R hy) l m

open scoped Notation.QL_QR Notation.PRo SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

/-- **The components of the controlled projectors commute with the odd generators and the grading on the letters of
type Q** at the cut: the scaled components with the letter operators `cutQL`, `cutQR` and the grading `cutQPar`, the
components with the letter operators. -/
def CutQReaderCommAt : Prop :=
  (∀ (k : CompiledLetter Lf.period), (k = .even ∨ k = .odd true ∨ k = .odd false) → ∀ (v : Fin I.D) l m,
    (∀ Q, codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
        cond Q (QR) (QL) (PL ((PRo).letter k)) () 0 0 l m =
      cond Q (QR) (QL) (PL ((PRo).letter k)) () 0 0 l m *
        codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v)) ∧
    codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
        cutQPar I.toCutRecordCore (PL ((PRo).letter k)) l m =
      cutQPar I.toCutRecordCore (PL ((PRo).letter k)) l m *
        codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v)) ∧
  ∀ (k : CompiledLetter Lf.period), (k = .even ∨ k = .odd true ∨ k = .odd false) → ∀ (v : Fin I.D) l m Q,
    codeCompOf I.C ⟨I.RQ ((PRo).letter k), (RQ_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
        cond Q (QR) (QL) (PL ((PRo).letter k)) () 0 0 l m =
      cond Q (QR) (QL) (PL ((PRo).letter k)) () 0 0 l m *
        codeCompOf I.C ⟨I.RQ ((PRo).letter k), (RQ_rRealB I.toCutPalData _).mem⟩ l m (I.e v)

/-- **On `A` the components of the controlled projectors commute with the odd generators and the grading**
(`cutRQlA_comm`, the components being the tags, `hRQA`, `h_rq_al`). -/
theorem cutQ_hQcA (v : Fin I.D) (l m : I.J₀) :
    ((∀ Q, codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter .even), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
        cond Q (QR) (QL) (PL ((PRo).letter .even)) () 0 0 l m =
      cond Q (QR) (QL) (PL ((PRo).letter .even)) () 0 0 l m *
        codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter .even), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v)) ∧
    codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter .even), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
        cutQPar I.toCutRecordCore (PL ((PRo).letter .even)) l m =
      cutQPar I.toCutRecordCore (PL ((PRo).letter .even)) l m *
        codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter .even), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v)) ∧
    ∀ Q, codeCompOf I.C ⟨I.RQ ((PRo).letter .even), (RQ_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
        cond Q (QR) (QL) (PL ((PRo).letter .even)) () 0 0 l m =
      cond Q (QR) (QL) (PL ((PRo).letter .even)) () 0 0 l m *
        codeCompOf I.C ⟨I.RQ ((PRo).letter .even), (RQ_rRealB I.toCutPalData _).mem⟩ l m (I.e v) := by
  obtain ⟨h1, h2, h3⟩ := cutRQlA_comm I.toCutRecordCore R (cutRole_parity T R .copy trivial)
    (cutRole_parity T R .root trivial) (cutSigIn_copy T R) (cutSigOut_copy T R) (cutSigIn_root T R)
    (cutSigOut_root T R) (I.qU hμ) (fun a w hw => (QLAW a).2.1 w hw)
    (fun a => (QLAW a).2.2.2.2.1) v l m
  have eL : cond false (QR) (QL) (PL ((PRo).letter .even)) () 0 0 l m =
      cutOddL I.toCutRecordCore R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R) (cutSigOut_copy T R)
        (I.qU hμ) l m := cutQ_hHAL I hμ R l m
  have eR : cond true (QR) (QL) (PL ((PRo).letter .even)) () 0 0 l m =
      cutOddR I.toCutRecordCore R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R) (cutSigOut_copy T R)
        (I.qU hμ) l m := cutQ_hHAR I hμ R l m
  have eP : cutQPar I.toCutRecordCore (PL ((PRo).letter .even)) l m =
      gradingOp (I.par (.letter (cutL .even)) l m) := cutQPar_A I.toCutRecordCore l m
  have eQ : codeCompOf I.C ⟨I.RQ ((PRo).letter .even), (RQ_rRealB I.toCutPalData _).mem⟩ l m (I.e v) =
      codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter .even), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) :=
    (I.hRQA v l m).trans (I.toCutRecordCore.h_rq_al v l m).symm
  have hQ : ∀ Q, codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter .even), (RQl_rRealB I.toCutPalData _).mem⟩ l m
        (I.e v) * cond Q (QR) (QL) (PL ((PRo).letter .even)) () 0 0 l m =
      cond Q (QR) (QL) (PL ((PRo).letter .even)) () 0 0 l m *
        codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter .even), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) := by
    intro Q
    cases Q
    · rw [eL]
      exact h1
    · rw [eR]
      exact h2
  refine ⟨⟨hQ, ?_⟩, fun Q => ?_⟩
  · rw [eP]
    exact h3
  · rw [eQ]
    exact hQ Q

/-- **On the typed `X` and its dual the components of the controlled projectors commute with the odd generators and
the grading** (the laws of the generator, `cutRQlX_comm`). -/
theorem cutQ_hQcX (o : Bool) (v : Fin I.D) (l m : I.J₀) :
    ((∀ Q, codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter (.odd o)), (RQl_rRealB I.toCutPalData _).mem⟩ l m
          (I.e v) * cond Q (QR) (QL) (PL ((PRo).letter (.odd o))) () 0 0 l m =
      cond Q (QR) (QL) (PL ((PRo).letter (.odd o))) () 0 0 l m *
        codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter (.odd o)), (RQl_rRealB I.toCutPalData _).mem⟩ l m
          (I.e v)) ∧
    codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter (.odd o)), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
        cutQPar I.toCutRecordCore (PL ((PRo).letter (.odd o))) l m =
      cutQPar I.toCutRecordCore (PL ((PRo).letter (.odd o))) l m *
        codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter (.odd o)), (RQl_rRealB I.toCutPalData _).mem⟩ l m
          (I.e v)) ∧
    ∀ Q, codeCompOf I.C ⟨I.RQ ((PRo).letter (.odd o)), (RQ_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
        cond Q (QR) (QL) (PL ((PRo).letter (.odd o))) () 0 0 l m =
      cond Q (QR) (QL) (PL ((PRo).letter (.odd o))) () 0 0 l m *
        codeCompOf I.C ⟨I.RQ ((PRo).letter (.odd o)), (RQ_rRealB I.toCutPalData _).mem⟩ l m (I.e v) := by
  have hX := fun a b w => (QLAW a).2.2.2.2.2.2 o (cutRole_parity T R (.split o) trivial)
    (cutSigIn_split T R o) (cutSigOut_split T R o) (cutRole_parity T R (.cup o) trivial)
    (cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R o) (cutSigOut_cup T R o) (cutSigIn_cap_not T R o)
    (cutSigOut_cap T R (!o)) b w
  obtain ⟨h1, h2, h3⟩ := cutRQlX_comm I.toCutRecordCore R (I.qU hμ) o (cutRole_parity T R (.cup o) trivial)
    (cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R o) (cutSigOut_cup T R o) (cutSigIn_cap_not T R o)
    (cutSigOut_cap T R (!o)) (cutRole_parity T R (.split o) trivial) (cutSigIn_split T R o)
    (cutSigOut_split T R o) (fun w a b => ⟨(hX a b w).1, (hX b a w).2.1, (hX a b w).2.2⟩) v l m
  have eL : cond false (QR) (QL) (PL ((PRo).letter (.odd o))) () 0 0 l m =
      I.Rg.leftMulMat (cutActLXG I.toCutPalData T R o (cutRole_parity T R (.cup o) trivial)
        (cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R o) (cutSigOut_cup T R o)
        (cutSigIn_cap_not T R o) (cutSigOut_cap T R (!o))) (I.qU hμ l) m := (cutQ_hHX I hμ R o l m).1
  have eR : cond true (QR) (QL) (PL ((PRo).letter (.odd o))) () 0 0 l m =
      I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o (cutRole_parity T R (.split o) trivial)
        (cutSigIn_split T R o) (cutSigOut_split T R o)) (I.qU hμ m) l := (cutQ_hHX I hμ R o l m).2
  have eP : cutQPar I.toCutRecordCore (PL ((PRo).letter (.odd o))) l m =
      gradingOp (I.par (.letter (cutL (.odd o))) l m) := cutQPar_X I.toCutRecordCore o l m
  refine ⟨⟨fun Q => ?_, ?_⟩, fun Q => ?_⟩
  · cases Q
    · rw [eL]
      exact h1
    · rw [eR]
      exact h2
  · rw [eP]
    exact h3
  · cases Q
    · rw [eL]
      exact (hX l m v).1
    · rw [eR]
      exact (hX m l v).2.1

/-- **The components of the controlled projectors commute with the odd generators on the letters of type Q**
(`CutQReaderCommAt`): on `A` by `cutQ_hQcA`, on the typed `X` and its dual by `cutQ_hQcX`. -/
theorem cutQReaderCommAt_of : CutQReaderCommAt I hμ R := by
  refine ⟨fun k hk v l m => ?_, fun k hk v l m Q => ?_⟩
  · rcases hk with rfl | rfl | rfl
    · exact (cutQ_hQcA I hμ R v l m).1
    · exact (cutQ_hQcX I hμ R true v l m).1
    · exact (cutQ_hQcX I hμ R false v l m).1
  · rcases hk with rfl | rfl | rfl
    · exact (cutQ_hQcA I hμ R v l m).2 Q
    · exact (cutQ_hQcX I hμ R true v l m).2 Q
    · exact (cutQ_hQcX I hμ R false v l m).2 Q

open scoped Notation.HQ Notation.PσL Notation.PSig_2 Notation.HS

set_option hygiene false in
local notation "PΦ" => (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg G.V (HQ).unitary)))

set_option hygiene false in
local notation "PC" => (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg G.V (HQ).unitary) I.C)

set_option hygiene false in
local notation "PKs" =>
  (physKindG T R (cutPalB I.toCutPalData) PΦ PC (cutOpsB I.toCutPalData) I.toCutPalData.RQl
    (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) I.hO.gauge)

open Classical in
/-- **The port laws of the roles with a twisted generator at every tuple of tags at a gauge** (Section 17):
at the summed sectors `qSecQ + qSecA`, the generator `cutQrS` carrying the sign and the bits `cutQUC` of the twists
`s`, `φ` read at the unit vector `cutQUnitA`. -/
def CutQTwistPortLawsAt (G : CutQGauge I hμ R)
    (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
    (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ) : Prop :=
  ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (b d : I.J₀) (c : Fin (physTables T R).signature.coupons)
    (r : TagRefs), ¬ PlainBitRole (physRoleOf T R c) →
    ∀ rl ∈ roleRels PRo (cutQUC I R (cutQUnitA I R) s φ (Fin.castAdd _ c) (refConfig (List.ofFn t, List.ofFn t) r) b d)
      (physRoleOf T R c),
      KHolds ((HQ).qCoordsQ PRo PσL (cutQ_hlA2 I hμ R) (cutQ_hlX2 I hμ R) HS)
        (fun x t => (HQ).qSecQ PRo PσL (cutQ_hlA2 I hμ R) (cutQ_hlX2 I hμ R) HS x t +
          (HQ).qSecA PRo PσL (cutQ_hlA2 I hμ R) (cutQ_hlX2 I hμ R) HS x t) (cutQrS R)
        (liveFam (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL) (inp := fun a : RefAtom PSig => (PSig).input a.1)
          (out := fun a => (PSig).output a.1)
          (kronFam PΦ PL (inp := fun a : RefAtom PSig => (PSig).input a.1)
            (out := fun a : RefAtom PSig => (PSig).output a.1)
            (fun a => (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) I.e t ((PKs a).idx))))
          (Fin.castAdd _ c, r) b d) rl

/-- **The split data at a gauge of type Q at the cut** (`cutQSplitDataOfR` at the odd generators `cutQL`, `cutQR`, the
grading `cutQPar` and the unit vector `cutQUnitA`), from the entries of the field (`hE`), the bit laws (`hBL`), the
commutation of the components of the controlled projectors (`hQC`) and the port laws of the twisted roles (`htw`). -/
def cutQSplitDataAt (G : CutQGauge I hμ R) (hE : CutQEntries I R G.V)
    (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
    (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ) (hBL : CutQBitLaws I hμ s φ)
    (hQC : CutQReaderCommAt I hμ R) (htw : CutQTwistPortLawsAt I hμ R G s φ) :
    CutQSplitData I.toCutRecordCore R G.gauge.toCutGaugeQ I.C (cutOpsB I.toCutPalData) I.hO I.toCutPalData.RQl
      (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) (rReal_zero_cutPalB I.toCutPalData) I.e :=
  cutQSplitDataOfR I R (cutQUnitA I R) s φ G.gauge hμ (cutQ_hlA2 I hμ R) (cutQ_hlX2 I hμ R) hE.hVK hE.hJK hE.hUK
    hE.hGK hE.hQK hE.hSK hE.hIK (QL) (QR) (cutQ_hHAL I hμ R) (cutQ_hHAR I hμ R) (cutQ_hHX I hμ R)
    (cutQ_hHo I hμ R) (fun _ _ => rfl) (fun _ _ _ => rfl) (cutQPar I.toCutRecordCore)
    (cutQPar_A I.toCutRecordCore) (cutQPar_X I.toCutRecordCore) (cutQPar_notQ I R)
    hBL.root hBL.counit hBL.copy hBL.split hBL.cup hBL.cap
    (fun z t' => cutQ_hcommAt I.toCutRecordCore R (HQ) (QL) (QR) (cutQPar I.toCutRecordCore) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (cutQPar_A I.toCutRecordCore) (cutQPar_X I.toCutRecordCore) (cutQ_hHo I hμ R)
      (cutQPar_notQ I R) hQC.1 z t')
    (fun z x r b d Q => cutQ_hrdG I.toCutRecordCore R (HQ) (QL) (QR) (cutQ_hHo I hμ R) hQC.2 _ z x r b d Q)
    htw

set_option hygiene false in
local notation "QLs" => (fun ℓ => oddGenL (· ∈ qCarrier) (qActL I.toCutPalData)
  (twistL (qActL I.toCutPalData) (I.qU hμ) (s ℓ)))

set_option hygiene false in
local notation "QRs" => (fun ℓ => oddGenR (· ∈ qCarrier) (qActR I.toCutPalData)
  (twistL (qActL I.toCutPalData) (I.qU hμ) (s ℓ)))

set_option hygiene false in
local notation "QLE" => (fun o => oddGenL (· ∈ qCarrier) (qActL I.toCutPalData)
  (twistL (qActL I.toCutPalData) (I.qU hμ) (φ o false)))

set_option hygiene false in
local notation "QRE" => (fun o => oddGenR (· ∈ qCarrier) (qActR I.toCutPalData)
  (twistR (qActR I.toCutPalData) (I.qU hμ) (φ o true)))

/-- **The port laws of the roles with a twisted generator hold at a gauge** (Section 17): the twist
relations of the roles come from the block identities of the twists on the components of the controlled projectors
(`cutQ_htwG_of_blocks`): of the line twists `s`, central even involutions of the unit grade (`lineTwist_laws`), on `A`
and at the ports of the odd letters (`genBlk_A`, `genBlk_XL`, `genBlk_XR`, `genBlk_XRin`), and of the edge twists `φ`
(`CutQEdgeTwistLaws`) at the output of the edges (`genBlk_EL`, `genBlk_ER`), with the bits of `cutQUC` at the unit
vector `cutQUnitA`; the bit law of the edge holds with the grading of the carriers (`bitLawEdge_congr`). -/
theorem cutQTwistPortLawsAt_of (G : CutQGauge I hμ R)
    (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
    (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ) (hTw : CutQTwists I hμ s φ)
    (hBL : CutQBitLaws I hμ s φ) : CutQTwistPortLawsAt I hμ R G s φ := by
  intro kt t b d c r hp
  have hc := cutRole_parity T R .copy trivial
  have hr := cutRole_parity T R .root trivial
  have hw₁ := cutSigIn_copy T R
  have hw₂ := cutSigOut_copy T R
  have hv₀ := cutSigIn_root T R
  have hv₁ := cutSigOut_root T R
  have hU := I.qU_laws hμ
  have hu := hU.1 R hc hr hw₁ hw₂ hv₀ hv₁
  have hsL := fun ℓ => I.toCutRecordCore.lineTwist_laws R hc hr hw₁ hw₂ hv₀ hv₁ (I.qU hμ) hU ℓ (s ℓ)
    (hTw.2.2.2.1 ℓ)
  have hφL := hTw.2.2.2.2.2.2 R hc hr hw₁ hw₂ hv₀ hv₁
  -- the gauge facts on `A`
  have hV : ∀ l m, (G.V (cutL .even) l m)ᴴ * G.V (cutL .even) l m = 1 := fun l m => ((HQ).unitary _ l m).1
  have blkA := fun (ℓ : LineLetter Lf.period) (v : Fin I.D) (b d : I.J₀) =>
    genBlk_A I.toCutRecordCore R hc hr hw₁ hw₂ hv₀ hv₁ (I.qU hμ) (fun l m => G.V (cutL .even) l m) G.famA G.multA
      G.rowA G.colA hV (HQ).diag_a (HQ).injA (HQ).rowsA (HQ).colsA (HQ).leftA (HQ).rightA (HQ).leftQA (HQ).parA
      (fun a => (hu a).2.2.2.2.1) (fun a => (hu a).2.2.1) (fun a w hw => (hu a).2.1 w hw) (s ℓ)
      (fun a => (hsL ℓ a).1) (fun a => (hsL ℓ a).2.1) (fun a => (hsL ℓ a).2.2) (fun a => hTw.2.1 ℓ a) v b d
  have blkXL := fun (ℓ : LineLetter Lf.period) (o : Bool) (v : Fin I.D) (b d : I.J₀) =>
    genBlk_XL I.toCutRecordCore R hc hr hw₁ hw₂ hv₀ hv₁ (I.qU hμ) (fun l m => G.V (cutL .even) l m) G.famA G.multA
      G.rowA G.colA hV (HQ).diag_a (HQ).injA (HQ).rowsA (HQ).colsA (HQ).leftA (HQ).rightA (HQ).leftQA (HQ).parA
      (fun a => (hu a).2.2.2.2.1) (fun a => (hu a).2.2.1) hU (s ℓ)
      (fun a => (hsL ℓ a).1) (fun a => (hsL ℓ a).2.1) (fun a => (hsL ℓ a).2.2) (fun a => hTw.2.1 ℓ a) o v b d
  have blkXR := fun (ℓ : LineLetter Lf.period) (o : Bool) (v : Fin I.D) (a c : I.J₀) =>
    genBlk_XR I.toCutRecordCore R hc hr hw₁ hw₂ hv₀ hv₁ (I.qU hμ) (fun l m => G.V (cutL .even) l m) G.famA G.multA
      G.rowA G.colA hV (HQ).diag_a (HQ).injA (HQ).rowsA (HQ).colsA (HQ).leftA (HQ).rightA (HQ).leftQA (HQ).parA
      (fun a => (hu a).2.2.2.2.1) (fun a => (hu a).2.2.1) hU (s ℓ)
      (fun a => (hsL ℓ a).1) (fun a => (hsL ℓ a).2.1) (fun a => (hsL ℓ a).2.2) (fun a => hTw.2.1 ℓ a) o v a c
  have blkXRin := fun (ℓ : LineLetter Lf.period) (o : Bool) (v : Fin I.D) (a c : I.J₀) =>
    genBlk_XRin I.toCutRecordCore R hc hr hw₁ hw₂ hv₀ hv₁ (I.qU hμ) (fun l m => G.V (cutL .even) l m) G.famA
      G.multA G.rowA G.colA hV (HQ).diag_a (HQ).injA (HQ).rowsA (HQ).colsA (HQ).leftA (HQ).rightA (HQ).leftQA
      (HQ).parA (fun a => (hu a).2.2.2.2.1) (fun a => (hu a).2.2.1) hU (s ℓ)
      (fun a => (hsL ℓ a).1) (fun a => (hsL ℓ a).2.1) (fun a => (hsL ℓ a).2.2) (fun a => hTw.2.1 ℓ a) o v a c
  have blkEL := fun (o : Bool) (v : Fin I.D) (b d : I.J₀) =>
    genBlk_EL I.toCutRecordCore R hc hr hw₁ hw₂ hv₀ hv₁ (I.qU hμ) (fun l m => G.V (cutL .even) l m) G.famA G.multA
      G.rowA G.colA hV (HQ).diag_a (HQ).injA (HQ).rowsA (HQ).colsA (HQ).leftA (HQ).rightA (HQ).leftQA (HQ).parA
      (fun a => (hu a).2.2.2.2.1) (fun a => (hu a).2.2.1) hU (φ o false)
      (fun a => (hφL o false a).2.1) (fun a => (hφL o false a).2.2.1) (fun a => (hφL o false a).1)
      (fun a => (hφL o false a).2.2.2) o v b d
  have blkER := fun (o : Bool) (v : Fin I.D) (a c : I.J₀) =>
    genBlk_ER I.toCutRecordCore R hc hr hw₁ hw₂ hv₀ hv₁ (I.qU hμ) (fun l m => G.V (cutL .even) l m) G.famA G.multA
      G.rowA G.colA hV (HQ).diag_a (HQ).injA (HQ).rowsA (HQ).colsA (HQ).leftA (HQ).rightA (HQ).leftQA (HQ).parA
      (fun a => (hu a).2.2.2.2.1) (fun a => (hu a).2.2.1) (fun a w hw => (hu a).2.1 w hw) hU (φ o true)
      (fun a => (hφL o true a).2.1) (fun a => (hφL o true a).2.2.1) (fun a => (hφL o true a).1)
      (fun a => (hφL o true a).2.2.2) o v a c
  have hLG := cutQ_hLG I.toCutRecordCore R G.gauge (cutQ_hlA2 I hμ R) (cutQ_hlX2 I hμ R) (QL) (QR)
    (cutQ_hHAL I hμ R) (cutQ_hHAR I hμ R) (cutQ_hHX I hμ R) (cutQ_hHo I hμ R) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (cutQPar I.toCutRecordCore) (cutQPar_A I.toCutRecordCore) (cutQPar_X I.toCutRecordCore) (cutQPar_notQ I R)
    (cutQrS R) (cutQrS_A R) (cutQrS_X R)
  have hED : BitLawEdge T I.Pp (QL) (QR) (QLE) (QRE) (fun y _ _ _ a b => cutQPar I.toCutRecordCore y a b) :=
    bitLawEdge_congr I.toCutRecordCore (QL) (QR) (QLE) (QRE)
    (fun y _ _ _ a b => cutGradingQ I y a b) (fun y _ _ _ a b => cutQPar I.toCutRecordCore y a b)
    (fun o a b => (cutQPar_X I.toCutRecordCore o a b).symm) hBL.edge
  exact cutQ_htwG_of_blocks I.toCutRecordCore R G.gauge I.C (cutOpsB I.toCutPalData) I.hO I.toCutPalData.RQl
    (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) (rReal_zero_cutPalB I.toCutPalData) I.e (QL) (QR)
    (cutQΓc I.toCutRecordCore R G.V (HQ) (cutQPar I.toCutRecordCore)) (cutQPt I.toCutRecordCore R (HQ))
    (fun z => (cutQFibLaws_of I R (HQ) hμ).hPj z)
    (fun z t' => cutQ_hcommAt I.toCutRecordCore R (HQ) (QL) (QR) (cutQPar I.toCutRecordCore) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (cutQPar_A I.toCutRecordCore) (cutQPar_X I.toCutRecordCore) (cutQ_hHo I hμ R)
      (cutQPar_notQ I R) (cutQReaderCommAt_of I hμ R).1 z t')
    hLG (QLs) (QRs) (QLE) (QRE) (fun y _ _ _ a b => cutQPar I.toCutRecordCore y a b)
    hBL.evenField hBL.oddField hBL.oddLeaf hBL.exch hBL.block hED
    (fun x => (cutQ_gaugePar I.toCutRecordCore R G.V (HQ) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (cutQPar I.toCutRecordCore) (cutQPar_A I.toCutRecordCore) (cutQPar_X I.toCutRecordCore) (cutQPar_notQ I R)
      x).symm)
    (cutQUnitA I R) s φ (cutQUC I R (cutQUnitA I R) s φ) (fun c τ b d => by simp only [cutQUC, Fin.addCases_left])
    blkA blkXL blkXR blkXRin blkEL blkER t b d c r hp

end Gauge

section Exist

/-- **The port laws of the roles with a twisted generator hold at every gauge of type Q at the cut**
(`CutQTwistPortLawsAt`), on a record field covering the assembly, from the twists and the bit laws. -/
def CutQTwistPortLaws : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R), CutQEntries I R G.V →
    ∀ (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
      (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ),
      CutQTwists I hμ s φ → CutQBitLaws I hμ s φ → CutQTwistPortLawsAt I hμ R G s φ

/-- **Every gauge of type Q at the cut carries split data** (`cutQSplitDataAt`) when the twisted roles have their port
laws (`htw`). -/
theorem cutQSplitDataExist_of (htw : CutQTwistPortLaws) : CutQSplitDataExist := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ extra R G hE s φ hTw hBL
  exact ⟨cutQSplitDataAt I hμ R G hE s φ hBL (cutQReaderCommAt_of I hμ R) (htw T I hμ R G hE s φ hTw hBL)⟩

/-- **The data of type Q exist** (`cutQDataExists_of_split`) from the port laws of the twisted roles and the tables
over the splits. -/
theorem cutQDataExists_of (htw : CutQTwistPortLaws) (hTb : CutQTablesOverSplit) : CutQDataExists :=
  cutQDataExists_of_split (cutQSplitDataExist_of htw) hTb

/-- **The port laws of the roles with a twisted generator hold at every gauge of type Q at the cut**
(`cutQTwistPortLawsAt_of`). -/
theorem cut_q_twist_port_laws : CutQTwistPortLaws :=
  fun _ I hμ _ R G _ s φ hTw hBL => cutQTwistPortLawsAt_of I hμ R G s φ hTw hBL

/-- **The data of type Q exist** from the tables over the splits (`cutQDataExists_of`, `cut_q_twist_port_laws`). -/
theorem cutQDataExists_of_tables (hTb : CutQTablesOverSplit) : CutQDataExists :=
  cutQDataExists_of cut_q_twist_port_laws hTb

end Exist

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
