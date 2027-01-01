module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitDataOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQParLawsOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQRootLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLiveOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineBits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The split data at the type-Q cut from a gauge with the right multiplication

Lemmas 17.26 and 17.27 (the blocks of type Q).

At a coherent matrix-unit gauge of type Q at the cut with the right multiplication by the generator on `A`
(`CutGaugeQR`), the split data are fixed by the letter operators `qL`, `qR` of the odd generators: the generators in
the gauge (`CutGaugeQ.gaugeGens`), the parities `cutQΓ`, `cutQΓc`, `cutQγ`, `cutQgl` of the gauge for a grading `Hp`
equal to the gradings of the gauge on the letters of type Q and one elsewhere, the projectors of the tags `cutQPt`, the
generator `cutQrS` carrying the sign (right on `A` and on the dual of the typed `X`, left elsewhere), and the bits
`cutQUC` of the twists of the roles at a configuration (`CutRecordCore.roleUBits`) with the bits of the atoms
`CutRecordCore.cutQUEt`. The port laws follow from the unit laws of the plain roles, the commutation with the reader
projectors and the readers (`hcomm`, `hrdG`) and the port laws of the roles with a twisted generator at every tuple of
tags (`htwG`); the totals from `cutQParLaws_of`; the port laws of the root and the blocks from `cutQ_hXTroot`,
`cutQ_hXTblk`; the vanishing off the live tuples from `cutQ_hlive` (`cutQSplitDataOfR`).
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

section SplitDataR

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

/-- **The generator carrying the sign of the sector at the cut**: the right one on `A` and on the dual of the typed
`X`, the left one elsewhere. -/
def cutQrS {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : Fin (physTables T R).letters) :
    Bool :=
  decide (x = (physRoles T R).letter .even) || qRS (physRoles T R) x

/-- The split side flag of the strand letter is `true`. -/
theorem cutQrS_A {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) :
    cutQrS R ((physRoles T R).letter .even) = true := by
  simp [cutQrS]

/-- The split side flag of an odd letter is its orientation. -/
theorem cutQrS_X {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (b : Bool) :
    cutQrS R ((physRoles T R).letter (.odd b)) = b := by
  simp only [cutQrS, decide_eq_false (letter_odd_ne_even (physRoles T R) b), Bool.false_or]
  exact qRS_odd b

variable (I : CutRecordInputs T) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (eU : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
  (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
  (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)

/-- **The bits of the twists of the coupons at a configuration** (`CutRecordCore.roleUBits` of their roles), zero at
the readers. -/
def cutQUC (c : Fin (withReaders (physTables T R).signature).coupons) (τ : Config I.D) (b d : I.J₀) : Fin 2 × Fin 2 :=
  Fin.addCases (motive := fun _ => Fin 2 × Fin 2)
    (fun c => I.toCutRecordCore.roleUBits eU s φ τ b d (physRoleOf T R c)) (fun _ => (0, 0)) c

variable {K₀ : ℕ} [NeZero K₀]
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin (2 * (2 * (2 * K₀)))}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ}
  {rA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2
  Notation.KR Notation.HS Notation.HQ_2 Notation.GG_2 Notation.PΦ_4

set_option hygiene false in
local notation "PC" => (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V (HQ).unitary) I.C)

set_option hygiene false in
local notation "PKs" =>
  (physKindG T R (cutPalB I.toCutPalData) PΦ PC (cutOpsB I.toCutPalData) I.toCutPalData.RQl
    (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) I.hO.gauge)

set_option hygiene false in
local notation "GEN" => ((HQ).gaugeGens PRo PσL (fun Q y l m => cond Q qR qL y () 0 0 l m))

set_option hygiene false in
local notation "UC" => (cutQUC I R eU s φ)

set_option maxHeartbeats 400000 in
open Classical in
/-- **The split data at the type-Q cut from a gauge with the right multiplication** (`CutQSplitData`): at the letter
operators `qL`, `qR` of the odd generators, which are the multiplications of the gauge on `A` and the typed `X`
(`hHAL`, `hHAR`, `hHX`) and the identity elsewhere (`hHo`), the gradings `GrA`, `GrX` of the gauge being those of the
fibre (`hGrA`, `hGrX`) and `Hp` those gradings on the letters of type Q and one elsewhere (`hpA`, `hpX`, `hpo`); from
the entries of the fibre, the unit laws of the plain roles, the commutation of the generators with the reader projectors
and the readers (`hcomm`, `hrdG`) and the port laws of the roles with a twisted generator at every tuple of tags at the
bits `cutQUC` of the twists `s`, `φ` (`htwG`). -/
def cutQSplitDataOfR
    (hR : CutGaugeQR (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX
      multX liveX πX lA GrA lX rX GrX (qMultStd K₀) rA)
    (hμ : I.μ = 2) (hlA2 : ∀ l m, lA l m * lA l m = 1)
    (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m)
    (hVK : ∀ y l m, EntriesIn KR (V y l m))
    (hJK : ∀ (a : Fin (PSig).coupons) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a ∨ (x :: w) <:+ (PSig).output a) → ∀ l m : I.J₀,
      EntriesIn KR (I.Rg.J (.letter (PL x)) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.J (ofList PL [x]) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.map (appInv (F := cutPalB I.toCutPalData) PL [x] w) l m))
    (hUK : ∀ (x : Fin (physTables T R).letters) (l m : I.J₀),
      EntriesIn KR (I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ l m) ∧
        EntriesIn KR (I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ l m))
    (hGK : ∀ c h (l m : I.J₀),
      EntriesIn KR (I.Rg.map ⟨gRZ T R I.toCutPalData.Z c h, (gRZ_rRealB I.toCutPalData T R c h).mem⟩ l m))
    (hQK : ∀ x (b c : I.J₀) (v : Fin I.D),
      EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v)))
    (hSK : ∀ x, I.rqScale x ∈ KR) (hIK : Complex.I ∈ KR)
    (qL qR : LetterOps (Rg := I.Rg))
    (hHAL : ∀ l m, cond false qR qL (cutL .even) () 0 0 l m = lA l m)
    (hHAR : ∀ l m, cond true qR qL (cutL .even) () 0 0 l m = rA l m)
    (hHX : ∀ b l m, cond false qR qL (cutL (.odd b)) () 0 0 l m = lX b l m ∧
      cond true qR qL (cutL (.odd b)) () 0 0 l m = rX b l m)
    (hHo : ∀ Q y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, cond Q qR qL y () 0 0 l m = 1)
    (hGrA : ∀ l m, GrA l m = gradingOp (I.par (.letter (cutL .even)) l m))
    (hGrX : ∀ b l m, GrX b l m = gradingOp (I.par (.letter (cutL (.odd b))) l m))
    (Hp : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hpA : ∀ l m, Hp (cutL .even) l m = GrA l m) (hpX : ∀ b l m, Hp (cutL (.odd b)) l m = GrX b l m)
    (hpo : ∀ y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, Hp y l m = 1)
    (hroot : UnitLawRoot T I.Pp qL qR) (hcounit : UnitLawCounit T I.Pp qL qR)
    (hcopy : UnitLawCopy T I.Pp qL qR) (hsplit : UnitLawSplit T I.Pp qL qR) (hcup : UnitLawCup T I.Pp qL qR)
    (hcap : UnitLawCap T I.Pp qL qR)
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) GEN
      (fun x => gradingOp (cutQΓc I.toCutRecordCore R V (HQ) Hp x))
      fun x => physPj T R (cutPalB I.toCutPalData) PΦ PC I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e z x t')
    (hrdG : ∀ (z : List (Fin I.D)) (x : Fin (physTables T R).letters) (r : TagRefs) (b d : I.J₀) (Q : Bool),
      GSHolds PΦ PL GEN (fun x => gradingOp (cutQΓc I.toCutRecordCore R V (HQ) Hp x))
        (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) PΦ
          (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
            codeCompOf PC ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v))
          z (Fin.natAdd _ x, r) b d) (.comm Q Q 0 false 0 0))
    (htwG : ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (b d : I.J₀) (c : Fin (physTables T R).signature.coupons)
      (r : TagRefs), ¬ PlainBitRole (physRoleOf T R c) →
      ∀ rl ∈ roleRels PRo ((UC) (Fin.castAdd _ c) (refConfig (List.ofFn t, List.ofFn t) r) b d) (physRoleOf T R c),
        KHolds ((HQ).qCoordsQ PRo PσL hlA2 hlX2 HS)
          (fun x t => (HQ).qSecQ PRo PσL hlA2 hlX2 HS x t + (HQ).qSecA PRo PσL hlA2 hlX2 HS x t) (cutQrS R)
          (liveFam (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL) (inp := fun a : RefAtom PSig => (PSig).input a.1)
            (out := fun a => (PSig).output a.1)
            (kronFam PΦ PL (inp := fun a : RefAtom PSig => (PSig).input a.1)
              (out := fun a : RefAtom PSig => (PSig).output a.1)
              (fun a => (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) I.e t ((PKs a).idx))))
            (Fin.castAdd _ c, r) b d) rl) :
    CutQSplitData I.toCutRecordCore R (HQ) I.C (cutOpsB I.toCutPalData) I.hO I.toCutPalData.RQl
      (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) (rReal_zero_cutPalB I.toCutPalData) I.e :=
  have hLG := cutQ_hLG I.toCutRecordCore R hR hlA2 hlX2 qL qR hHAL hHAR hHX hHo hGrA hGrX Hp hpA hpX hpo (cutQrS R)
    (cutQrS_A R) (cutQrS_X R)
  cutQSplitDataOf I R (HQ) hμ hlA2 hlX2 hVK hJK hUK hGK hQK hSK hIK UC qL qR GEN
    (cutQΓ I.toCutRecordCore R V (HQ)) (cutQΓc I.toCutRecordCore R V (HQ) Hp)
    (cutQγ I.toCutRecordCore R V (HQ) Hp) (cutQgl I.toCutRecordCore R) (cutQrS R)
    (fun _ t => I.toCutRecordCore.cutQUEt eU s φ R t)
    { hcolG := fun Q x a b => cutQ_hcolG I.toCutRecordCore R hR qL qR Q x a b
      hroot := hroot
      hcounit := hcounit
      hcopy := hcopy
      hsplit := hsplit
      hcup := hcup
      hcap := hcap
      hGl := cutQ_hGl I.toCutRecordCore R hR _
      hcomm := hcomm
      hLG := hLG
      hrdG := hrdG
      htw := fun _ t b d c r hc rl hrl => htwG t b d c r hc rl hrl }
    (cutQParLaws_of I.toCutRecordCore R (HQ) hlA2 hlX2 hGrA hGrX Hp hpA hpX hpo)
    (cutQrS_A R)
    (fun z refs b c => cutQ_hXTroot I.toCutRecordCore R hR hlA2 hlX2 I.C (cutOpsB I.toCutPalData) I.hO
      I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData)
      (rReal_zero_cutPalB I.toCutPalData) I.e qL qR (cutQΓc I.toCutRecordCore R V (HQ) Hp) hroot hcounit hcopy hsplit
      hcup hcap _ (fun z => (cutQFibLaws_of I R (HQ) hμ).hPj z) hcomm (cutQrS R) hLG z refs b c)
    (fun w z refs b c => cutQ_hXTblk I.toCutRecordCore R hR hlA2 hlX2 I.C (cutOpsB I.toCutPalData) I.hO
      I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData)
      (rReal_zero_cutPalB I.toCutPalData) I.e (cutQrS R) UC _
      (fun z => (cutQFibLaws_of I R (HQ) hμ).hPj z) htwG w z refs b c)
    (fun G t a b c j i h => cutQ_hlive I.toCutRecordCore R (HQ) hlA2 hlX2 G t a b c j i h)
    (fun _ t c r r' h b d => cutQUEt_congr I.toCutRecordCore eU s φ R t c r r' h b d)
    (fun _ z z' a h b d => cutQUEt_congr_pos I.toCutRecordCore eU s φ R z z' a h b d)
    (fun _ _ _ _ _ => rfl) (cutQrS_X R)
    (fun w τ b c => by simp only [cutQUC, Fin.addCases_left, physRoles_roleOf_coupon]; rfl)

end SplitDataR

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
