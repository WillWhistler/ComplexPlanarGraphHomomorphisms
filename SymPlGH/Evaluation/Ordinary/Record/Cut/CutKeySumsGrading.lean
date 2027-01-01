module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutKeySumsGlue
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WordGradingKron
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The coupon families at the cut commute with the parity of the coordinates

Lemma 17.16 (every generated map is even and the tensor maps multiply the signs),
Section 17.

The gauge at the cut is given on the letters and carries the grading of a letter to the parity of its coordinates
(`cutGrad_gauge`). The tensor maps of the fibre being even for the product grading, the parity operator by position of
the parity of the coordinates (`cutGammaK`) on the Kronecker coordinates of a list, read on the fibre at a pair of
labels, is the grading of the word of the list (`cutGammaK_kronAt`). The gauge is the identity on the words of lists,
and the coupon maps are even; so the family of every coupon atom commutes in Kronecker coordinates with the parity
operators of its words (`cutFam_comm_grading`): the hypothesis `hΨ` of `cutTot_of_ports`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

section Grading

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

variable [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {Kx : ℕ} {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx} (m₀ : Fin Kx)
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
    liveX πX)
  (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2)
  (hμ : I.μ = 1) (parI : Fin (cutSlotN T I R Kx) → ZMod 2) (hp0 : parI 0 = 0)
  (hpS : ∀ a, parI (cutSlotE T I R Kx a) = cutSlotPar I R multPar a)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.GG_PΦ Notation.ΓK Notation.PSig_2

set_option hygiene false in
local notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
    codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C)
      ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v))

set_option hygiene false in
local notation "PFam" =>
  (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R) PΦ RdF)

variable (hGP : CutGaugeMPar (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)) I.blkOf
  (fun y => I.par (.letter y)) I.upar V famA rowA colA blkX rowX colX multX τA multPar)

include hGP in
/-- **The parity operator by position of the coordinates at the cut on the Kronecker coordinates of a list is the
grading of the word of the list**, read on the fibre at a pair of labels. -/
theorem cutGammaK_kronAt (w : List (Fin (physTables T R).letters)) (a c : I.J₀) :
    (kronAt PΦ PL w a c)ᴴ * posOp w (gradFam ΓK) * kronAt PΦ PL w a c = gradingOp (I.par (ofList PL w) a c) :=
  kronAt_conj_gradFam ΓK _ I.par
    (fun x a b => (cutGammaK_colBlocks I R m₀ hGM τA multPar hGP x a b).symm.trans
      (cutGrad_gauge I R m₀ τA multPar hGP x a b))
    (fun x u a c => ofLetters_J_grading I.Pp V hGM.unitary PL I.par _ (J_mul_gradingOp I.par I.hparJ)
      (cutGrad_gauge I R m₀ τA multPar hGP) x u a c)
    I.hparEmpty w a c

include hGP in
set_option maxHeartbeats 400000 in
/-- **The family of a coupon atom at the cut commutes in Kronecker coordinates with the parity operators of the
coordinates of its words** (Lemma 17.16: the coupon maps are even). -/
theorem cutFam_comm_grading (z : List (Fin I.D)) (k : Fin (physTables T R).signature.coupons) (r : TagRefs)
    (a c : I.J₀) :
    (kronAt PΦ PL ((PSig).output (Fin.castAdd (physTables T R).letters k)) a c)ᴴ *
        posOp ((PSig).output (Fin.castAdd (physTables T R).letters k)) (gradFam ΓK) *
        kronAt PΦ PL ((PSig).output (Fin.castAdd (physTables T R).letters k)) a c *
        PFam z (Fin.castAdd (physTables T R).letters k, r) a c =
      PFam z (Fin.castAdd (physTables T R).letters k, r) a c *
        ((kronAt PΦ PL ((PSig).input (Fin.castAdd (physTables T R).letters k)) a c)ᴴ *
          posOp ((PSig).input (Fin.castAdd (physTables T R).letters k)) (gradFam ΓK) *
          kronAt PΦ PL ((PSig).input (Fin.castAdd (physTables T R).letters k)) a c) := by
  rw [cutGammaK_kronAt I R m₀ hGM τA multPar hGP, cutGammaK_kronAt I R m₀ hGM τA multPar hGP,
    physFam_coupon T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R) PΦ RdF
      (rReal_zero_cutPalB I.toCutPalData) z k r a c]
  show gradingOp _ * (letterU I.Rg V (ofList PL ((PSig).output (Fin.castAdd (physTables T R).letters k))) a c *
      I.Rg.map _ a c * (letterU I.Rg V (ofList PL ((PSig).input (Fin.castAdd (physTables T R).letters k))) a c)ᴴ) =
    (letterU I.Rg V (ofList PL ((PSig).output (Fin.castAdd (physTables T R).letters k))) a c * I.Rg.map _ a c *
      (letterU I.Rg V (ofList PL ((PSig).input (Fin.castAdd (physTables T R).letters k))) a c)ᴴ) * gradingOp _
  rw [letterU_ofList V PL, letterU_ofList V PL, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  exact (I.hparMap _ a c).symm

end Grading

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
