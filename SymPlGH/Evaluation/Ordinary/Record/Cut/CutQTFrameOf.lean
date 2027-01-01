module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTablesOver
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupCodesA
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSortReaders
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# A T-frame of type Q at the cut from its inputs

See Lemma 17.27.

The T-frame of the tables of type Q at the cut (`CutQTFrameAt`) is the table of kinds `qTMA` (the kinds `qTM` with the
cup of `A` read from a table) of a coded alphabet with a cell program, at the parities zero: its good codes are the
codes with good references (`CodeGood`), their cups at the letters of the compiled expressions (`CupAtLetter`) and their
readers on the sort letters (`SortReaders`), which hold at the coupon codes with good references and readers on the sort
letters and at the atoms of the comparisons with good references and readers on the sort letters; its moves are
homogeneous since the shifts of the programs and of the cells are zero (`hH_codes_zero`); and its good codes have the
ribbon form when the matrix parts at the indices read off the codes are the kernels of their programs and the alphabet
and the cells are closed under the adjoint and the conjugate (`atomForm_codes_onOf`, `cutQTFrameOf`).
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

set_option maxHeartbeats 800000 in
/-- **The inputs of a T-frame of type Q at the cut** (Lemma 17.27 **Q**): a coded alphabet of slot tables `Tab`
with twisted parts `TabS` and code letters closed under the adjoint and the conjugate, a cell program `tabQ` whose
tables are closed under them, the programs, flags and pure cups of the kinds (`qTMA`, the cup of `A` reading the table
`κ₀`) with their shifts zero, and at
the codes with good references and the cups at the letters of the compiled expressions the matrix parts at the indices
read off the codes
equal to the kernels of their programs (`hM₀`), the programs having the widths of their words: the premises of
`atomForm_codes_onOf` and `hH_codes_zero`. -/
structure CutQTFrameInputs where
  m : ℕ
  Rq : ℕ
  [nzR : NeZero Rq]
  Tab : Fin m → Matrix (Fin (CC).sd) (Fin (CC).sd) R.L.K
  TabS : Fin m → Fin 2 → Matrix (Fin (CC).sd) (Fin (CC).sd) R.L.K
  codeLetter : Fin m → Fin 4 → Fin m
  tabQ : Program (Fin (Fintype.card I.J₀) × (Fin Rq × Fin ((PSig).coupons + (physTables T R).letters) ×
        ConfigL I.D (1 + 2 * Lf.period)))
      (Fin m × ZMod 2) (cellLAtBits Rq ((PSig).coupons + (physTables T R).letters) I.D (1 + 2 * Lf.period)
        (Fintype.card I.J₀))
      (prodBitEncoding (finBitEncoding m) zBits)
  adjLetter : Fin m → Fin m
  conjLetter : Fin m → Fin m
  adjTab : Fin Rq → Fin Rq
  conjTab : Fin Rq → Fin Rq
  idL : Fin m
  jL : Fin m
  progs : Fin (PSig).coupons → List (LocalEntry m Rq)
  xFlag : Fin (PSig).coupons → Option ℕ
  sw : Fin (physTables T R).letters → ℕ
  cupFlag : Fin (physTables T R).letters → Option ℕ
  κ₀ : Fin Rq
  hadj : ∀ a, Tab (adjLetter a) = ((Tab a).map R.σ)ᵀ
  hconj : ∀ a, Tab (conjLetter a) = (Tab a).map R.σ
  hadjS : ∀ a τ, TabS (adjLetter a) τ = ((TabS a τ).map R.σ)ᵀ
  hconjS : ∀ a τ, TabS (conjLetter a) τ = (TabS a τ).map R.σ
  hadjTab : ∀ j κ k τ, tabOfProgramAt tabQ j (adjTab κ) k τ =
    (adjLetter (tabOfProgramAt tabQ j κ k τ).1, (tabOfProgramAt tabQ j κ k τ).2)
  hconjTab : ∀ j κ k τ, tabOfProgramAt tabQ j (conjTab κ) k τ =
    (conjLetter (tabOfProgramAt tabQ j κ k τ).1, (tabOfProgramAt tabQ j κ k τ).2)
  hxk : ∀ c j e, xFlag c = some j → (progs c)[j]? = some e → e.1.1 ≠ 0
  hck : ∀ a j, cupFlag a = some j → sw a ≤ j
  hcode : ∀ (ℓ : Fin m) (c : Fin 4), Tab (codeLetter ℓ c) = ∑ τ, qWeight (sqrtNegOne R.f) (c : ZMod 4) τ • TabS ℓ τ
  hprog0 : ∀ c e, e ∈ progs c → e.1.2.2.2 = 0
  htab0 : ∀ j κ k τ, (tabOfProgramAt tabQ j κ k τ).2 = 0
  hrange : ∀ (j : Fin (Fintype.card I.J₀)) (z : List (Fin I.D) × List (Fin I.D)) a,
    InRange (secMoves Tab TabS (tabOfProgramAt tabQ j) z 0
      (qAtomQC (qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag
        ((physRoles T R).letter .even) κ₀) (false, a)))
      (strandLen (sOf PRo) (qInpQ PRo (false, a)))
  hwidth : ∀ (j : Fin (Fintype.card I.J₀)) (z : List (Fin I.D) × List (Fin I.D)) a,
    widthOut (secMoves Tab TabS (tabOfProgramAt tabQ j) z 0
      (qAtomQC (qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag
        ((physRoles T R).letter .even) κ₀) (false, a)))
      (strandLen (sOf PRo) (qInpQ PRo (false, a))) = strandLen (sOf PRo) (qOutQ PRo (false, a))
  hM₀ : ∀ (G' : NonemptyConnectedPublicGraphInput) (a b : Fin (tagCount (PEx G')) → Fin I.D) (x : I.J₀) o,
    CupAtLetter PRo o → CodeGood (T := physTables T R) (N := Lf.period) (false, o) → SortReaders PRo o →
      ∀ τ y w,
      (M0C G' a b x) (false, o) τ y w =
      kernM₀Of PRo Tab TabS 0 (sOf PRo) (tabOfProgramAt tabQ (Fintype.equivFin I.J₀ x)) (List.ofFn a, List.ofFn b)
        (qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag ((physRoles T R).letter .even)
          κ₀) o τ y w
  hrefl : ∀ (G' : NonemptyConnectedPublicGraphInput) (a b : Fin (tagCount (PEx G')) → Fin I.D) (x : I.J₀) o τ,
    (M0C G' a b x) (true, o) τ = ((M0C G' a b x) (false, o) τ)ᵀ.map R.σ

attribute [instance] CutQTFrameInputs.nzR

/-- **A T-frame of type Q at the cut from its inputs**: the good codes are those with good references (`CodeGood`),
their cups at the letters of the compiled expressions (`CupAtLetter`: the coupon codes, `cupAtLetter_castAdd`,
and the atoms of the comparisons, `cupAtLetter_qCmpExpr`) and their readers on the sort letters (`SortReaders`), the
parities zero, the moves homogeneous (`hH_codes_zero`)
and the ribbon form at the good codes `atomForm_codes_onOf`. -/
def cutQTFrameOf (Fi : CutQTFrameInputs d rdS εCup) : CutQTFrameAt d rdS εCup where
  m := Fi.m
  Rq := Fi.Rq
  codeLetter := Fi.codeLetter
  par := 0
  Tab := Fi.Tab
  qT := qTMA Fi.adjLetter Fi.conjLetter Fi.adjTab Fi.conjTab Fi.idL Fi.jL Fi.progs Fi.xFlag Fi.sw Fi.cupFlag
    ((physRoles T R).letter .even) Fi.κ₀
  tabQ := Fi.tabQ
  Good := fun o => CupAtLetter PRo o.2 ∧ CodeGood (T := physTables T R) (N := Lf.period) o ∧
    SortReaders PRo o.2
  hGoodK := fun b k rs hc hs => ⟨cupAtLetter_castAdd PRo (Fin.castAdd (physTables T R).letters k, rs) k rfl, hc, hs⟩
  hGoodCmp := fun Lx Ux r P o ho hc hs => ⟨cupAtLetter_qCmpExpr PRo Lx Ux r P o ho, hc, hs⟩
  hHcode := fun z j o _ c => hH_codes_zero (Tab := Fi.Tab) (codeLetter := Fi.codeLetter)
    (tabL := tabOfProgramAt Fi.tabQ j) (z := z)
    (qTMA Fi.adjLetter Fi.conjLetter Fi.adjTab Fi.conjTab Fi.idL Fi.jL Fi.progs Fi.xFlag Fi.sw Fi.cupFlag
      ((physRoles T R).letter .even) Fi.κ₀)
    (qTMA_shift Fi.adjLetter Fi.conjLetter Fi.adjTab Fi.conjTab Fi.idL Fi.jL Fi.progs Fi.xFlag Fi.sw Fi.cupFlag
      ((physRoles T R).letter .even) Fi.κ₀ Fi.hprog0) (Fi.htab0 j) o c
  hRcode := fun G' a b x => atomForm_codes_onOf (ρ := PRo) (Tab := Fi.Tab) (TabS := Fi.TabS)
    (codeLetter := Fi.codeLetter) (ι := sqrtNegOne R.f) (par := 0) (sc := sOf PRo)
    (tabL := tabOfProgramAt Fi.tabQ (Fintype.equivFin I.J₀ x)) (z := (List.ofFn a, List.ofFn b))
    (adjLetter := Fi.adjLetter) (conjLetter := Fi.conjLetter) (adjTab := Fi.adjTab) (conjTab := Fi.conjTab)
    (σ := R.σ) (M₀C := M0C G' a b x) (hadj := Fi.hadj) (hconj := Fi.hconj) (hadjS := Fi.hadjS)
    (hconjS := Fi.hconjS) (hadjTab := Fi.hadjTab _) (hconjTab := Fi.hconjTab _)
    (qTMA Fi.adjLetter Fi.conjLetter Fi.adjTab Fi.conjTab Fi.idL Fi.jL Fi.progs Fi.xFlag Fi.sw Fi.cupFlag
      ((physRoles T R).letter .even) Fi.κ₀)
    (qAtomQC_qTMA_true Fi.adjLetter Fi.conjLetter Fi.adjTab Fi.conjTab Fi.idL Fi.jL Fi.progs Fi.xFlag Fi.sw
      Fi.cupFlag ((physRoles T R).letter .even) Fi.κ₀)
    (qAtomQC_qTMA_flag_le Fi.adjLetter Fi.conjLetter Fi.adjTab Fi.conjTab Fi.idL Fi.jL Fi.progs Fi.xFlag Fi.sw
      Fi.cupFlag ((physRoles T R).letter .even) Fi.κ₀)
    (qTMA_flag_kind Fi.adjLetter Fi.conjLetter Fi.adjTab Fi.conjTab Fi.idL Fi.jL Fi.progs Fi.xFlag Fi.sw
      Fi.cupFlag ((physRoles T R).letter .even) Fi.κ₀ Fi.hxk Fi.hck)
    (fun o => CupAtLetter PRo o ∧ CodeGood (T := physTables T R) (N := Lf.period) (false, o) ∧
      SortReaders PRo o)
    (fun ow : {o // CupAtLetter PRo o.2 ∧ CodeGood (T := physTables T R) (N := Lf.period) o ∧
      SortReaders PRo o.2} => ow.1)
    (fun ow => ⟨ow.2.1, codeGood_of_snd rfl ow.2.2.1, ow.2.2.2⟩) Fi.hcode (Fi.hrange _ _)
    (Fi.hwidth _ _) (fun o ho => Fi.hM₀ G' a b x o ho.1 ho.2.1 ho.2.2) (Fi.hrefl G' a b x)

end Over

section Exist

/-- **The inputs of T-frames of type Q exist at every split, read sectors and sectors of the cups**
(`CutQTFrameInputs`). -/
def CutQTFrameInputsExist : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I)
    (G : CutQGauge I hμ R)
    (d : CutQSplitDataG I hμ R G) (Rd : CutQCupSecsAt d) (Ec : CutQCupSectorsAt d),
    Nonempty (CutQTFrameInputs d Rd.rdS Ec.εCup)

/-- **T-frames of type Q exist** (`cutQTFrameOf`) from their inputs. -/
theorem cutQTFramesExist_of (h : CutQTFrameInputsExist) : CutQTFramesExist := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ extra R hRI G d Rd Ec
  exact (h T I hμ R hRI G d Rd Ec).map (cutQTFrameOf d Rd.rdS Ec.εCup)

end Exist

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
