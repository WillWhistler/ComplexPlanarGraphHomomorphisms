module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTSlotFramesOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTFramesCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQBlockInputs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlockTableCut
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsBlockRefs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugePtDiag
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The tables of the collected blocks at the cut, type Q

A neutral block made of lines and one `A`; the blocks of type Q (Lemmas 17.26 and 17.27).

At split data of type Q at the cut the sector vector of a collected block is read off the first tag of its
configuration (`cutQ_εC_block`: the line bit of a collected block vanishes, `CutQSplitData.hublk`), so the bit part of
the split at a collected block is the phase bit part `cutQBtz` at the first tag (`cutQ_hBt_block`, from
`atomBtE_block_refs`). With the frames of the cut at the key blocks of the blind matrix parts at `cutQBtz` and `cutQτz`
and the unions of the matrix parts of the grades at the collected blocks, the table of every collected block is its
strand matrix (`cutQ_blockTable`: `block_table_full_cut` at the split data, with the readers of `A` at the projectors
of the tags, `cutQ_hRd`, the units of the collected blocks, `cutQ_hFu`, their commutation with the projectors of the
tags, `cutQ_hcommPt`, and the bit blocks of the readers of `A`, `cutQ_hbbz`).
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

section BlockTable

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} {I : CutRecordInputs T} {hμ : I.μ = 2}
  {extra : Finset ℂ} {R : PhysRecordField P (physCover T extra)} {G : CutQGauge I hμ R}

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2
  Notation.HQ Notation.GG Notation.PΦ_2 Notation.HS Notation.RdF Notation.FamR Notation.PKs_PX_etc

variable (d : CutQSplitDataG I hμ R G)

open scoped Notation.CC Notation.QCQ Notation.QSQ Notation.EC

attribute [local instance] cutQ_blk_nonempty

/-- **The sector vector of a collected block is read off the first tag of its configuration** at the cut: the line bit
of a collected block vanishes (`CutQSplitData.hublk`). -/
theorem cutQ_εC_block (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (τ τ' : Config I.D) (hτ : τ.1 = τ'.1)
    (b c : I.J₀) :
    EC (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w))) τ b c =
      EC (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w))) τ' b c := by
  have h1 := d.hublk w τ b c
  have h2 := d.hublk w τ' b c
  unfold cutQεC CutGaugeQ.εCut soCut siCut
  simp only [Fin.addCases_left, physRoles_roleOf_coupon, roleSo, roleSi, cutQBlkSec, h1, h2, hτ]

open Classical in
/-- **The bit part of the split at a collected block is the phase bit part at its first tag** (the hypothesis `hBt` of
the block tables at the cut, with `Btz := cutQBtz`). -/
theorem cutQ_hBt_block (G' : NonemptyConnectedPublicGraphInput)
    (t : Fin (tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect (physCode G'))) → Fin I.D)
    (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (refs : TagRefs) (b c : I.J₀) :
    atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl) (EC)
        (d.uEt G') t (AB w refs) b c =
      cutQBtz d [(refConfig (List.ofFn t, List.ofFn t) refs).1] (AB w refs₀) b c := by
  funext τ
  have hu : (d.uEt G' t (AB w refs) b c).1 =
      ((fun (a' : RefAtom PSig) (b' c' : I.J₀) =>
        d.uC a'.1 (refConfig ([(refConfig (List.ofFn t, List.ofFn t) refs).1],
          [(refConfig (List.ofFn t, List.ofFn t) refs).1]) a'.2) b' c') (AB w refs₀) b c).1 :=
    (congrArg Prod.fst (d.huC G' t (AB w refs) b c)).trans ((d.hublk w _ b c).trans (d.hublk w _ b c).symm)
  have e1 := cutQ_εC_block d w (refConfig (List.ofFn t, List.ofFn t) refs)
    (refConfig ([(refConfig (List.ofFn t, List.ofFn t) refs).1], [(refConfig (List.ofFn t, List.ofFn t) refs).1])
      refs₀) rfl b c
  have e2 := atomBtE_block_refs PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R)
    (physRoles_roleOf_coupon T R) w refs refs₀ (fun a => physLineOff T R I.lineR d.gl a.1)
    (fun a' => physLineOff T R I.lineR d.gl a'.1) (d.uEt G' t)
    (fun a' b' c' => d.uC a'.1 (refConfig ([(refConfig (List.ofFn t, List.ofFn t) refs).1],
      [(refConfig (List.ofFn t, List.ofFn t) refs).1]) a'.2) b' c') b c hu rfl
    (EC (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w))) (refConfig (List.ofFn t, List.ofFn t) refs)
      b c) τ
  exact e2.trans (by rw [e1]; rfl)

set_option maxHeartbeats 750000 in
open Classical in
/-- **The table of every collected block at the cut is its strand matrix** (the field `block` of `CutQTRoleTables`):
`block_table_full_cut` at the split data, at the slot frames of the cut (`cutQFrLc`, `cutQFrRLc`, `cutQPlainMLc`). -/
theorem cutQ_blockTable (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc (.block w) := by
  intro G' t refs p q τ hτc hl
  have hτ0 : τ = 0 := hτc rfl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  have hcov := (CutQSplitData.split d).hcov G' t
  rw [hS] at hcov ⊢
  exact (HQ).block_table_full_cut (ρ := PRo) (σ' := PσL)
    (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0) (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I))
    (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I)) (hrest_tog := qMultRest_tog (cutKXQ I))
    (hline := cutQ_hline (I := I)) (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G))
    (hdet := cutQ_hdet (I := I) (G := G))
    (hσ := HS) (hlA2 := d.hlA2) (hlX2 := d.hlX2)
    (Pt := d.Pt) (crd := (CC).crd) (tg := I.tagIx (compiledLetterIdx Lf.period .even)) (roleOf := physRoleOf T R)
    (sec := QSQ)
    (hub := atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) (lineR := I.lineR)
    (Fam := FamR) (S := Set.univ) (kt := tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect
      (physCode G'))) (legs := fun a => (PKs a).legs) (idx := fun a => (PKs a).idx) (e := I.e)
    (Ψt := fun a => (PKs a).Ψ) (tagTr := I.tagTr) (hgrPt := cutQ_hgrPt d) (hshift := d.hSe.hshift)
    (hFc := fun z z' c r r' => physFam_coupon_free T R (cutPalB I.toCutPalData) PΦ (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) RdF z z' c r r')
    (hinj := physRoles_roleOf_coupon T R) (hPlz := fun z x t s s' h => cutQ_hPlz d z x t s s' h) (hcPz := cutQ_hcPz d)
    (Btz := cutQBtz d) (τz := cutQτz d)
    (κ := R.L.complexEmbedding) (par := fun _ => 0) (swapU := cutQSwapU d) (blockU := cutQBlockU d)
    (lineIdx := cutQLineIdx)
    (kyE := cutEdgeKeys) (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl)
      (EC) (d.uEt G') t) (trXL := cutTrXL) (hgrL := cutQ_hgrL (I := I) (G := G)) (hLD := d.hSe.hLD)
    (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx) (frSh := fun _ _ _ => 0)
    (σc := R.σ) (secR := cutQSecRc) (trX := fun o l v => cutTrXL o l (I.tagTr v • l))
    (hιg := I.hιA)
    (htg := I.htagIx)
    (hPt := fun v s hs => by
      rw [cutQ_Pt_eq d] at hs
      obtain ⟨⟨⟨l, m⟩, cr⟩, rfl⟩ := (totEquiv PΦ PL ((PRo).letter .even)).surjective s
      rw [coreT_totEquiv]
      simp only [mergeAX_A, Option.map_some]
      rw [famA_of_inSupp_gaugePt PRo I.Pp GG PσL G.famA (cutDflt I.toCutRecordCore) I.tagIx (PX) v (l, m) cr hs]
      rfl)
    (hΨr := fun t' a _ => congrFun (cutQ_PKs_eq d t') a)
    (hcommr := cutQ_hcommPt d)
    (hRd := fun z t₀ => by rw [cutQ_Pt_eq d]; exact cutQ_hRd I.toCutRecordCore R hμ (HQ) (PX) z t₀)
    (hFu := cutQ_hFu I.toCutRecordCore R (HQ))
    (hτ0 := fun w' z l c o i => block_hubSec_zero PRo (QCQ) (QSQ)
      (fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx)
      (atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) w' refs₀ l c o i)
    (hPtA := fun v s s' h => by
      rw [cutQ_Pt_eq d] at h
      exact gaugePt_A_diag PRo I.Pp GG PσL (FamC) I.tagIx (PX) v s s' h)
    (hbbz := cutQ_hbbz d)
    (hlix := fun _ _ => rfl) (w := w) (hbU := fun _ _ => rfl) (refs := refs) (h := Set.mem_univ _) (t := t)
    (p := p) (q := q) (hlaw := hl) (hBt := cutQ_hBt_block d G' t w refs (p 0) (p (Fin.last _)))
    (hτ := rfl) (hbb := hbb) (hcov := hcov) (τ := τ) (hτ0' := hτ0)

end BlockTable

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
