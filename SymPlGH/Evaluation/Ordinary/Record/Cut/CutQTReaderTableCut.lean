module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTFramesCut
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysReaderSupp
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTablesQR
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsReaderRefs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The tables of the readers of the sort letters at the cut, type Q

A reader is a single controlled tensor with columns given by these operators; the blocks of type Q
(Lemmas 17.26 and 17.27).

At split data of type Q at the cut the sector vector of a reader is read off the first tag of its configuration
(`cutQ_εC_reader`), so the bit part of the split at a reader is the phase bit part `cutQBtz` at that tag
(`cutQ_hBt_reader`, from `atomBtE_reader_refs`). The table of the reader of every sort letter is its strand matrix at
the slot frames of the cut (`cutQ_readerTable`): `readerA_table_cut` at `A` and `readerX_table_cut` at a typed `X`
(`physSort_cases`), with the readers supported on the projectors of the tags (`physReader_supp`) and commuting with
the units of the gauge (`physReader_shapeAt_comm`, `gaugeComp_gUnits_comm` from `CutRecordCore.hRQm`).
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

section ReaderTable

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

set_option hygiene false in
local notation "RDR" x:max r:max =>
  ((Fin.natAdd (physTables T R).signature.coupons x, r) : RefAtom PSig)

attribute [local instance] cutQ_blk_nonempty

/-- **The sector vector of a reader is read off the first tag of its configuration** at the cut. -/
theorem cutQ_εC_reader (x : Fin (physTables T R).letters) (τ τ' : Config I.D) (hτ : τ.1 = τ'.1) (b c : I.J₀) :
    EC (Fin.natAdd (physTables T R).signature.coupons x) τ b c =
      EC (Fin.natAdd (physTables T R).signature.coupons x) τ' b c := by
  unfold cutQεC CutGaugeQ.εCut soCut siCut
  simp only [Fin.addCases_right, hτ]

open Classical in
/-- **The bit part of the split at a reader is the phase bit part at its tag** (the hypothesis `hBt` of the reader
tables at the cut, with `Btz := cutQBtz`). -/
theorem cutQ_hBt_reader (G' : NonemptyConnectedPublicGraphInput)
    (t : Fin (tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect (physCode G'))) → Fin I.D)
    (x : Fin (physTables T R).letters) (refs : TagRefs) (b c : I.J₀) :
    atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl) (EC)
        (d.uEt G') t (RDR x refs) b c =
      cutQBtz d [(refConfig (List.ofFn t, List.ofFn t) refs).1] (RDR x (readerRefs 0)) b c := by
  funext τ
  have e1 := cutQ_εC_reader d x (refConfig (List.ofFn t, List.ofFn t) refs)
    (refConfig ([(refConfig (List.ofFn t, List.ofFn t) refs).1], [(refConfig (List.ofFn t, List.ofFn t) refs).1])
      (readerRefs 0)) rfl b c
  have e2 := atomBtE_reader_refs PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) x refs (readerRefs 0)
    (fun a => physLineOff T R I.lineR d.gl a.1) (fun a' => physLineOff T R I.lineR d.gl a'.1) (d.uEt G' t)
    (fun a' b' c' => d.uC a'.1 (refConfig ([(refConfig (List.ofFn t, List.ofFn t) refs).1],
      [(refConfig (List.ofFn t, List.ofFn t) refs).1]) a'.2) b' c') b c rfl
    (EC (Fin.natAdd (physTables T R).signature.coupons x) (refConfig (List.ofFn t, List.ofFn t) refs) b c) τ
  exact e2.trans (by rw [e1]; rfl)

set_option hygiene false in
local notation "RSUPP" x:max hx:max =>
  (fun z u₀ s s' h => physReader_supp (T := T) (R := R) (F := cutPalB I.toCutPalData) (Pp := I.Pp) (gg := GG)
    (C₀ := I.C) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData) (gR := gRZ T R I.toCutPalData.Z)
    (hgR := gRZ_rRealB I.toCutPalData T R) (rdF := RdF) (e := I.e) x hx d.Pt d.hFi.hPj
    (fun v b c => d.hSe.hkeepL x v b c hx) (fun v b c => d.hSe.hkeepR x v b c hx) z u₀ s s' h)

set_option hygiene false in
local notation "RCOMML" x:max cx:max Mu:max i:max r:max r':max =>
  (physReader_shapeAt_comm (T := T) (R := R) (F := cutPalB I.toCutPalData) (Pp := I.Pp) (gg := GG)
    (gR := gRZ T R I.toCutPalData.Z) (hgR := gRZ_rRealB I.toCutPalData T R) (rdF := RdF)
    (fun y a b => gUnits GG PσL Mu i r r' y a b) _ x _ _ _
    (gaugeComp_gUnits_comm (T := T) (R := R) (F := cutPalB I.toCutPalData) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
      (e := I.e) I.RQ (RQ_rRealB I.toCutPalData) Mu i r r' x _ _ _
      ((I.hRQm cx (by first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩) _ i r r' _ _).1).symm))

set_option hygiene false in
local notation "RCOMMR" x:max cx:max Mu:max i:max r:max r':max =>
  (physReader_shapeAt_comm (T := T) (R := R) (F := cutPalB I.toCutPalData) (Pp := I.Pp) (gg := GG)
    (gR := gRZ T R I.toCutPalData.Z) (hgR := gRZ_rRealB I.toCutPalData T R) (rdF := RdF)
    (fun y a b => gUnits GG PσL Mu i r r' y a b) _ x _ _ _
    (gaugeComp_gUnits_comm (T := T) (R := R) (F := cutPalB I.toCutPalData) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
      (e := I.e) I.RQ (RQ_rRealB I.toCutPalData) Mu i r r' x _ _ _
      ((I.hRQm cx (by first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩) _ i r r' _ _).2).symm))

set_option maxHeartbeats 1200000 in
open Classical in
/-- **The table of the reader of every sort letter at the cut is its strand matrix** (the field `reader` of
`CutQTRoleTables`): `readerA_table_cut` at `A`, `readerX_table_cut` at a typed `X`. -/
theorem cutQ_readerTable (_hμ : I.μ = 2) (x : Fin (physTables T R).letters) (hx : IsSortT PRo x) :
    CutQTReaderTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc x := by
  intro G' t refs p q τ hτc hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  have hcov := (CutQSplitData.split d).hcov G' t
  rw [hS] at hcov ⊢
  rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
  · have hA : readerFlag PRo ((PRo).letter .even) = none := by
      unfold readerFlag
      rw [ite_eq_right (letter_odd_ne_even PRo true), ite_eq_right (letter_odd_ne_even PRo false)]
    obtain rfl : τ = 0 := hτc hA
    exact (HQ).readerA_table_cut
      (ρ := PRo) (σ' := PσL)
      (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0) (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I))
      (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I)) (hrest_tog := qMultRest_tog (cutKXQ I))
      (hline := cutQ_hline (I := I)) (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G))
      (hdet := cutQ_hdet (I := I) (G := G))
      (hσ := HS) (hlA2 := d.hlA2) (hlX2 := d.hlX2) (Pt := d.Pt) (crd := (CC).crd)
      (tg := d.tg) (hPt := cutQ_hPt d) (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d)
      (hub := atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) (lineR := I.lineR) (Pgt := d.Pt)
      (Fam := FamR) (S := Set.univ) (kt := tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect
        (physCode G'))) (legs := fun a => (PKs a).legs) (idx := fun a => (PKs a).idx) (e := I.e)
      (Ψt := fun a => (PKs a).Ψ) (tagTr := I.tagTr) (hΨ := fun t' a _ => congrFun (cutQ_PKs_eq d t') a)
      (hFr := fun z z' y r r' h => physFam_reader_tag T R (cutPalB I.toCutPalData) PΦ (gRZ T R I.toCutPalData.Z)
        (gRZ_rRealB I.toCutPalData T R) RdF z z' y r r' h)
      (hPlz := fun z y t s s' h => cutQ_hPlz d z y t s s' h) (hPglz := fun z y t s s' h => cutQ_hPlz d z y t s s' h)
      (hcPz := cutQ_hcPz d) (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding)
      (par := fun _ => 0) (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx)
      (kyE := cutEdgeKeys) (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
      (Btc := atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl)
        (EC) (d.uEt G') t) (trXL := cutTrXL) (hcoup := physRoles_coupon_roleOf T R) (hhub := fun _ => rfl)
      (frSh := fun _ _ _ => 0) (plainML := cutQPlainMLc d) (σc := R.σ)
      (trX := fun o' l v => cutTrXL o' l (I.tagTr v • l))
      (hgrPt := cutQ_hgrPt d) (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx)
      (r₀ := refs) (h := Set.mem_univ _) (t := t) (p := p) (q := q) (hlawP := hl)
      (hBt := cutQ_hBt_reader d G' t _ refs (p 0) (p (Fin.last _))) (hτ := rfl)
      (hRdS := RSUPP ((PRo).letter .even) (isSortT_even PRo))
      (hF := fun i r r' => RCOMMR ((PRo).letter .even) CompiledLetter.even I.mR i r' r)
      (hbb := hbb) (hcov := hcov)
  · exact (HQ).readerX_table_cut
      (ρ := PRo) (σ' := PσL)
      (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0) (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I))
      (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I)) (hrest_tog := qMultRest_tog (cutKXQ I))
      (hline := cutQ_hline (I := I)) (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G))
      (hdet := cutQ_hdet (I := I) (G := G))
      (hσ := HS) (hlA2 := d.hlA2) (hlX2 := d.hlX2) (Pt := d.Pt) (crd := (CC).crd)
      (tg := d.tg) (hPt := cutQ_hPt d) (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d)
      (hub := atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) (lineR := I.lineR) (Pgt := d.Pt)
      (Fam := FamR) (S := Set.univ) (kt := tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect
        (physCode G'))) (legs := fun a => (PKs a).legs) (idx := fun a => (PKs a).idx) (e := I.e)
      (Ψt := fun a => (PKs a).Ψ) (tagTr := I.tagTr) (hΨ := fun t' a _ => congrFun (cutQ_PKs_eq d t') a)
      (hFr := fun z z' y r r' h => physFam_reader_tag T R (cutPalB I.toCutPalData) PΦ (gRZ T R I.toCutPalData.Z)
        (gRZ_rRealB I.toCutPalData T R) RdF z z' y r r' h)
      (hPlz := fun z y t s s' h => cutQ_hPlz d z y t s s' h) (hPglz := fun z y t s s' h => cutQ_hPlz d z y t s s' h)
      (hcPz := cutQ_hcPz d) (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding)
      (par := fun _ => 0) (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx)
      (kyE := cutEdgeKeys) (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
      (Btc := atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl)
        (EC) (d.uEt G') t) (trXL := cutTrXL) (hcoup := physRoles_coupon_roleOf T R) (hhub := fun _ => rfl)
      (frSh := fun _ _ _ => 0) (plainML := cutQPlainMLc d) (σc := R.σ)
      (trX := fun o' l v => cutTrXL o' l (I.tagTr v • l))
      (hgrXL := fun b t' => cutQ_hgrXL (I := I) (G := G) b t') (hshiftX := cutQ_hshiftX d) (hcX := cutQ_hcX d)
      (blkXv := I.blkXv) (hblkX := d.hPtX) (bb := o) (htrX := fun _ _ => rfl)
      (r₀ := refs) (h := Set.mem_univ _) (t := t) (p := p) (q := q) (hlawP := hl)
      (hBt := cutQ_hBt_reader d G' t _ refs (p 0) (p (Fin.last _))) (hτ := rfl)
      (hRdS := RSUPP ((PRo).letter (.odd o)) (isSortT_odd PRo o))
      (hFR := fun i r r' => RCOMML ((PRo).letter (.odd o)) (CompiledLetter.odd o) I.mL i r r')
      (hFC := fun i r r' => RCOMMR ((PRo).letter (.odd o)) (CompiledLetter.odd o) I.mR i r' r)
      (hbb := hbb) (hcov := hcov) (τ := τ)

end ReaderTable

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
