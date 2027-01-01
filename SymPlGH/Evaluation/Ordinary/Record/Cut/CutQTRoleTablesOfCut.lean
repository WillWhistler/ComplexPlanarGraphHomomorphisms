module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTFramesCut
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTablesQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGuardProjCfg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTablesSw
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsUnphased
public import SymPlGH.Evaluation.Ordinary.Record.PhysGradeLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The tables of the roles of the T-frame of type Q at the cut

See Section 17.

At split data of type Q at the cut, with the slot frames read off by keys from the sector-blind matrix parts
(`cutQFrLc`, …), the table of every guarded role without a gate at a law path is its strand matrix (`cutQT_split_table`,
…): the generic tables of the roles at the cut (`split_table_cut`, …) at the shared premises of the cut
(`CutQTRoleTablesCut`), the projectors of the readers at the canonical configuration (`split_inProj_cfg`, …), the
units carried by the coupon maps (`CutRecordInputs.hmSplit`, … through `physFam_comm_gauge`), the bit split of the split
data (`cutQ_hBt`, `cutQ_hτ`) and the fit of the guarded blocks (`guard_fit`). The configured blocks keep the grade laws
of their roles (`cutQ_hGL`), so the table of the copy is its strand matrix also off the law of the copy, where both
vanish (`cutQT_copy_table`), and so is that of the counit (`cutQT_counit_table`). The phase bit parts of the root, the
counit and the line swaps read no tags (`cutQBtz_unphased`), and with the grade operators of the gauge the tables of
the root (`cutQT_root_table`) and of the line swaps (`cutQT_swap_table`) are their strand matrices.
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

section Prem

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} {I : CutRecordInputs T} {hμ : I.μ = 2}
  {extra : Finset ℂ} {R : PhysRecordField P (physCover T extra)} {G : CutQGauge I hμ R}

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.PSig_2
  Notation.BF Notation.HQ Notation.GG Notation.PΦ_2 Notation.PC_PKs Notation.HS Notation.RdF Notation.FamR

variable (d : CutQSplitDataG I hμ R G)

open scoped Notation.QCQ Notation.QSQ Notation.QSA Notation.SA_CFz Notation.PEx_2 Notation.CC Notation.HUB_PFLc_etc

attribute [local instance] cutQ_blk_nonempty

set_option maxHeartbeats 700000 in
open Classical in
/-- **The table of a split at the cut is its strand matrix** at every law path and twist. -/
theorem cutQT_split_table (b : Bool) :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc (.split b) := by
  intro G' t refs p q τ _ hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  rw [hS]
  have hlaw : fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t)
      (Fin.castAdd _ ((PRo).coupon (.split b)), refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) _ _
      (notPlain_role PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) (.split b) rfl refs)]
    exact hl
  have h := (HQ).split_table_cut (ρ := PRo) (σ' := PσL) (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0)
    (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I)) (hσ := HS) (hlA2 := d.hlA2)
    (hlX2 := d.hlX2) (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I))
    (hrest_tog := qMultRest_tog (cutKXQ I)) (hline := cutQ_hline (I := I))
    (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G)) (hdet := cutQ_hdet (I := I) (G := G))
    (Pt := d.Pt) (crd := (CC).crd) (tg := d.tg) (hPt := cutQ_hPt d) (blkXv := I.blkXv) (hblkX := d.hPtX)
    (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d) (hub := HUB) (lineR := I.lineR) (Pgt := d.Pt)
    (Fam := FamR) (S := Set.univ) (Ψt := fun a => (PKs a).Ψ) (idx := fun a => (PKs a).idx) (e := I.e)
    (tagTr := I.tagTr) (hgrPt := cutQ_hgrPt d) (hshift := d.hSe.hshift) (hΨ := cutQ_hΨ d) (hFc := cutQ_hFc)
    (hinj := physRoles_roleOf_coupon T R) (hPlz := cutQ_hPlz d) (hPglz := cutQ_hPlz d) (hcPz := cutQ_hcPz d)
    (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding) (par := fun _ => 0)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx) (kyE := cutEdgeKeys)
    (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := BtC G' t) (trXL := cutTrXL)
    (hgrXL := cutQ_hgrXL) (hshiftX := cutQ_hshiftX d) (hgrL := cutQ_hgrL) (hcoup := physRoles_coupon_roleOf T R)
    (hhub := fun _ => rfl) (hcX := cutQ_hcX d) (frRL := cutQFrRLc d) (frSh := fun _ _ _ => 0)
    (plainML := cutQPlainMLc d) (σc := R.σ) (secR := cutQSecRc)
    b refs (Set.mem_univ _) t p q hl
    (split_inProj_cfg PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _ b)
    (split_outProj_cfg₀ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _ b)
    (split_outProj_cfg₁ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _ b)
    (fun i r r' => physFam_comm_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF (fun x => I.mL (PL x) i r r')
      (fun x => I.mL (PL x) i r r') 0 0 (.split b) (List.ofFn t) refs (p 0) (p (Fin.last _))
      (fun h => (I.hmSplit R b h i r r' (p 0) (p (Fin.last _))).1))
    (fun i r r' => physFam_comm_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF (fun x => I.mR (PL x) i r' r)
      (fun x => I.mR (PL x) i r' r) 1 0 (.split b) (List.ofFn t) refs (p 0) (p (Fin.last _))
      (fun h => (I.hmSplit R b h i r' r (p 0) (p (Fin.last _))).2.1))
    (fun i r r' => physFam_out_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF (fun x => I.mR (PL x) i r r')
      (fun x => I.mL (PL x) i r r') 0 1 (.split b) (List.ofFn t) refs (p 0) (p (Fin.last _))
      (fun h => (I.hmSplit R b h i r r' (p 0) (p (Fin.last _))).2.2))
    (cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))) rfl hbb
    (fun a b' c τ' j i => (CutQSplitData.split d).hcov G' t a b' c τ' j i)
    (fun o i hne => guard_fit PRo (physRoleOf T R) I.tagTr I.lineR d.Pt d.Pt FamR (physRoles_roleOf_coupon T R)
      (.split b) rfl (d.hFi.hin (.split b) rfl) (d.hFi.hout (.split b) rfl) refs t p q hlaw o i hne) τ
  exact h

set_option maxHeartbeats 700000 in
open Classical in
/-- **The table of a cup at the cut is its strand matrix** at every law path and twist. -/
theorem cutQT_cup_table (b : Bool) :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc (.cup b) := by
  intro G' t refs p q τ _ hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  rw [hS]
  have hlaw : fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t)
      (Fin.castAdd _ ((PRo).coupon (.cup b)), refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) _ _
      (notPlain_role PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) (.cup b) rfl refs)]
    exact hl
  have h := (HQ).cup_table_cut (ρ := PRo) (σ' := PσL) (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0)
    (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I)) (hσ := HS) (hlA2 := d.hlA2)
    (hlX2 := d.hlX2) (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I))
    (hrest_tog := qMultRest_tog (cutKXQ I)) (hline := cutQ_hline (I := I))
    (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G)) (hdet := cutQ_hdet (I := I) (G := G))
    (Pt := d.Pt) (crd := (CC).crd) (tg := d.tg) (hPt := cutQ_hPt d) (blkXv := I.blkXv) (hblkX := d.hPtX)
    (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d) (hub := HUB) (lineR := I.lineR) (Pgt := d.Pt)
    (Fam := FamR) (S := Set.univ) (Ψt := fun a => (PKs a).Ψ) (idx := fun a => (PKs a).idx) (e := I.e)
    (tagTr := I.tagTr) (hgrPt := cutQ_hgrPt d) (hshift := d.hSe.hshift) (hΨ := cutQ_hΨ d) (hFc := cutQ_hFc)
    (hinj := physRoles_roleOf_coupon T R) (hPlz := cutQ_hPlz d) (hPglz := cutQ_hPlz d) (hcPz := cutQ_hcPz d)
    (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding) (par := fun _ => 0)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx) (kyE := cutEdgeKeys)
    (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := BtC G' t) (trXL := cutTrXL)
    (hgrXL := cutQ_hgrXL) (hshiftX := cutQ_hshiftX d) (hgrL := cutQ_hgrL) (hcoup := physRoles_coupon_roleOf T R)
    (hhub := fun _ => rfl) (hcX := cutQ_hcX d) (frRL := cutQFrRLc d) (frSh := fun _ _ _ => 0)
    (plainML := cutQPlainMLc d) (σc := R.σ) (secR := cutQSecRc)
    b refs (Set.mem_univ _) t p q hl
    (cup_inProj_cfg PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _ b)
    (cup_outProj_cfg₀ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _ b)
    (cup_outProj_cfg₁ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _ b)
    (fun i r r' => physFam_comm_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF (fun x => I.mL (PL x) i r r')
      (fun x => I.mL (PL x) i r r') 0 0 (.cup b) (List.ofFn t) refs (p 0) (p (Fin.last _))
      (fun h => (I.hmCup R b h i r r' (p 0) (p (Fin.last _))).1))
    (fun i r r' => physFam_comm_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF (fun x => I.mR (PL x) i r' r)
      (fun x => I.mR (PL x) i r' r) 1 0 (.cup b) (List.ofFn t) refs (p 0) (p (Fin.last _))
      (fun h => (I.hmCup R b h i r' r (p 0) (p (Fin.last _))).2.1))
    (fun i r r' => physFam_out_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF (fun x => I.mR (PL x) i r r')
      (fun x => I.mL (PL x) i r r') 0 1 (.cup b) (List.ofFn t) refs (p 0) (p (Fin.last _))
      (fun h => (I.hmCup R b h i r r' (p 0) (p (Fin.last _))).2.2))
    (cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))) rfl hbb
    (fun a b' c τ' j i => (CutQSplitData.split d).hcov G' t a b' c τ' j i)
    (fun o i hne => guard_fit PRo (physRoleOf T R) I.tagTr I.lineR d.Pt d.Pt FamR (physRoles_roleOf_coupon T R)
      (.cup b) rfl (d.hFi.hin (.cup b) rfl) (d.hFi.hout (.cup b) rfl) refs t p q hlaw o i hne) τ
  exact h

set_option maxHeartbeats 700000 in
open Classical in
/-- **The table of a cap at the cut is its strand matrix** at every law path and twist. -/
theorem cutQT_cap_table (b : Bool) :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc (.cap b) := by
  intro G' t refs p q τ _ hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  rw [hS]
  have hlaw : fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t)
      (Fin.castAdd _ ((PRo).coupon (.cap b)), refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) _ _
      (notPlain_role PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) (.cap b) rfl refs)]
    exact hl
  have h := (HQ).cap_table_cut (ρ := PRo) (σ' := PσL) (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0)
    (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I)) (hσ := HS) (hlA2 := d.hlA2)
    (hlX2 := d.hlX2) (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I))
    (hrest_tog := qMultRest_tog (cutKXQ I)) (hline := cutQ_hline (I := I))
    (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G)) (hdet := cutQ_hdet (I := I) (G := G))
    (Pt := d.Pt) (crd := (CC).crd) (tg := d.tg) (hPt := cutQ_hPt d) (blkXv := I.blkXv) (hblkX := d.hPtX)
    (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d) (hub := HUB) (lineR := I.lineR) (Pgt := d.Pt)
    (Fam := FamR) (S := Set.univ) (Ψt := fun a => (PKs a).Ψ) (idx := fun a => (PKs a).idx) (e := I.e)
    (tagTr := I.tagTr) (hgrPt := cutQ_hgrPt d) (hshift := d.hSe.hshift) (hΨ := cutQ_hΨ d) (hFc := cutQ_hFc)
    (hinj := physRoles_roleOf_coupon T R) (hPlz := cutQ_hPlz d) (hPglz := cutQ_hPlz d) (hcPz := cutQ_hcPz d)
    (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding) (par := fun _ => 0)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx) (kyE := cutEdgeKeys)
    (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := BtC G' t) (trXL := cutTrXL)
    (hgrXL := cutQ_hgrXL) (hshiftX := cutQ_hshiftX d) (hgrL := cutQ_hgrL) (hcoup := physRoles_coupon_roleOf T R)
    (hhub := fun _ => rfl) (hcX := cutQ_hcX d) (frRL := cutQFrRLc d) (frSh := fun _ _ _ => 0)
    (plainML := cutQPlainMLc d) (σc := R.σ) (secR := cutQSecRc)
    b refs (Set.mem_univ _) t p q hl
    (cap_inProj_cfg₀ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _ b)
    (cap_inProj_cfg₁ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _ b)
    (fun i r r' => physFam_in_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF (fun x => I.mL (PL x) i r r')
      (fun x => I.mR (PL x) i r r') 1 0 (.cap b) (List.ofFn t) refs (p 0) (p (Fin.last _))
      (fun h => (I.hmCap R b h i r r' (p 0) (p (Fin.last _))).1.symm))
    (fun i r r' => physFam_in_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF (fun x => I.mL (PL x) i r r')
      (fun x => I.mR (PL x) i r r') 0 1 (.cap b) (List.ofFn t) refs (p 0) (p (Fin.last _))
      (fun h => (I.hmCap R b h i r r' (p 0) (p (Fin.last _))).2))
    (cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))) rfl hbb
    (fun a b' c τ' j i => (CutQSplitData.split d).hcov G' t a b' c τ' j i)
    (fun o i hne => guard_fit PRo (physRoleOf T R) I.tagTr I.lineR d.Pt d.Pt FamR (physRoles_roleOf_coupon T R)
      (.cap b) rfl (d.hFi.hin (.cap b) rfl) (d.hFi.hout (.cap b) rfl) refs t p q hlaw o i hne) τ
  exact h


/-- **The configured blocks at the cut keep the grade laws of their roles** (`physGuardLaws_gauge` at the gauge data of
the tags `cutGaugeTagsQ`, with the grade laws `CutRecordInputs.hGRcopy`, `hGRcounit` of the coupon maps), the
projectors of the tags of the split data being those of the gauge (`cutQ_Pt_eq`). -/
theorem cutQ_hGL : GuardLaws PRo (physRoleOf T R) I.tagTr I.lineR d.Pt d.Pt FamR := by
  have h := physGuardLaws_gauge (T := T) (R := R) (F := cutPalB I.toCutPalData) (Pp := I.Pp) (gg := GG)
    (gR := gRZ T R I.toCutPalData.Z) (hgR := gRZ_rRealB I.toCutPalData T R)
    (hzero := rReal_zero_cutPalB I.toCutPalData) (rdF := RdF) (tagTr := I.tagTr) (lineR := I.lineR)
    (trXL := cutTrXL) (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even))
    (fam := cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore)) (tagIx := I.tagIx)
    (ptX := physPtX T R (cutPalB I.toCutPalData) I.Pp GG I.C I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e)
    (H := cutGaugeTagsQ I.toCutRecordCore R hμ (HQ)) (hGRcopy := I.hGRcopy R) (hGRcounit := I.hGRcounit R)
  rw [cutQ_Pt_eq d]
  exact h

open Classical in
/-- **The phase bit part of a role without a phase at the cut reads no tags**: the bit parts `cutQBtz` of its atom at
the canonical references agree at any two lists of tags (`atomBtE_unphased`). -/
theorem cutQBtz_unphased (z z' : List (Fin I.D))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : Unphased k) (b c : I.J₀) :
    cutQBtz d z (Fin.castAdd (physTables T R).letters ((PRo).coupon k), refs₀) b c =
      cutQBtz d z' (Fin.castAdd (physTables T R).letters ((PRo).coupon k), refs₀) b c := by
  have hk' : Unphased (physRoleOf T R ((PRo).coupon k)) := by
    rw [physRoles_roleOf_coupon T R]
    exact hk
  unfold cutQBtz
  exact atomBtE_unphased PRo d.rS (physRoleOf T R) (physRoles_coupon_roleOf T R) (QCQ) (tOε PRo) (tIε PRo)
    (fun a' => physLineOff T R I.lineR d.gl a'.1) _ _ ((PRo).coupon k) refs₀ hk' _ _ b c

set_option maxHeartbeats 700000 in
open Classical in
/-- **The table of the copy at the cut is its strand matrix** at every law path, at the twist zero: where the
transitions of its tags satisfy the law of the copy by `copy_table_cut`, elsewhere because both vanish
(`copy_table_cut_law` with the grade laws `cutQ_hGL`). -/
theorem cutQT_copy_table :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc .copy := by
  intro G' t refs p q τ hτ hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  rw [hS]
  have hlaw : fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t)
      (Fin.castAdd _ ((PRo).coupon .copy), refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) _ _
      (notPlain_role PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) .copy rfl refs)]
    exact hl
  have h := (HQ).copy_table_cut_law (ρ := PRo) (σ' := PσL) (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0)
    (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I)) (hσ := HS) (hlA2 := d.hlA2)
    (hlX2 := d.hlX2) (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I))
    (hrest_tog := qMultRest_tog (cutKXQ I)) (hline := cutQ_hline (I := I))
    (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G)) (hdet := cutQ_hdet (I := I) (G := G))
    (Pt := d.Pt) (crd := (CC).crd) (tg := d.tg) (hPt := cutQ_hPt d)
    (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d) (hub := HUB) (lineR := I.lineR) (Pgt := d.Pt)
    (Fam := FamR) (S := Set.univ) (Ψt := fun a => (PKs a).Ψ) (idx := fun a => (PKs a).idx) (e := I.e)
    (tagTr := I.tagTr) (hgrPt := cutQ_hgrPt d) (hshift := d.hSe.hshift) (hΨ := cutQ_hΨ d) (hFc := cutQ_hFc)
    (hinj := physRoles_roleOf_coupon T R) (hPlz := cutQ_hPlz d) (hPglz := cutQ_hPlz d) (hcPz := cutQ_hcPz d)
    (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding) (par := fun _ => 0)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx) (kyE := cutEdgeKeys)
    (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := BtC G' t) (trXL := cutTrXL)
    (hcoup := physRoles_coupon_roleOf T R) (hhub := fun _ => rfl)
    (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx) (frRL := cutQFrRLc d)
    (frSh := fun _ _ _ => 0) (plainML := cutQPlainMLc d) (σc := R.σ) (secR := cutQSecRc) (hGL := cutQ_hGL d)
    refs (Set.mem_univ _) t p q hl
    (copy_inProj_cfg PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _)
    (copy_outProj_cfg₀ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _)
    (copy_outProj_cfg₁ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R) _)
    (fun i r r' => physFam_comm_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF (fun x => I.mR (PL x) i r' r)
      (fun x => I.mR (PL x) i r' r) 1 0 .copy (List.ofFn t) refs (p 0) (p (Fin.last _))
      (fun h => (I.hmCopy R h i r' r (p 0) (p (Fin.last _))).2.1))
    (fun i r r' => physFam_out_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF (fun x => I.mR (PL x) i r r')
      (fun x => I.mL (PL x) i r r') 0 1 .copy (List.ofFn t) refs (p 0) (p (Fin.last _))
      (fun h => (I.hmCopy R h i r r' (p 0) (p (Fin.last _))).2.2))
    (cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))) rfl hbb
    (fun a b' c τ' j i => (CutQSplitData.split d).hcov G' t a b' c τ' j i)
    (fun o i hne => guard_fit PRo (physRoleOf T R) I.tagTr I.lineR d.Pt d.Pt FamR (physRoles_roleOf_coupon T R)
      .copy rfl (d.hFi.hin .copy rfl) (d.hFi.hout .copy rfl) refs t p q hlaw o i hne) τ (hτ rfl)
  exact h

set_option maxHeartbeats 700000 in
open Classical in
/-- **The table of the counit at the cut is its strand matrix** at every law path, at the twist zero
(`counit_table_cut` with the grade laws `cutQ_hGL`; its phase bit part reads no tags, `cutQBtz_unphased`). -/
theorem cutQT_counit_table :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc .counit := by
  intro G' t refs p q τ hτ hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  rw [hS]
  have hlaw : fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t)
      (Fin.castAdd _ ((PRo).coupon .counit), refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) _ _
      (notPlain_role PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) .counit rfl refs)]
    exact hl
  have h := (HQ).counit_table_cut (ρ := PRo) (σ' := PσL) (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0)
    (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I)) (hσ := HS) (hlA2 := d.hlA2)
    (hlX2 := d.hlX2) (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I))
    (hrest_tog := qMultRest_tog (cutKXQ I)) (hline := cutQ_hline (I := I))
    (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G)) (hdet := cutQ_hdet (I := I) (G := G))
    (Pt := d.Pt) (crd := (CC).crd) (roleOf := physRoleOf T R) (sec := QSQ) (hub := HUB) (lineR := I.lineR)
    (Pgt := d.Pt) (Fam := FamR) (S := Set.univ) (Ψt := fun a => (PKs a).Ψ) (idx := fun a => (PKs a).idx)
    (e := I.e) (tagTr := I.tagTr) (hΨ := cutQ_hΨ d) (hFc := cutQ_hFc) (hinj := physRoles_roleOf_coupon T R)
    (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding) (par := fun _ => 0)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx) (kyE := cutEdgeKeys)
    (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := BtC G' t) (trXL := cutTrXL)
    (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx) (frRL := cutQFrRLc d)
    (frSh := fun _ _ _ => 0) (plainML := cutQPlainMLc d) (σc := R.σ) (secR := cutQSecRc) (hGL := cutQ_hGL d)
    (hgrPg := cutQ_hgrPt d)
    refs (Set.mem_univ _) t p q hl
    ((cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))).trans
      (cutQBtz_unphased d _ _ .counit trivial (p 0) (p (Fin.last _)))) rfl hbb
    (fun a b' c τ' j i => (CutQSplitData.split d).hcov G' t a b' c τ' j i)
    (fun o i hne => guard_fit PRo (physRoleOf T R) I.tagTr I.lineR d.Pt d.Pt FamR (physRoles_roleOf_coupon T R)
      .counit rfl (d.hFi.hin .counit rfl) (d.hFi.hout .counit rfl) refs t p q hlaw o i hne) τ (hτ rfl)
  exact h

set_option maxHeartbeats 700000 in
open Classical in
/-- **The table of the root at the cut is its strand matrix** at every law path, at the twist zero (`root_table_cut`
with the grade operators `gaugeGK` of the gauge and the grade law `CutRecordInputs.hGRroot` of the coupon map of the
root; its phase bit part reads no tags, `cutQBtz_unphased`). -/
theorem cutQT_root_table :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc .root := by
  intro G' t refs p q τ hτ hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  rw [hS]
  have h := (HQ).root_table_cut (ρ := PRo) (σ' := PσL) (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0)
    (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I)) (hσ := HS) (hlA2 := d.hlA2)
    (hlX2 := d.hlX2) (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I))
    (hrest_tog := qMultRest_tog (cutKXQ I)) (hline := cutQ_hline (I := I))
    (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G)) (hdet := cutQ_hdet (I := I) (G := G))
    (Pt := d.Pt) (crd := (CC).crd) (roleOf := physRoleOf T R) (sec := QSQ) (hub := HUB) (lineR := I.lineR)
    (Pgt := d.Pt) (Fam := FamR) (S := Set.univ) (Ψt := fun a => (PKs a).Ψ) (idx := fun a => (PKs a).idx)
    (e := I.e) (tagTr := I.tagTr) (hΨ := cutQ_hΨ d) (hFc := cutQ_hFc) (hinj := physRoles_roleOf_coupon T R)
    (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding) (par := fun _ => 0)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx) (kyE := cutEdgeKeys)
    (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := BtC G' t) (trXL := cutTrXL)
    (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx) (frRL := cutQFrRLc d)
    (frSh := fun _ _ _ => 0) (σc := R.σ) (secR := cutQSecRc)
    (GK := gaugeGK PRo cutTrXL I.Pp GG PσL I.grOf (cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore)))
    (GB := fun h x a b => (GG).U (.letter (PL x)) a b * tagGradeSum I.Tf I.grOf (PL x) h a b *
      ((GG).U (.letter (PL x)) a b)ᴴ)
    (hGK := gaugeGK_diag PRo cutTrXL I.Pp GG PσL I.grOf (cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore)))
    (hGKt := fun s => gaugeGK_grT PRo cutTrXL I.Pp GG PσL I.grOf
      (cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore)) _ s)
    (hGKB := gaugeGK_letterCol PRo I.tagTr I.lineR cutTrXL I.Pp GG PσL I.Tf I.grOf (· = cutL .even)
      (cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore)) _ I.tagIx (cutGaugeTagsQ I.toCutRecordCore R hμ (HQ)))
    (hroot := fun g hg a c => physFam_left_zero_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF .root
      (fun x a b => tagGradeSum I.Tf I.grOf (PL x) g a b) 0 (fun h a c => I.hGRroot R h g a c hg) [] refs₀ a c)
    refs (Set.mem_univ _) t p q hl
    ((cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))).trans
      (cutQBtz_unphased d _ _ .root trivial (p 0) (p (Fin.last _)))) rfl hbb
    (fun a b' c τ' j i => (CutQSplitData.split d).hcov G' t a b' c τ' j i) τ (hτ rfl)
  exact h

set_option maxHeartbeats 700000 in
open Classical in
/-- **The table of a line swap at the cut is its strand matrix** at every law path, at the twist zero
(`swap_table_cut` with the key block `cutQSwapU`, the lines on the index pair `(0, 0)`; its phase bit part reads no
tags, `cutQBtz_unphased`). -/
theorem cutQT_swap_table (ℓ ℓ' : LineLetter Lf.period) :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc (.swap ℓ ℓ') := by
  intro G' t refs p q τ hτ hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  rw [hS]
  have h := (HQ).swap_table_cut (ρ := PRo) (σ' := PσL) (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0)
    (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I)) (hσ := HS) (hlA2 := d.hlA2)
    (hlX2 := d.hlX2) (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I))
    (hrest_tog := qMultRest_tog (cutKXQ I)) (hline := cutQ_hline (I := I))
    (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G)) (hdet := cutQ_hdet (I := I) (G := G))
    (Pt := d.Pt) (crd := (CC).crd) (roleOf := physRoleOf T R) (sec := QSQ) (hub := HUB) (lineR := I.lineR)
    (Pgt := d.Pt) (Fam := FamR) (S := Set.univ) (Ψt := fun a => (PKs a).Ψ) (idx := fun a => (PKs a).idx)
    (e := I.e) (tagTr := I.tagTr) (hΨ := cutQ_hΨ d) (hFc := cutQ_hFc) (hinj := physRoles_roleOf_coupon T R)
    (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding) (par := fun _ => 0)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx) (kyE := cutEdgeKeys)
    (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := BtC G' t) (trXL := cutTrXL)
    (hgrL := cutQ_hgrL) (hLD := d.hSe.hLD)
    (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx)
    (frSh := fun _ _ _ => 0) (σc := R.σ) (secR := cutQSecRc) (trX := fun o l v => cutTrXL o l (I.tagTr v • l))
    (fun _ _ => rfl) ℓ ℓ' (fun _ => rfl)
    refs (Set.mem_univ _) t p q hl
    ((cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))).trans
      (cutQBtz_unphased d _ _ (.swap ℓ ℓ') trivial (p 0) (p (Fin.last _)))) rfl hbb
    (fun a b' c τ' j i => (CutQSplitData.split d).hcov G' t a b' c τ' j i) τ (hτ rfl)
  exact h

end Prem

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
