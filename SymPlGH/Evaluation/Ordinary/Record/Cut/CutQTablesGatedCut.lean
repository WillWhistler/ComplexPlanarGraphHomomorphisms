module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTFramesCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGatedUnits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTablesImplQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGuardProjCfg
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The tables of the gated roles at the cut, type Q

Section 17 (the gated roles carry the units through the implementers of their gates),
Lemmas 17.27 and 17.26, Clifford summands.

At split data of type Q at the cut the tables of the edges, the line exchanges, the even and odd fields and the odd
leaves are their strand matrices at the slot frames of the cut (`cutQ_edgeTable`, `cutQ_exchTable`,
`cutQ_evenFieldTable`, `cutQ_oddFieldTable`, `cutQ_oddLeafTable`): the tables `*_table_cut_impl` at the split data with
the implementers of the inputs (`CutRecordCore.impl`) and the unit laws of the physical family through them
(`cutQ_hFedge` …), the projectors of the readers of the guarded roles at the canonical references being the
projectors of the tags of their configurations (`edge_inProj_cfg` …) and their guarded blocks fitting the label paths
of the law (`cutQ_hfitG`).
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

section GatedTables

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

set_option maxHeartbeats 600000 in
open Classical in
/-- **The table of every edge at the cut is its strand matrix** (the field `edge` of `CutQTRoleTables`):
`edge_table_cut_impl` at the split data. -/
theorem cutQ_edgeTable (hμ : I.μ = 2) (o : Bool) :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc (.edge o) := by
  intro G' t refs p q τ hτc hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  have hcov := (CutQSplitData.split d).hcov G' t
  rw [hS] at hcov ⊢
  exact (HQ).edge_table_cut_impl
    (ρ := PRo) (σ' := PσL)
    (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0) (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I))
    (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I)) (hrest_tog := qMultRest_tog (cutKXQ I))
    (hline := cutQ_hline (I := I)) (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G))
    (hdet := cutQ_hdet (I := I) (G := G))
    (hσ := HS) (hlA2 := d.hlA2) (hlX2 := d.hlX2) (Pt := d.Pt) (crd := (CC).crd) (tg := d.tg)
    (hPt := cutQ_hPt d) (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d)
    (hub := atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) (lineR := I.lineR) (Pgt := d.Pt)
    (Fam := FamR) (S := Set.univ) (kt := tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect
      (physCode G'))) (legs := fun a => (PKs a).legs) (idx := fun a => (PKs a).idx) (e := I.e)
    (Ψt := fun a => (PKs a).Ψ) (tagTr := I.tagTr) (hgrPt := cutQ_hgrPt d) (hshift := d.hSe.hshift)
    (hΨ := fun t' a _ => congrFun (cutQ_PKs_eq d t') a)
    (hFc := fun z z' c r r' => physFam_coupon_free T R (cutPalB I.toCutPalData) PΦ (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) RdF z z' c r r')
    (hinj := physRoles_roleOf_coupon T R)
    (hPlz := fun z x t s s' h => cutQ_hPlz d z x t s s' h) (hPglz := fun z x t s s' h => cutQ_hPlz d z x t s s' h)
    (hcPz := cutQ_hcPz d) (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx)
    (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl)
      (EC) (d.uEt G') t) (trXL := cutTrXL) (hgrXL := fun b t' => cutQ_hgrXL (I := I) (G := G) b t')
    (hshiftX := cutQ_hshiftX d) (hgrL := cutQ_hgrL (I := I) (G := G)) (hcoup := physRoles_coupon_roleOf T R)
    (hhub := fun _ => rfl) (frRL := cutQFrRLc d) (frSh := fun _ _ _ => 0) (plainML := cutQPlainMLc d) (σc := R.σ)
    (secR := cutQSecRc) (Im := I.impl)
    (hcX := cutQ_hcX d) (blkXv := I.blkXv) (hblkX := d.hPtX) (b := o)
    (refs := refs) (h := Set.mem_univ _) (t := t) (p := p) (q := q) (hlawP := hl)
    (hBt := cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))) (hτ := rfl) (hbb := hbb) (hcov := hcov)
    (hP := edge_inProj_cfg PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R)
      (refConfig (List.ofFn t, List.ofFn t) refs) o)
    (hQ₀ := edge_outProj_cfg₀ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R)
      (refConfig (List.ofFn t, List.ofFn t) refs) o)
    (hF1 := fun i r r' => (cutQ_hFedge I.toCutRecordCore R hμ (HQ) o _ refs (p 0) (p (Fin.last _)) i r r').1)
    (hF2 := fun i r r' => (cutQ_hFedge I.toCutRecordCore R hμ (HQ) o _ refs (p 0) (p (Fin.last _)) i r r').2)
    (hfitG := fun o' i hne => cutQ_hfitG d _ rfl rfl refs t p q hl o' i hne) (τ := τ)

set_option maxHeartbeats 600000 in
open Classical in
/-- **The table of every line exchange at the cut is its strand matrix** (the field `exch` of `CutQTRoleTables`):
`exch_table_cut_impl` at the split data. -/
theorem cutQ_exchTable (hμ : I.μ = 2) (ℓ : LineLetter Lf.period) (o : Bool) :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc (.exch ℓ o) := by
  intro G' t refs p q τ hτc hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  have hcov := (CutQSplitData.split d).hcov G' t
  rw [hS] at hcov ⊢
  exact (HQ).exch_table_cut_impl
    (ρ := PRo) (σ' := PσL)
    (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0) (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I))
    (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I)) (hrest_tog := qMultRest_tog (cutKXQ I))
    (hline := cutQ_hline (I := I)) (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G))
    (hdet := cutQ_hdet (I := I) (G := G))
    (hσ := HS) (hlA2 := d.hlA2) (hlX2 := d.hlX2) (Pt := d.Pt) (crd := (CC).crd) (tg := d.tg)
    (hPt := cutQ_hPt d) (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d)
    (hub := atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) (lineR := I.lineR) (Pgt := d.Pt)
    (Fam := FamR) (S := Set.univ) (kt := tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect
      (physCode G'))) (legs := fun a => (PKs a).legs) (idx := fun a => (PKs a).idx) (e := I.e)
    (Ψt := fun a => (PKs a).Ψ) (tagTr := I.tagTr) (hgrPt := cutQ_hgrPt d) (hshift := d.hSe.hshift)
    (hΨ := fun t' a _ => congrFun (cutQ_PKs_eq d t') a)
    (hFc := fun z z' c r r' => physFam_coupon_free T R (cutPalB I.toCutPalData) PΦ (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) RdF z z' c r r')
    (hinj := physRoles_roleOf_coupon T R)
    (hPlz := fun z x t s s' h => cutQ_hPlz d z x t s s' h) (hPglz := fun z x t s s' h => cutQ_hPlz d z x t s s' h)
    (hcPz := cutQ_hcPz d) (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx)
    (kyE := cutEdgeKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl)
      (EC) (d.uEt G') t) (trXL := cutTrXL) (hgrXL := fun b t' => cutQ_hgrXL (I := I) (G := G) b t')
    (hshiftX := cutQ_hshiftX d) (hgrL := cutQ_hgrL (I := I) (G := G)) (hcoup := physRoles_coupon_roleOf T R)
    (hhub := fun _ => rfl) (frRL := cutQFrRLc d) (frSh := fun _ _ _ => 0) (plainML := cutQPlainMLc d) (σc := R.σ)
    (secR := cutQSecRc) (Im := I.impl)
    (hLD := d.hSe.hLD) (hcX := cutQ_hcX d) (blkXv := I.blkXv) (hblkX := d.hPtX) (ℓ := ℓ) (b := o)
    (refs := refs) (h := Set.mem_univ _) (t := t) (p := p) (q := q) (hlawP := hl)
    (hBt := cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))) (hτ := rfl) (hbb := hbb) (hcov := hcov)
    (hP := exch_inProj_cfg PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R)
      (refConfig (List.ofFn t, List.ofFn t) refs) ℓ o)
    (hQ₀ := exch_outProj_cfg₀ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R)
      (refConfig (List.ofFn t, List.ofFn t) refs) ℓ o)
    (hF1 := fun i r r' => (cutQ_hFexch I.toCutRecordCore R hμ (HQ) ℓ o _ refs (p 0) (p (Fin.last _)) i r r').1)
    (hF2 := fun i r r' => (cutQ_hFexch I.toCutRecordCore R hμ (HQ) ℓ o _ refs (p 0) (p (Fin.last _)) i r r').2)
    (hfitG := fun o' i hne => cutQ_hfitG d _ rfl rfl refs t p q hl o' i hne) (τ := τ)

set_option maxHeartbeats 750000 in
open Classical in
/-- **The table of every even field at the cut is its strand matrix** (the field `evenField` of
`CutQTRoleTables`): `evenField_table_cut_impl` at the split data, at the twist zero. -/
theorem cutQ_evenFieldTable (hμ : I.μ = 2) (r₀ : Fin Lf.period) :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc (.evenField r₀) := by
  intro G' t refs p q τ hτc hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  have hcov := (CutQSplitData.split d).hcov G' t
  rw [hS] at hcov ⊢
  obtain rfl : τ = 0 := hτc rfl
  exact (HQ).evenField_table_cut_impl
    (ρ := PRo) (σ' := PσL)
    (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0) (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I))
    (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I)) (hrest_tog := qMultRest_tog (cutKXQ I))
    (hline := cutQ_hline (I := I)) (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G))
    (hdet := cutQ_hdet (I := I) (G := G))
    (hσ := HS) (hlA2 := d.hlA2) (hlX2 := d.hlX2) (Pt := d.Pt) (crd := (CC).crd) (tg := d.tg)
    (hPt := cutQ_hPt d) (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d)
    (hub := atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) (lineR := I.lineR) (Pgt := d.Pt)
    (Fam := FamR) (S := Set.univ) (kt := tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect
      (physCode G'))) (legs := fun a => (PKs a).legs) (idx := fun a => (PKs a).idx) (e := I.e)
    (Ψt := fun a => (PKs a).Ψ) (tagTr := I.tagTr) (hgrPt := cutQ_hgrPt d) (hshift := d.hSe.hshift)
    (hΨ := fun t' a _ => congrFun (cutQ_PKs_eq d t') a)
    (hFc := fun z z' c r r' => physFam_coupon_free T R (cutPalB I.toCutPalData) PΦ (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) RdF z z' c r r')
    (hinj := physRoles_roleOf_coupon T R)
    (hPlz := fun z x t s s' h => cutQ_hPlz d z x t s s' h) (hPglz := fun z x t s s' h => cutQ_hPlz d z x t s s' h)
    (hcPz := cutQ_hcPz d) (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx)
    (kyE := cutEdgeKeys) (kyX := cutExchKeys) (kyO := CutOddKeys) (kyL := CutLeafKeys)
    (Btc := atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl)
      (EC) (d.uEt G') t) (trXL := cutTrXL) (hgrXL := fun b t' => cutQ_hgrXL (I := I) (G := G) b t')
    (hshiftX := cutQ_hshiftX d) (hgrL := cutQ_hgrL (I := I) (G := G)) (hcoup := physRoles_coupon_roleOf T R)
    (hhub := fun _ => rfl) (frRL := cutQFrRLc d) (frSh := fun _ _ _ => 0) (plainML := cutQPlainMLc d) (σc := R.σ)
    (secR := cutQSecRc) (Im := I.impl)
    (hLD := d.hSe.hLD) (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx) (r₀ := r₀)
    (refs := refs) (h := Set.mem_univ _) (t := t) (p := p) (q := q) (hlawP := hl)
    (hBt := cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))) (hτ := rfl) (hbb := hbb) (hcov := hcov)
    (hP := evenField_inProj_cfg PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R)
      (refConfig (List.ofFn t, List.ofFn t) refs) r₀)
    (hQ₀ := evenField_outProj_cfg₀ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R)
      (refConfig (List.ofFn t, List.ofFn t) refs) r₀)
    (hF1 := fun i r r' =>
      (cutQ_hFevenField I.toCutRecordCore R hμ (HQ) r₀ _ refs (p 0) (p (Fin.last _)) i r r').1)
    (hF2 := fun i r r' =>
      (cutQ_hFevenField I.toCutRecordCore R hμ (HQ) r₀ _ refs (p 0) (p (Fin.last _)) i r r').2)
    (hfitG := fun o' i hne => cutQ_hfitG d _ rfl rfl refs t p q hl o' i hne)

set_option maxHeartbeats 600000 in
open Classical in
/-- **The table of every odd field at the cut is its strand matrix** (the field `oddField` of `CutQTRoleTables`):
`oddField_table_cut_impl` at the split data. -/
theorem cutQ_oddFieldTable (hμ : I.μ = 2) (r₀ : Fin Lf.period) (o : Bool) :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc (.oddField r₀ o) := by
  intro G' t refs p q τ hτc hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  have hcov := (CutQSplitData.split d).hcov G' t
  rw [hS] at hcov ⊢
  exact (HQ).oddField_table_cut_impl
    (ρ := PRo) (σ' := PσL)
    (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0) (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I))
    (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I)) (hrest_tog := qMultRest_tog (cutKXQ I))
    (hline := cutQ_hline (I := I)) (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G))
    (hdet := cutQ_hdet (I := I) (G := G))
    (hσ := HS) (hlA2 := d.hlA2) (hlX2 := d.hlX2) (Pt := d.Pt) (crd := (CC).crd) (tg := d.tg)
    (hPt := cutQ_hPt d) (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d)
    (hub := atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) (lineR := I.lineR) (Pgt := d.Pt)
    (Fam := FamR) (S := Set.univ) (kt := tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect
      (physCode G'))) (legs := fun a => (PKs a).legs) (idx := fun a => (PKs a).idx) (e := I.e)
    (Ψt := fun a => (PKs a).Ψ) (tagTr := I.tagTr) (hgrPt := cutQ_hgrPt d) (hshift := d.hSe.hshift)
    (hΨ := fun t' a _ => congrFun (cutQ_PKs_eq d t') a)
    (hFc := fun z z' c r r' => physFam_coupon_free T R (cutPalB I.toCutPalData) PΦ (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) RdF z z' c r r')
    (hinj := physRoles_roleOf_coupon T R)
    (hPlz := fun z x t s s' h => cutQ_hPlz d z x t s s' h) (hPglz := fun z x t s s' h => cutQ_hPlz d z x t s s' h)
    (hcPz := cutQ_hcPz d) (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx)
    (kyE := cutEdgeKeys) (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyL := CutLeafKeys)
    (Btc := atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl)
      (EC) (d.uEt G') t) (trXL := cutTrXL) (hgrXL := fun b t' => cutQ_hgrXL (I := I) (G := G) b t')
    (hshiftX := cutQ_hshiftX d) (hgrL := cutQ_hgrL (I := I) (G := G)) (hcoup := physRoles_coupon_roleOf T R)
    (hhub := fun _ => rfl) (frRL := cutQFrRLc d) (frSh := fun _ _ _ => 0) (plainML := cutQPlainMLc d) (σc := R.σ)
    (secR := cutQSecRc) (Im := I.impl)
    (hLD := d.hSe.hLD) (hcX := cutQ_hcX d) (blkXv := I.blkXv) (hblkX := d.hPtX) (r₀ := r₀) (b := o)
    (refs := refs) (h := Set.mem_univ _) (t := t) (p := p) (q := q) (hlawP := hl)
    (hBt := cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))) (hτ := rfl) (hbb := hbb) (hcov := hcov)
    (hP := oddField_inProj_cfg PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R)
      (refConfig (List.ofFn t, List.ofFn t) refs) r₀ o)
    (hQ₀ := oddField_outProj_cfg₀ PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R)
      (refConfig (List.ofFn t, List.ofFn t) refs) r₀ o)
    (hF1 := fun i r r' =>
      (cutQ_hFoddField I.toCutRecordCore R hμ (HQ) r₀ o _ refs (p 0) (p (Fin.last _)) i r r').1)
    (hF2 := fun i r r' =>
      (cutQ_hFoddField I.toCutRecordCore R hμ (HQ) r₀ o _ refs (p 0) (p (Fin.last _)) i r r').2)
    (hfitG := fun o' i hne => cutQ_hfitG d _ rfl rfl refs t p q hl o' i hne) (τ := τ)

set_option maxHeartbeats 600000 in
open Classical in
/-- **The table of every odd leaf at the cut is its strand matrix** (the field `oddLeaf` of `CutQTRoleTables`):
`oddLeaf_table_cut_impl` at the split data. -/
theorem cutQ_oddLeafTable (hμ : I.μ = 2) (r₀ : Fin Lf.period) (o : Bool) :
    CutQTRoleTable d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc (.oddLeaf r₀ o) := by
  intro G' t refs p q τ hτc hl
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  have hcov := (CutQSplitData.split d).hcov G' t
  rw [hS] at hcov ⊢
  exact (HQ).oddLeaf_table_cut_impl
    (ρ := PRo) (σ' := PσL)
    (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0) (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I))
    (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I)) (hrest_tog := qMultRest_tog (cutKXQ I))
    (hline := cutQ_hline (I := I)) (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G))
    (hdet := cutQ_hdet (I := I) (G := G))
    (hσ := HS) (hlA2 := d.hlA2) (hlX2 := d.hlX2) (Pt := d.Pt) (crd := (CC).crd) (tg := d.tg)
    (hPt := cutQ_hPt d) (roleOf := physRoleOf T R) (sec := QSQ) (hsec := cutQ_hsec d)
    (hub := atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) (lineR := I.lineR) (Pgt := d.Pt)
    (Fam := FamR) (S := Set.univ) (kt := tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect
      (physCode G'))) (legs := fun a => (PKs a).legs) (idx := fun a => (PKs a).idx) (e := I.e)
    (Ψt := fun a => (PKs a).Ψ) (tagTr := I.tagTr) (hgrPt := cutQ_hgrPt d) (hshift := d.hSe.hshift)
    (hΨ := fun t' a _ => congrFun (cutQ_PKs_eq d t') a)
    (hFc := fun z z' c r r' => physFam_coupon_free T R (cutPalB I.toCutPalData) PΦ (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) RdF z z' c r r')
    (hinj := physRoles_roleOf_coupon T R)
    (hPlz := fun z x t s s' h => cutQ_hPlz d z x t s s' h) (hPglz := fun z x t s s' h => cutQ_hPlz d z x t s s' h)
    (hcPz := cutQ_hcPz d) (hcPgz := cutQ_hcPz d) (Btz := cutQBtz d) (τz := cutQτz d) (κ := R.L.complexEmbedding)
    (swapU := cutQSwapU d) (blockU := cutQBlockU d) (lineIdx := cutQLineIdx)
    (kyE := cutEdgeKeys) (kyX := cutExchKeys) (kyEv := CutEvenKeys) (kyO := CutOddKeys)
    (Btc := atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl)
      (EC) (d.uEt G') t) (trXL := cutTrXL) (hgrXL := fun b t' => cutQ_hgrXL (I := I) (G := G) b t')
    (hshiftX := cutQ_hshiftX d) (hgrL := cutQ_hgrL (I := I) (G := G)) (hcoup := physRoles_coupon_roleOf T R)
    (hhub := fun _ => rfl) (frRL := cutQFrRLc d) (frSh := fun _ _ _ => 0) (plainML := cutQPlainMLc d) (σc := R.σ)
    (secR := cutQSecRc) (Im := I.impl)
    (hLD := d.hSe.hLD) (hcX := cutQ_hcX d) (blkXv := I.blkXv) (hblkX := d.hPtX) (r₀ := r₀) (b := o)
    (refs := refs) (h := Set.mem_univ _) (t := t) (p := p) (q := q) (hlawP := hl)
    (hBt := cutQ_hBt d G' t _ refs (p 0) (p (Fin.last _))) (hτ := rfl) (hbb := hbb) (hcov := hcov)
    (hP := oddLeaf_inProj_cfg PRo (physRoleOf T R) d.Pt d.Pt (physRoles_roleOf_coupon T R)
      (refConfig (List.ofFn t, List.ofFn t) refs) r₀ o)
    (hF1 := fun i r r' => cutQ_hFoddLeaf I.toCutRecordCore R hμ (HQ) r₀ o _ refs (p 0) (p (Fin.last _)) i r r')
    (hfitG := fun o' i hne => cutQ_hfitG d _ rfl rfl refs t p q hl o' i hne) (τ := τ)

end GatedTables

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
