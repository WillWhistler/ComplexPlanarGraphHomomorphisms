module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysLiveFam
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CfgBlkTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The fibre family at the cut vanishes off the live coordinates, type Q

See Lemma 17.27.

At the cut the read projections `RP` absorb the maps of the coupons on both sides (`hgRP`, `physGC_wordProj`) and the
components of the controlled projectors (`hRQP`, `cut_comp_absorb`, also after the scale, `cut_compl_absorb`); in a
coherent matrix-unit gauge of type Q the read projection of a typed `X` is the projection onto its live coordinates
(`projX`), so the fibres of the read projections live on live coordinates (`cut_recProj_live`). Hence the fibre family
of the configured data vanishes off the tuples of live letters (`cut_hliveQ`, the field `hlive` of `CutQSplit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

open scoped Notation.PRo Notation.PσL

variable {K₀ : ℕ}
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin K₀}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ} {Mq : QMultCoords K₀}
  (hμ : I.μ = 2)
  (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
    (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX
    Mq)

open scoped Notation.GG_3

set_option hygiene false in
local notation "PΦ" => ((I.Pp.gauge GG).fibre)

set_option hygiene false in
local notation "PC" => (CodeFibre.gauge I.Pp GG I.C)

/-- The read projections of the letters, as maps of the palette of the assembly. -/
abbrev cutRPB (x : Fin (physTables T R).letters) :
    Mat (cutPalB I.toCutPalData).dim (.letter (someL PσL x)) (.letter (someL PσL x)) :=
  I.toCutPalData.RP x

/-- A map absorbed by word maps on both sides stays absorbed when carried to equal words. -/
theorem listCast_mat_absorb {n : ℕ} (σ : Fin n → PLetter Lf.period)
    (Mx : ∀ x : Fin n, Mat (cutPalB I.toCutPalData).dim (.letter (σ x)) (.letter (σ x)))
    {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (A : Mat (cutPalB I.toCutPalData).dim (ofList σ u) (ofList σ v))
    (hA : A * wordMapOf σ Mx u = A ∧ wordMapOf σ Mx v * A = A) :
    listCast (X := fun u v => Mat (cutPalB I.toCutPalData).dim (ofList σ u) (ofList σ v)) hu hv A *
        wordMapOf σ Mx u' =
      listCast (X := fun u v => Mat (cutPalB I.toCutPalData).dim (ofList σ u) (ofList σ v)) hu hv A ∧
    wordMapOf σ Mx v' * listCast (X := fun u v => Mat (cutPalB I.toCutPalData).dim (ofList σ u) (ofList σ v)) hu hv A =
      listCast (X := fun u v => Mat (cutPalB I.toCutPalData).dim (ofList σ u) (ofList σ v)) hu hv A := by
  subst hu hv
  exact hA

/-- **The maps of the coupons at the atoms are absorbed by the read projections on both sides** (`hgRP`). -/
theorem physGC_wordProj (a : RefAtom (withReaders (physTables T R).signature)) :
    physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) a *
        wordMapOf (someL PσL) (cutRPB I R) ((withReaders (physTables T R).signature).input a.1) =
      physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) a ∧
    wordMapOf (someL PσL) (cutRPB I R) ((withReaders (physTables T R).signature).output a.1) *
        physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) a =
      physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) a := by
  obtain ⟨k, r⟩ := a
  induction k using Fin.addCases with
  | left c =>
    by_cases h : RoleParity (physRoleOf T R c)
    · have e : physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (Fin.castAdd _ c, r) =
          listCast (X := fun u v => Mat (cutPalB I.toCutPalData).dim (ofList (someL PσL) u) (ofList (someL PσL) v))
            (withReaders_input_coupon (physTables T R).signature c).symm
            (withReaders_output_coupon (physTables T R).signature c).symm (gRZ T R I.Z c h) :=
        couponAtomMap_coupon (physLetterT T R) _ (gRZ T R I.Z) c h r
      have e1 : gRZ T R I.Z c h * wordMapOf (someL PσL) I.toCutPalData.RP ((physTables T R).signature.input c) =
          gRZ T R I.Z c h := by
        rw [gRZ_eq_gRZf T R I.Z c h]
        exact (I.toCutPalData.hgRP c h).1
      have e2 : wordMapOf (someL PσL) I.toCutPalData.RP ((physTables T R).signature.output c) * gRZ T R I.Z c h =
          gRZ T R I.Z c h := by
        rw [gRZ_eq_gRZf T R I.Z c h]
        exact (I.toCutPalData.hgRP c h).2
      rw [e]
      exact listCast_mat_absorb I (someL PσL) (cutRPB I R) _ _ _ ⟨e1, e2⟩
    · have e : physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (Fin.castAdd _ c, r) = 0 := by
        simp only [physGC, couponAtomMap, Fin.addCases_left, h, ↓reduceDIte]
      rw [e]
      exact ⟨Matrix.zero_mul _, Matrix.mul_zero _⟩
  | right x =>
    have e : physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (Fin.natAdd _ x, r) = 0 := by
      unfold physGC couponAtomMap
      rw [Fin.addCases_right]
    rw [e]
    exact ⟨Matrix.zero_mul _, Matrix.mul_zero _⟩

set_option maxHeartbeats 330000 in
/-- **The fibres of the maps of the coupons at the atoms are absorbed by the fibres of the read projections** in every
fibre of the palette of the assembly. -/
theorem physGC_map_wordProj {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB I.toCutPalData).dim W W)}
    (Φ : LabelledSuperFibre (cutPalB I.toCutPalData) I.J₀ line neutral evenSort reader)
    (a : RefAtom (withReaders (physTables T R).signature)) (b c : I.J₀) :
    Φ.map ⟨wordMapOf (someL PσL) (cutRPB I R) ((withReaders (physTables T R).signature).output a.1),
        wordMapOf_mem (cutPalB I.toCutPalData) (someL PσL) (cutRPB I R) (fun x => I.toCutPalData.RP_memB x) _⟩ b c *
        Φ.map ⟨physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) a,
          couponAtomMap_mem (F := cutPalB I.toCutPalData) (physLetterT T R) _ (gRZ T R I.Z)
            (fun c h => (gRZ_rRealB I.toCutPalData T R c h).mem) a⟩ b c =
      Φ.map ⟨physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) a,
          couponAtomMap_mem (F := cutPalB I.toCutPalData) (physLetterT T R) _ (gRZ T R I.Z)
            (fun c h => (gRZ_rRealB I.toCutPalData T R c h).mem) a⟩ b c ∧
    Φ.map ⟨physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) a,
          couponAtomMap_mem (F := cutPalB I.toCutPalData) (physLetterT T R) _ (gRZ T R I.Z)
            (fun c h => (gRZ_rRealB I.toCutPalData T R c h).mem) a⟩ b c *
        Φ.map ⟨wordMapOf (someL PσL) (cutRPB I R) ((withReaders (physTables T R).signature).input a.1),
          wordMapOf_mem (cutPalB I.toCutPalData) (someL PσL) (cutRPB I R) (fun x => I.toCutPalData.RP_memB x) _⟩ b c =
      Φ.map ⟨physGC T R (cutPalB I.toCutPalData) (gRZ T R I.Z) a,
          couponAtomMap_mem (F := cutPalB I.toCutPalData) (physLetterT T R) _ (gRZ T R I.Z)
            (fun c h => (gRZ_rRealB I.toCutPalData T R c h).mem) a⟩ b c :=
  ⟨(Φ.map_comp _ _ b c).symm.trans (congrArg (fun A => Φ.map A b c) (Subtype.ext (physGC_wordProj I R a).2)),
    (Φ.map_comp _ _ b c).symm.trans (congrArg (fun A => Φ.map A b c) (Subtype.ext (physGC_wordProj I R a).1))⟩

/-- **The components of the controlled projectors are absorbed by the read projections in the gauge.** -/
theorem cut_comp_absorb (x : Fin (physTables T R).letters) (j : Fin I.Dp) (b c : I.J₀) :
    codeCompOf PC ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ b c j * (PΦ).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c =
        codeCompOf PC ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ b c j ∧
      (PΦ).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c * codeCompOf PC ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ b c j =
        codeCompOf PC ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ b c j := by
  have hj : j = I.e (I.e.symm j) := (I.e.apply_symm_apply j).symm
  rw [hj]
  exact codeCompOf_gauge_absorb I.Pp GG I.C ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c _ _ (I.hRQP x (I.e.symm j) b c)

/-- **The components of the scaled controlled projectors are absorbed by the read projections in the gauge.** -/
theorem cut_compl_absorb (x : Fin (physTables T R).letters) (j : Fin I.Dp) (b c : I.J₀) :
    codeCompOf PC ⟨I.toCutPalData.RQl x, I.toCutPalData.RQl_memB x⟩ b c j *
          (PΦ).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c =
        codeCompOf PC ⟨I.toCutPalData.RQl x, I.toCutPalData.RQl_memB x⟩ b c j ∧
      (PΦ).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c *
          codeCompOf PC ⟨I.toCutPalData.RQl x, I.toCutPalData.RQl_memB x⟩ b c j =
        codeCompOf PC ⟨I.toCutPalData.RQl x, I.toCutPalData.RQl_memB x⟩ b c j := by
  have hj : j = I.e (I.e.symm j) := (I.e.apply_symm_apply j).symm
  rw [hj]
  refine codeCompOf_gauge_absorb I.Pp GG I.C ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c _ _ ?_
  erw [I.comp_RQl x b c (I.e (I.e.symm j))]
  rw [Matrix.smul_mul, Matrix.mul_smul, (I.hRQP x (I.e.symm j) b c).1, (I.hRQP x (I.e.symm j) b c).2]
  exact ⟨rfl, rfl⟩

/-- On a letter other than a typed `X` every coordinate of the gauge is live. -/
theorem liveY_of_not_odd (y : PLetter Lf.period) (hy : ∀ o, y ≠ letterX PRo PσL o) (l m : I.J₀)
    (i : I.Rg.Idx (.letter y) l m) : CutGaugeQ.liveY (ρ := PRo) PσL (liveX := liveX) y l m i = true := by
  unfold CutGaugeQ.liveY mergeAX
  split_ifs with hA hT hF
  · subst hA
    rfl
  · exact absurd hT (hy true)
  · exact absurd hF (hy false)
  · rfl

/-- **The fibres of the read projections in a gauge of type Q live on live coordinates** (`projX`). -/
theorem cut_recProj_live (x : Fin (physTables T R).letters) (t t' : Fin (pdim PΦ (someL PσL) x))
    (h : recProj PΦ PσL (fun x b c => (PΦ).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) x t t' ≠ 0) :
    hQ.LiveKG PRo PσL x t ∧ hQ.LiveKG PRo PσL x t' := by
  have hσ : Function.Injective PσL := (compiledLetterIdx Lf.period).symm.injective
  refine readerKron_listEndFib_prop T R (cutPalB I.toCutPalData) I.Pp GG x _
    (fun s => hQ.LiveKG PRo PσL x s) (fun b c i j hij => ?_) t t' h
  have key : ∀ y : TotW (PΦ) (.letter (someL PσL x)), hQ.LiveKG PRo PσL x (totEquiv (PΦ) (someL PσL) x y) =
      (CutGaugeQ.liveY (ρ := PRo) PσL (liveX := liveX) (someL PσL x) y.1.1 y.1.2 y.2 = true) := fun y =>
    congrArg (fun z : TotW I.Pp.fibre (.letter (someL PσL x)) =>
      CutGaugeQ.liveY (ρ := PRo) PσL (liveX := liveX) (someL PσL x) z.1.1 z.1.2 z.2 = true)
      ((totEquiv I.Pp.fibre (someL PσL) x).symm_apply_apply y)
  show hQ.LiveKG PRo PσL x (totEquiv (PΦ) (someL PσL) x ⟨(b, c), i⟩) ∧
    hQ.LiveKG PRo PσL x (totEquiv (PΦ) (someL PσL) x ⟨(b, c), j⟩)
  rw [key, key]
  by_cases hx : ∃ o, x = (PRo).letter (.odd o)
  · obtain ⟨o, rfl⟩ := hx
    have hP := hQ.projX o b c
    have hij' : (V (letterX PRo PσL o) b c * I.readProjL R (.odd o) b c * (V (letterX PRo PσL o) b c)ᴴ) i j ≠ 0 :=
      hij
    rw [hP] at hij'
    by_cases hij2 : i = j
    · subst hij2
      rw [diagonal_apply_eq] at hij'
      have hl : liveX o b c i = true := by
        by_contra hl
        simp [hl] at hij'
      have hm := congrFun (congrFun (congrFun
        (mergeAX_X PRo PσL (fun _ _ _ => true) liveX true hσ o) b) c) i
      exact ⟨hm.trans hl, hm.trans hl⟩
    · rw [diagonal_apply_ne _ hij2] at hij'
      exact absurd rfl hij'
  · have hy : ∀ o, someL PσL x ≠ letterX PRo PσL o := fun o e => hx ⟨o, hσ (Option.some.inj e)⟩
    exact ⟨liveY_of_not_odd I R _ hy b c i, liveY_of_not_odd I R _ hy b c j⟩

/-- **The fibre family of the configured data at the cut vanishes off the tuples of live letters** (the field `hlive` of
`CutQSplit`), for readers `rdℓ` whose components are absorbed by the read projections in the gauge (`hrd`; the
controlled projectors and their scaled forms, `cut_comp_absorb`, `cut_compl_absorb`). -/
theorem cut_hliveQ
    (rdℓ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim (.letter (someL PσL x))
      (.tensor codeLetter (.letter (someL PσL x))))
    (hrdℓ : ∀ x, RReal (F := cutPalB I.toCutPalData) (rdℓ x))
    (hrd : ∀ x (j : Fin I.Dp) (b c : I.J₀),
      (PΦ).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c * codeCompOf PC ⟨rdℓ x, (hrdℓ x).mem⟩ b c j =
          codeCompOf PC ⟨rdℓ x, (hrdℓ x).mem⟩ b c j ∧
        codeCompOf PC ⟨rdℓ x, (hrdℓ x).mem⟩ b c j * (PΦ).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c =
          codeCompOf PC ⟨rdℓ x, (hrdℓ x).mem⟩ b c j)
    (G : NonemptyConnectedPublicGraphInput)
    (t : Fin (tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect (physCode G))) → Fin I.D)
    (a : RefAtom (withReaders (physTables T R).signature)) (b c : I.J₀)
    (j : WordIdx (pdim (PΦ) (someL PσL)) ((withReaders (physTables T R).signature).output a.1))
    (i : WordIdx (pdim (PΦ) (someL PσL)) ((withReaders (physTables T R).signature).input a.1))
    (h : ¬ AllLive (fullCoords (PΦ) (someL PσL)) (hQ.LiveKG PRo PσL)
        ((withReaders (physTables T R).signature).output a.1) j ∨
      ¬ AllLive (fullCoords (PΦ) (someL PσL)) (hQ.LiveKG PRo PσL)
        ((withReaders (physTables T R).signature).input a.1) i) :
    physKFam T R (cutPalB I.toCutPalData) I.Pp GG PC (cutOpsB I.toCutPalData) I.hO.gauge I.toCutPalData.RQl
      (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) (gRZ T R I.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB (pd := I.toCutPalData)) rdℓ hrdℓ I.e G t a b c j i = 0 := by
  have hQc : ∀ x (j : Fin I.Dp) (b c : I.J₀), IsSortT PRo x →
      Commute ((PΦ).map ⟨cutRPB I R x, I.toCutPalData.RP_memB x⟩ b c)
        (codeCompOf PC ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c j) := fun x j b c _ =>
    (cut_compl_absorb I R hQ x j b c).2.trans (cut_compl_absorb I R hQ x j b c).1.symm
  refine physKFam_eq_zero_of_dead T R (cutPalB I.toCutPalData) I.Pp GG PC (cutOpsB I.toCutPalData) I.hO.gauge
    I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) (gRZ T R I.Z)
    (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB (pd := I.toCutPalData)) rdℓ hrdℓ I.e (cutRPB I R)
    (fun x => I.toCutPalData.RP_memB x) (hQ.LiveKG PRo PσL) (fun x t t' h => cut_recProj_live I R hQ x t t' h)
    hQc hQc (fun a b c => ?_) (fun a b c => ?_) hrd G t a b c j i h
  · exact (physGC_map_wordProj I R (PΦ) a b c).1
  · exact (physGC_map_wordProj I R (PΦ) a b c).2

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
