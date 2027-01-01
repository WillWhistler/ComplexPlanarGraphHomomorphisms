module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQBlockReaderPrem
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTSlotFramesOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQEpsC
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeSlotFacts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGuardProjCfg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QSecSlotsQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QHubSecRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QKeyLinkQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutTagComm
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QRoleTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutCupGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The tables of the roles of the T-frame of type Q at the cut: the shared premises

See Section 17.

The letters of the roles at the cut are read off by keys from the sector-blind matrix parts `cutQBl` of the configured
family at the tag lists, with the bit parts `cutQBtz` and the twists `cutQτz`. The bit part of the split of the split
data at an atom is the bit part at the canonical configuration of its references (`cutQ_hBt`): the phase bit part of
an atom reads it only through its coupon, its edge bits and its configuration (`atomLinE_congr`, `CutQSplitData.huC`,
`refConfig_cfgList`); so is its twist (`cutQ_hτ`).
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

section Canon

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Kc : KronCoords T.letters J₀} (C : QCoordsK Kc)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  {D : ℕ} [NeZero D] (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (εC : ∀ k : Fin (withReaders T.signature).coupons, Config D → J₀ → J₀ → SecAtom ρ (k, qNoRefs))
  {kt : ℕ} (uEt : (Fin kt → Fin D) → RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2)

/-- **The phase bit part of an atom is the phase bit part at the canonical configuration of its references** when
its edge bits are read off its configuration (`huC`): the phase bit part reads the atom only through its coupon, its
edge bits (`atomLinE_congr`) and its configuration (`refConfig_cfgList`). -/
theorem atomBtC_eq_canon (huC : ∀ t (a : RefAtom (withReaders T.signature)) b d,
    uEt t a b d = uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b d)
    (t : Fin kt → Fin D) (c : Fin (withReaders T.signature).coupons) (r : TagRefs) (b d : J₀) :
    atomBtC ρ rS C roleOf hcoup offK εC uEt t (c, r) b d =
      atomBtE ρ rS C roleOf hcoup (tOε ρ) (tIε ρ) (fun a => offK a.1)
        (fun a' b' c' => uC a'.1 (refConfig (cfgList (refConfig (List.ofFn t, List.ofFn t) r),
          cfgList (refConfig (List.ofFn t, List.ofFn t) r)) a'.2) b' c')
        ⟨(c, refs₀), εC c (refConfig (cfgList (refConfig (List.ofFn t, List.ofFn t) r),
          cfgList (refConfig (List.ofFn t, List.ofFn t) r)) refs₀) b d⟩ b d := by
  unfold atomBtC atomBtE εAt
  simp only
  rw [atomLinE_congr ρ rS roleOf hcoup (fun a' => uEt t a' b d)
    (fun a' => uC a'.1 (refConfig (cfgList (refConfig (List.ofFn t, List.ofFn t) r),
      cfgList (refConfig (List.ofFn t, List.ofFn t) r)) a'.2) b d) c r refs₀ (huC t (c, r) b d)]
  rfl

end Canon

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

open scoped Notation.QCQ Notation.QSQ Notation.QSA Notation.SA_CFz Notation.PEx_2 Notation.CC

set_option hygiene false in
local notation "PtQ" => (gaugePt PRo I.Pp GG PσL (cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore)) I.tagIx
  (physPtX T R (cutPalB I.toCutPalData) I.Pp GG I.C I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e))

open Classical in
/-- **The sector-blind matrix parts of the configured family at the cut** at a tag list: the configured family of the
projectors `Pt` of the tags with the bit parts `cutQBtz` and the twists `cutQτz`. -/
def cutQBl (z : List (Fin I.D)) : ∀ a : RefAtom PSig, I.J₀ → I.J₀ →
    Matrix (WordIdx (QCQ).dim₀ ((PSig).output a.1)) (WordIdx (QCQ).dim₀ ((PSig).input a.1)) ℂ :=
  qBlindBl PRo (physRoleOf T R) PΦ PσL d.Pt d.Pt FamR ((HQ).LiveKG PRo PσL) (cutQBtz d) (cutQτz d) z

open Classical in
/-- **The bit part of the split at an atom is the bit part at the canonical configuration of its references**: the
phase bit part reads the atom only through its coupon, its edge bits (`CutQSplitData.huC`) and the configuration of
its references (`refConfig_cfgList`). -/
theorem cutQ_hBt (G' : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G')) → Fin I.D)
    (c : Fin (PSig).coupons) (refs : TagRefs) (b e : I.J₀) :
    ((CutQSplitData.split d).Sq G' t).Bt (c, refs) b e =
      cutQBtz d (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)) (c, refs₀) b e := by
  show atomBtC PRo d.rS (CC).Cq (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl)
    (cutQεC I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC) (d.uEt G') t (c, refs) b e = _
  have h := atomBtC_eq_canon PRo d.rS (CC).Cq (physRoleOf T R) (physRoles_coupon_roleOf T R)
    (physLineOff T R I.lineR d.gl) d.uC (cutQεC I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC)
    (d.uEt G') (d.huC G') t c refs b e
  exact h

/-- **The projectors of the tags of the split data are those of the gauge** (`CutQFibLaws.hPj`, `cutPhysPjQ`). -/
theorem cutQ_Pt_eq : d.Pt = PtQ := by
  funext x v
  have h := (d.hFi.hPj (fun _ : Fin 1 => v)).symm.trans (cutPhysPjQ I.toCutRecordCore R hμ (HQ) (fun _ : Fin 1 => v))
  have h2 := congrFun (congrFun h x) 0
  simpa only [ptAt, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero] using h2

/-- **The projectors of the tags keep the labels** at every tag list (`physPj_labels` through `CutQFibLaws.hPj`). -/
theorem cutQ_hPlz (z : List (Fin I.D)) (x : Fin (physTables T R).letters) (t : ℕ)
    (s s' : Fin (pdim PΦ PL x)) (h : ptAt PΦ PL d.Pt z x t s s' ≠ 0) :
    coordLabels PΦ PL x s = coordLabels PΦ PL x s' := by
  have e := d.hFi.hPj z.get
  rw [List.ofFn_get] at e
  rw [← e] at h
  exact physPj_labels T R (cutPalB I.toCutPalData) PΦ PC I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e z.get x
    t s s' h

/-- **The fibre family of the configured data is the family configured by the projectors of the tags** at every atom
(the hypothesis `hΨ` of the tables at the cut, with `S` all atoms). -/
theorem cutQ_hΨ {kt : ℕ} (t : Fin kt → Fin I.D) (a : RefAtom PSig) (_ : a ∈ (Set.univ : Set (RefAtom PSig))) :
    (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) I.e t (PKs a).idx) =
      cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL d.Pt (List.ofFn t)) (ptAt PΦ PL d.Pt (List.ofFn t))
        (FamR (List.ofFn t)) a :=
  congrFun (cutQ_PKs_eq d t) a

/-- **The fibre family of a coupon reads no tags** (the hypothesis `hFc` of the tables at the cut). -/
theorem cutQ_hFc (z z' : List (Fin I.D)) (c : Fin (physTables T R).signature.coupons) (r r' : TagRefs) :
    FamR z (Fin.castAdd (physTables T R).letters c, r) = FamR z' (Fin.castAdd (physTables T R).letters c, r') :=
  physFam_coupon_free T R (cutPalB I.toCutPalData) PΦ (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) RdF
    z z' c r r'

/-- **The grades of the gauge at the cut**: the grade of the tag on `A`, the transition of the frame between the labels
on the typed `X`, the unit on a line (`gaugeGr` at the families `cutFam` of the gauge). -/
def cutQGrd : ∀ x (l l' : I.J₀), I.Rg.Idx (.letter (someL PσL x)) l l' → I.Gl :=
  gaugeGr PRo cutTrXL I.Pp GG PσL I.grOf (cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore))

/-- The grade of a strand index at the cut is the grade of its family value. -/
theorem cutQGrd_A (l m : I.J₀) (c : I.Rg.Idx (.letter (cutL .even)) l m) :
    cutQGrd (I := I) (G := G) ((PRo).letter .even) l m c = I.grOf _ (G.famA l m c) :=
  (gaugeGr_sort PRo cutTrXL I.Pp GG PσL I.grOf (cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore))
    (isSortT_even PRo) (letter_odd_ne_even PRo) l m c).trans
    (congrArg (I.grOf _) (congrFun (congrFun (congrFun (cutFam_A PRo PσL G.famA (cutDflt I.toCutRecordCore)) l) m) c))

/-- The grade of an odd letter index at the cut is the transport `cutTrXL b l m`. -/
theorem cutQGrd_X (b : Bool) (l m : I.J₀) (c : I.Rg.Idx (.letter (cutL (.odd b))) l m) :
    cutQGrd (I := I) (G := G) ((PRo).letter (.odd b)) l m c = cutTrXL b l m :=
  gaugeGr_odd PRo cutTrXL I.Pp GG PσL I.grOf (cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore)) b l m c

/-- The line letters have at most one coordinate at a pair of labels at the cut. -/
theorem cutQ_hline (ℓ : LineLetter Lf.period) (l l' : I.J₀) :
    Subsingleton (I.Rg.Idx (.letter (someL PσL ((PRo).letter (CompiledLetter.ofLine ℓ)))) l l') :=
  Fintype.card_le_one_iff_subsingleton.mp ((I.hlines ℓ l l').trans_le (by split <;> omega))

/-- Strand indices with the same family value have the same grade. -/
theorem cutQ_hgrA (l m : I.J₀) (c c' : I.Rg.Idx (.letter (cutL .even)) l m) (h : G.famA l m c = G.famA l m c') :
    cutQGrd (I := I) (G := G) ((PRo).letter .even) l m c = cutQGrd (I := I) (G := G) ((PRo).letter .even) l m c' :=
  (cutQGrd_A l m c).trans ((congrArg (I.grOf _) h).trans (cutQGrd_A l m c').symm)

/-- All indices of an odd letter between two labels have the same grade at the cut. -/
theorem cutQ_hgrX (b : Bool) (l m : I.J₀) (c c' : I.Rg.Idx (.letter (cutL (.odd b))) l m) :
    cutQGrd (I := I) (G := G) ((PRo).letter (.odd b)) l m c =
      cutQGrd (I := I) (G := G) ((PRo).letter (.odd b)) l m c' :=
  (cutQGrd_X b l m c).trans (cutQGrd_X b l m c').symm

/-- **The grade of a coordinate at the cut determines its second label from its first.** -/
theorem cutQ_hdet (x : Fin (physTables T R).letters) (l l₁ l₂ : I.J₀) (i : I.Rg.Idx (.letter (someL PσL x)) l l₁)
    (j : I.Rg.Idx (.letter (someL PσL x)) l l₂)
    (hg : cutQGrd (I := I) (G := G) x l l₁ i = cutQGrd (I := I) (G := G) x l l₂ j) : l₁ = l₂ := by
  have hnz : ∀ l m (c : I.Rg.Idx (.letter (cutL .even)) l m), I.Tf (cutL .even) (G.famA l m c) l m ≠ 0 := by
    intro l m c h0
    have e := congrFun (congrFun ((HQ).diag_a (G.famA l m c) l m) c) c
    erw [h0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, Matrix.diagonal_apply_eq] at e
    split at e
    · exact zero_ne_one e
    · exact absurd rfl ‹¬_›
  by_cases hx : IsSortT PRo x
  · rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
    · have hg' := (cutQGrd_A l l₁ i).symm.trans (hg.trans (cutQGrd_A l l₂ j))
      rw [I.TF.shift _ rfl _ l l₁ (hnz l l₁ i), I.TF.shift _ rfl _ l l₂ (hnz l l₂ j), hg']
    · have hg := (cutQGrd_X o l l₁ i).symm.trans (hg.trans (cutQGrd_X o l l₂ j))
      exact (cutTrXL_smul o (I.hxShift o l l₁ i)).symm.trans ((congrArg (· • l) hg).trans
        (cutTrXL_smul o (I.hxShift o l l₂ j)))
  · obtain ⟨ℓ, rfl⟩ : ∃ ℓ : LineLetter Lf.period, (PRo).letter (CompiledLetter.ofLine ℓ) = x := by
      by_contra hne
      exact hx (fun ℓ h => hne ⟨ℓ, h⟩)
    have h1 := I.hlines ℓ l l₁
    have h2 := I.hlines ℓ l l₂
    have e1 : l₁ = I.lineR ℓ l := by
      by_contra hne
      rw [ite_eq_right hne] at h1
      exact absurd h1 (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨i⟩))
    have e2 : l₂ = I.lineR ℓ l := by
      by_contra hne
      rw [ite_eq_right hne] at h2
      exact absurd h2 (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨j⟩))
    rw [e1, e2]

/-- **The first multiplicity number of the gauge at the cut.** -/
def cutQm₀ : Fin (2 * (2 * (2 * cutKXQ I))) :=
  ⟨0, by have := NeZero.pos (cutKXQ I); omega⟩

set_option hygiene false in
local notation "QTc" => ((HQ).qTuples PRo PσL (I.tagIx (compiledLetterIdx Lf.period .even) 0) (cutQm₀ (I := I))
  (qMultRest (cutKXQ I)) (cutQGrd (I := I) (G := G)) d.hlA2 d.hlX2 HS
  (qMultRest_inj (cutKXQ I)) (qMultRest_tog (cutKXQ I)) (cutQ_hline (I := I))
  (cutQ_hgrA (I := I) (G := G)) (cutQ_hgrX (I := I) (G := G)) (cutQ_hdet (I := I) (G := G)))

attribute [local instance] cutQ_blk_nonempty

/-- **The sectors of the typed `X` are kept by the slot moves** (the hypothesis `hsec` of the tables at the cut). -/
theorem cutQ_hsec (b : Bool) (x : Fin (physTables T R).letters) (h : ActsT PRo x)
    (m : Fin ((QCQ).dim₀ x)) (r : Fin I.B) :
    (QSQ) x (((HQ).slotQ HS d.hlA2 d.hlX2 b x h).set m r) = (QSQ) x m :=
  (HQ).qSecQ_slotQ_set HS d.hlA2 d.hlX2 b x h m r

/-- **The projector of a tag on `A` holds the coordinates of the tag** in the families of the gauge (the hypothesis
`hPt` of the tables at the cut, from `CutQSecLaws.hPtA`). -/
theorem cutQ_hPt (v : Fin I.D) (t : Fin (pdim PΦ PL ((PRo).letter .even)))
    (h : InSupp (d.Pt ((PRo).letter .even) v) t) :
    Option.map Prod.fst (coreT I.Pp GG PσL
      (mergeAX PRo PσL (fun l m c => some (G.famA l m c, G.multA l m c)) (fun _ _ _ _ => none) none)
      (mergeAX PRo PσL (fun l m c => I.blkOf (G.famA l m c)) G.blkX (Classical.arbitrary (I.Blk × I.Blk)))
      (mergeAX PRo PσL (fun _ _ _ => Fin.last _) (fun b l m c => (G.multX b l m c).castSucc) (Fin.last _))
      _ t).2.1 = some (d.tg v) := by
  obtain ⟨⟨p, c⟩, rfl⟩ := (totEquiv PΦ PL ((PRo).letter .even)).surjective t
  rw [coreT_totEquiv]
  simp only [mergeAX_A, Option.map_some]
  rw [d.hSe.hPtA v p c h]

/-- **The grade of a line coordinate at the cut is the unit** (the hypothesis `hgrL`). -/
theorem cutQ_hgrL (ℓ : LineLetter Lf.period) (t : Fin (pdim PΦ PL ((PRo).letter (CompiledLetter.ofLine ℓ)))) :
    grT PΦ PL (cutQGrd (I := I) (G := G)) ((PRo).letter (CompiledLetter.ofLine ℓ)) t = 1 :=
  gaugeGr_line PRo cutTrXL I.Pp GG PσL I.grOf (cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore)) ℓ _ _ _

/-- **The grade of a coordinate of a typed `X` at the cut is the transition of the frame between its labels** (the
hypothesis `hgrXL` at `trXL := cutTrXL`). -/
theorem cutQ_hgrXL (b : Bool) (t : Fin (pdim PΦ PL ((PRo).letter (.odd b)))) :
    grT PΦ PL (cutQGrd (I := I) (G := G)) ((PRo).letter (.odd b)) t =
      cutTrXL b (coordLabels PΦ PL _ t).1 (coordLabels PΦ PL _ t).2 := by
  obtain ⟨⟨⟨l, m⟩, c⟩, rfl⟩ := (totEquiv PΦ PL ((PRo).letter (.odd b))).surjective t
  rw [coordLabels_totEquiv]
  exact (grT_tot (Φ := PΦ) (gr := cutQGrd (I := I) (G := G)) (l := l) (m := m) (j := c)).trans (cutQGrd_X b l m c)

/-- **The projector of a tag on a typed `X` steps its labels by the tag** (the hypothesis `hshiftX`). -/
theorem cutQ_hshiftX (b : Bool) (v : Fin I.D) (t : Fin (pdim PΦ PL ((PRo).letter (.odd b))))
    (h : InSupp (d.Pt ((PRo).letter (.odd b)) v) t) :
    (coordLabels PΦ PL _ t).2 = I.tagTr v • (coordLabels PΦ PL _ t).1 :=
  d.hSe.hshift _ v t (isSortT_odd PRo b) h

/-- **The grade of a coordinate of `A` in the support of the projector of a tag is the transition of the tag** (the
hypothesis `hgrPt`): the coordinate has the tag index of the tag (`famA_of_inSupp_gaugePt`, `cutQ_Pt_eq`), whose grade
is its transition (`CutRecordCore.htagGrade`). -/
theorem cutQ_hgrPt (v : Fin I.D) (t : Fin (pdim PΦ PL ((PRo).letter .even)))
    (h : InSupp (d.Pt ((PRo).letter .even) v) t) :
    grT PΦ PL (cutQGrd (I := I) (G := G)) ((PRo).letter .even) t = I.tagTr v := by
  rw [cutQ_Pt_eq d] at h
  obtain ⟨⟨⟨l, m⟩, c⟩, rfl⟩ := (totEquiv PΦ PL ((PRo).letter .even)).surjective t
  refine (grT_tot (Φ := PΦ) (gr := cutQGrd (I := I) (G := G)) (l := l) (m := m) (j := c)).trans
    ((cutQGrd_A l m c).trans ?_)
  rw [famA_of_inSupp_gaugePt PRo I.Pp GG PσL G.famA (cutDflt I.toCutRecordCore) I.tagIx
    (physPtX T R (cutPalB I.toCutPalData) I.Pp GG I.C I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e) v (l, m) c h]
  exact I.htagGrade v

open Classical in
/-- **The sector of a coordinate of a typed `X` is the sector of the code of its multiplicity strand** (the
hypothesis `hcX`, `qSecQ_eq_strandCode`). -/
theorem cutQ_hcX (b : Bool) (t : Fin ((QCQ).dim₀ ((PRo).letter (.odd b)))) :
    (QSQ) ((PRo).letter (.odd b)) t =
      qSecCode (σ' := PσL) (P := I.Pp) (G' := I.Gy (cutL .even)) (Blk := I.Blk) (B := I.B)
        (Mq := qMultStd (cutKXQ I))
        (strandCodeAt (sOf PRo) (QTc).tup₀ ((PRo).letter (.odd b)) t (multIdx b)) :=
  (HQ).qSecQ_eq_strandCode (ρ := PRo) (σ' := PσL) (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0)
    (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I)) (hσ := HS) (hlA2 := d.hlA2)
    (hlX2 := d.hlX2) (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I))
    (hrest_tog := qMultRest_tog (cutKXQ I)) (hline := cutQ_hline (I := I))
    (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G)) (hdet := cutQ_hdet (I := I) (G := G))
    (fun k => by simp only [qMultStd, qMultRest, Equiv.symm_apply_apply]) b t

set_option hygiene false in
local notation "PtX" => (physPtX T R (cutPalB I.toCutPalData) I.Pp GG I.C I.toCutPalData.RQl
  (RQl_rRealB I.toCutPalData) I.e)

/-- **The units of the slots commute with the projectors of the tags at every tag list** (the hypotheses `hcPz` and,
the grade projectors being the projectors of the tags, `hcPgz`): `cutQ_Pt_eq` and `cutSlotQ_comm_gaugePt`. -/
theorem cutQ_hcPz (z : List (Fin I.D)) (bb : Bool) (i : I.Blk) (r s : Fin I.B) (x : Fin (physTables T R).letters)
    (t : ℕ) :
    letterOps (ActsT PRo) ((HQ).cutSlotQ HS bb) i r s x * ptAt PΦ PL d.Pt z x t =
      ptAt PΦ PL d.Pt z x t * letterOps (ActsT PRo) ((HQ).cutSlotQ HS bb) i r s x := by
  simp only [ptAt]
  rw [cutQ_Pt_eq d]
  exact (HQ).cutSlotQ_comm_gaugePt (ρ := PRo) (σ' := PσL) (hσ := HS)
    (famG := cutFam PRo PσL G.famA (cutDflt I.toCutRecordCore)) (tagIx := I.tagIx) (ptX := PtX)
    (hfam := cutQ_hfam I.toCutRecordCore R (HQ)) bb i r s (fun o v => cutQ_hXslot I.toCutRecordCore R (HQ) bb o v i r s)
    x (z.getD t 0)

/-- **The nonzero entries of the block of a guarded role fit the label paths of its law** at the cut (the hypothesis
`hfitG` of the tables of the guarded roles, gated or not): `guard_fit` at the fibre laws `CutQFibLaws.hin`,
`CutQFibLaws.hout`, the law of the role read through `fibreLawP_eq_fibreLaw`. -/
theorem cutQ_hfitG (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : isGuardedRole k = true) (hpl : isPlain k = false) (refs : TagRefs) {kt : ℕ} (t : Fin kt → Fin I.D)
    (p : Path I.J₀ ((PSig).input (Fin.castAdd (physTables T R).letters ((PRo).coupon k))))
    (q : Path I.J₀ ((PSig).output (Fin.castAdd (physTables T R).letters ((PRo).coupon k))))
    (hlawP : fibreLawP I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t)
      (Fin.castAdd _ ((PRo).coupon k), refs) p = some q)
    (o : WordIdx (pdim PΦ PL) ((PSig).output (Fin.castAdd (physTables T R).letters ((PRo).coupon k))))
    (i : WordIdx (pdim PΦ PL) ((PSig).input (Fin.castAdd (physTables T R).letters ((PRo).coupon k))))
    (hne : guardBlk PRo (physRoleOf T R) I.tagTr I.lineR PΦ PσL d.Pt d.Pt FamR k
      (refConfig (List.ofFn t, List.ofFn t) refs) (p 0) o i ≠ 0) :
    LabelsFit PΦ PL _ q o ∧ LabelsFit PΦ PL _ p i := by
  have hlaw : fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t)
      (Fin.castAdd _ ((PRo).coupon k), refs) p = some q := by
    rw [← fibreLawP_eq_fibreLaw I.lineR (tagSteps I.tagTr) PRo (physRoleOf T R) _ _
      (notPlain_role PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) k hpl refs)]
    exact hlawP
  exact guard_fit PRo (physRoleOf T R) I.tagTr I.lineR d.Pt d.Pt FamR (physRoles_roleOf_coupon T R) k hk
    (d.hFi.hin k hk) (d.hFi.hout k hk) refs t p q hlaw o i hne

set_option maxHeartbeats 800000 in
open Classical in
/-- **The bit split of the split data is the split of its bit blocks**, at the phase bit parts of the atoms and the
twists of the sectors of their hubs. -/
theorem cutQ_Sq_blocks (G' : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G')) → Fin I.D) :
    ∃ h : BitBlocks (liveCoords (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL))
      (liveFam (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL)
        (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
        (physKFam T R (cutPalB I.toCutPalData) I.Pp GG PC (cutOpsB I.toCutPalData) I.hO.gauge I.toCutPalData.RQl
          (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
          (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) I.e
          G' t))
      (QCQ)
      (atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (physLineOff T R I.lineR d.gl)
        (cutQεC I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC) (d.uEt G') t)
      (hubSec (QCQ) (QSQ) (atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R))),
      (CutQSplitData.split d).Sq G' t = QSplitK.ofBlocks h := by
  unfold CutQSplitData.split cutQSplitAt cutQSplitOfPhaseC
  dsimp only
  unfold qSplitAtomsC
  exact ⟨_, rfl⟩

end Prem

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
