module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitCfg
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQCoordsGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutReaderAbs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutRootSecs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The sector vectors of the nonzero bit blocks at the type-Q cut

Lemma 17.27, Clifford summands (the twist `ε` of the tag of a corner of `A`), Lemma 17.27 (Clifford
summands), Lemma 17.26 (the tags and labels, hence the sectors of the legs of `A`, are fixed before
the bits are summed).

At the coordinates of type Q of the cut from a coherent matrix-unit gauge of type Q (`cutQCoordsOf`), the fibre family
of the cut is the configured family of the projectors of the tags (`physKFam_eq_cfgFam`). So the sector vector of a
nonzero bit block of the fibre family restricted to the live coordinates is read off the configuration of its atom
and its outer labels (`cutQ_hεC`: the hypothesis `hεC` of `cutQSplitOfPhaseC`, with `εOf := epsOfA qSecA` and
`εC := εCut (soCut …) (siCut …)`), given the sectors carried by the root, the collected blocks and the readers of `A`.
The readers of `A` absorb the projectors of their tags when the components of the controlled projectors keep the
families of the readers, and the root carries the sector zero when its port law holds at the summed sectors
(`cutQ_hεC_abs`). In the gauge the projectors of the tags on `A` hold the coordinates of the tag
(`famA_of_inSupp_gaugePt`).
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
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

section GaugeTag

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι) {Gy : Option ι → Type} [∀ y, DecidableEq (Gy y)] {d : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open Classical in
/-- **The projectors of the tags on `A` in the gauge hold the coordinates of the tag** (the hypothesis `hPtA`): a
coordinate of `A` in the support of the projector of a tag has the tag index of the tag. -/
theorem famA_of_inSupp_gaugePt
    (famA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Gy (someL σ' (ρ.letter .even)))
    (dflt : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
    (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
    (ptX : ∀ x : Fin T.letters, Fin d →
      Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)
    (v : Fin d) (p : J₀ × J₀) (c : R.Idx (.letter (someL σ' (ρ.letter .even))) p.1 p.2)
    (h : InSupp (gaugePt ρ P gg σ' (cutFam ρ σ' famA dflt) tagIx ptX (ρ.letter .even) v)
      (totEquiv (P.gauge gg).fibre (someL σ') (ρ.letter .even) ⟨p, c⟩)) :
    famA p.1 p.2 c = tagIx (ρ.letter .even) v := by
  rw [gaugePt_sort ρ P gg σ' (cutFam ρ σ' famA dflt) tagIx ptX (isSortT_even ρ) (letter_odd_ne_even ρ) v] at h
  have hf := inSupp_diagonal h
  have he : famT P gg σ' (cutFam ρ σ' famA dflt) (ρ.letter .even)
      (totEquiv (P.gauge gg).fibre (someL σ') (ρ.letter .even) ⟨p, c⟩) = tagIx (ρ.letter .even) v := by
    by_contra hne
    exact hf (by simp [hne])
  unfold famT at he
  rw [Equiv.symm_apply_apply] at he
  simpa only [cutFam_A] using he

end GaugeTag

section CutQEpsC

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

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

variable (hQ : CutGaugeQ (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX
    multX liveX πX lA GrA lX rX GrX (qMultStd K₀))
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m)

variable {Dp : ℕ} (C₀ : CodeFibre I.Pp.fibre Dp) (O : CodeOps (cutPalB I.toCutPalData)) (hO : OpsLiteral C₀ O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim
    (.letter (someL (physLetterT T R) x)) (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := cutPalB I.toCutPalData) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim
    (.letter (someL (physLetterT T R) x)) (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := cutPalB I.toCutPalData) (RQ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat (cutPalB I.toCutPalData).dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := cutPalB I.toCutPalData) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period),
    RReal (F := cutPalB I.toCutPalData) (0 : Mat (cutPalB I.toCutPalData).dim X Y))
  (e : Fin I.D ≃ Fin Dp)

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.BF
  Notation.GG_3 Notation.PΦ_3 Notation.PSig_2 Notation.CC_2 Notation.HS Notation.PEx

set_option hygiene false in
local notation "PFam" G:max t:max =>
  (physKFam T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary)
    (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) C₀) O
    hO.gauge RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq e G t)

set_option hygiene false in
local notation "PFL" G:max t:max =>
  (liveFam (fullCoords (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hQ.unitary)))
      (someL (physLetterT T R))) (cutQCoordsOf I R hQ hlA2 hlX2).live
    (inp := fun a : RefAtom (withReaders (physTables T R).signature) =>
      (withReaders (physTables T R).signature).input a.1)
    (out := fun a => (withReaders (physTables T R).signature).output a.1) (PFam G t))

set_option hygiene false in
local notation "FamR" => (physFam T R (cutPalB I.toCutPalData) gR hgR
  (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hQ.unitary))) rdF)

open scoped Notation.SA_STEP

open Classical in
/-- **The sector vectors of the nonzero bit blocks of the fibre family at the type-Q cut are read off the
configurations** (Lemmas 17.27 and 17.26, Clifford summands; the hypothesis `hεC` of `cutQSplitOfPhaseC` at the
coordinates `cutQCoordsOf`): the fibre family is the configured family of the projectors `Pt` of the tags (`hPj`,
`hcomp`), these hold the coordinates of the tag on `A` (`hPtA`) and step the labels by the tag (`hshift`), and the
root, the collected blocks and the readers of `A` carry the sectors `rootSec`, `blkSec`, `readSec` (`hRoot`, `hBlock`,
`hRead`). -/
theorem cutQ_hεC
    (rdF : ∀ x : Fin (physTables T R).letters, Fin I.D → ∀ b c : I.J₀,
      Matrix ((PΦ).Idx (.letter (PL x)) b c) ((PΦ).Idx (.letter (PL x)) b c) ℂ)
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀),
      codeCompOf (CodeFibre.gauge I.Pp GG C₀) ⟨RQ x, (h_rq x).mem⟩ b c (e v) = rdF x v b c)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R BF PΦ (CodeFibre.gauge I.Pp GG C₀) RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (tg : Fin I.D → I.Gy (cutL .even))
    (hPtA : ∀ v (p : I.J₀ × I.J₀) (c : I.Rg.Idx (.letter (cutL .even)) p.1 p.2),
      InSupp (Pt ((PRo).letter .even) v) (totEquiv PΦ PL ((PRo).letter .even) ⟨p, c⟩) → famA p.1 p.2 c = tg v)
    (hshift : ∀ x v s, IsSortT PRo x → InSupp (Pt x v) s →
      (coordLabels PΦ PL x s).2 = (tagSteps I.tagTr v : Equiv.Perm I.J₀) • (coordLabels PΦ PL x s).1)
    (hL : LineDims PRo I.lineR PΦ PL)
    (rootSec readSec : Config I.D → I.J₀ → I.J₀ → Fin 2)
    (blkSec : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → Config I.D → I.J₀ → I.J₀ → Fin 2)
    (hRoot : hQ.RootSecs PRo PσL Pt (physRoleOf T R) FamR rootSec)
    (hBlock : hQ.BlockSecs PRo PσL Pt (physRoleOf T R) FamR blkSec)
    (hRead : hQ.ReadSecs PRo PσL Pt (physRoleOf T R) FamR readSec)
    (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) (a : RefAtom PSig)
    (b c : I.J₀) (j : WordIdx (CC).Cq.dim₀ ((PSig).output a.1)) (i : WordIdx (CC).Cq.dim₀ ((PSig).input a.1))
    (h : bitBlk (CC).Cq.sp ((PFL G t) a b c) j i ≠ 0) :
    epsOfA (hQ.qSecA PRo PσL hlA2 hlX2 HS) ((PRo).letter .even) j i =
      CutGaugeQ.εCut PRo (soCut (SA) (STEP) rootSec readSec blkSec (physRoleOf T R))
        (siCut (SA) I.lineR readSec (physRoleOf T R)) a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c := by
  have hK := physKFam_eq_cfgFam T R BF I.Pp GG C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e rdF hcomp Pt hPj G t
  rw [hK] at h
  exact hQ.epsOfA_cfg_eq_εCut PRo PσL hlA2 hlX2 (tagTr := I.tagTr) (tg := tg) (Pt := Pt) (hPtA := hPtA)
    (hshift := hshift) (roleOf := physRoleOf T R) (hcoup := physRoles_coupon_roleOf T R)
    (hinj := physRoles_roleOf_coupon T R) (lineR := I.lineR) (hL := hL) (Fam := FamR) (rootSec := rootSec)
    (readSec := readSec) (blkSec := blkSec) HS hRoot hBlock hRead t a b c j i h

/-- **A reader of the fibre family of the atoms reads only the entry of its first reference.** -/
theorem physFam_readerRefs
    (rdF : ∀ x : Fin (physTables T R).letters, Fin I.D → ∀ b c : I.J₀,
      Matrix ((PΦ).Idx (.letter (PL x)) b c) ((PΦ).Idx (.letter (PL x)) b c) ℂ)
    (z : List (Fin I.D)) (x : Fin (physTables T R).letters) (refs : TagRefs) :
    FamR z (Fin.natAdd (physTables T R).signature.coupons x, refs) =
      FamR z (Fin.natAdd (physTables T R).signature.coupons x, readerRefs refs.1.2) := by
  unfold physFam
  rw [atomFamOf_reader, atomFamOf_reader]
  rfl

/-- **The readers of the fibre family of the atoms absorb the projectors of the tags** when the components of the
controlled projectors keep the families of the readers (`hkeepL`, `hkeepR`) and the reader projectors are those of the
tags (`hPj`). -/
theorem cutQ_readerAbsorbs
    (rdF : ∀ x : Fin (physTables T R).letters, Fin I.D → ∀ b c : I.J₀,
      Matrix ((PΦ).Idx (.letter (PL x)) b c) ((PΦ).Idx (.letter (PL x)) b c) ℂ)
    (hkeepL : ∀ (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀), IsSortT PRo x →
      codeCompOf (CodeFibre.gauge I.Pp GG C₀) ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * rdF x v b c = rdF x v b c)
    (hkeepR : ∀ (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀), IsSortT PRo x →
      rdF x v b c * codeCompOf (CodeFibre.gauge I.Pp GG C₀) ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = rdF x v b c)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R BF PΦ (CodeFibre.gauge I.Pp GG C₀) RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (z : List (Fin I.D)) : ReaderAbsorbs (ptAt PΦ PL Pt z) (fibreBlkΨ PΦ PL (FamR z)) := by
  have hz := phys_h_rabs T R BF (Φ := PΦ) (C := CodeFibre.gauge I.Pp GG C₀) (RQℓ := RQℓ) (hRQℓ := hRQℓ) (gR := gR)
    (hgR := hgR) (rdF := rdF) e hkeepL hkeepR z.get
  rw [hPj, List.ofFn_get] at hz
  exact hz

open Classical in
/-- **The legs of the readers of `A` at the cut have the sectors of their tags** (`ReadSecs` with
`readSec τ b _ := sA τ.1 b`), from the absorption of the projectors of the tags (`cutQ_readerAbsorbs`). -/
theorem cutQ_readSecs
    (rdF : ∀ x : Fin (physTables T R).letters, Fin I.D → ∀ b c : I.J₀,
      Matrix ((PΦ).Idx (.letter (PL x)) b c) ((PΦ).Idx (.letter (PL x)) b c) ℂ)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hRA : ∀ z : List (Fin I.D), ReaderAbsorbs (ptAt PΦ PL Pt z) (fibreBlkΨ PΦ PL (FamR z)))
    (tg : Fin I.D → I.Gy (cutL .even))
    (hPtA : ∀ v (p : I.J₀ × I.J₀) (c : I.Rg.Idx (.letter (cutL .even)) p.1 p.2),
      InSupp (Pt ((PRo).letter .even) v) (totEquiv PΦ PL ((PRo).letter .even) ⟨p, c⟩) → famA p.1 p.2 c = tg v)
    (hshift : ∀ x v s, IsSortT PRo x → InSupp (Pt x v) s →
      (coordLabels PΦ PL x s).2 = (tagSteps I.tagTr v : Equiv.Perm I.J₀) • (coordLabels PΦ PL x s).1) :
    hQ.ReadSecs PRo PσL Pt (physRoleOf T R) FamR (fun τ b _ => (SA) τ.1 b) := by
  have hAbs := hQ.readerAbs_cfg PRo PσL (Pt := Pt) (roleOf := physRoleOf T R) (Fam := FamR) hRA
    (fun z refs => physFam_readerRefs I R hQ gR hgR rdF z ((PRo).letter .even) refs)
  exact hQ.readSecs_of_absorb PRo PσL (tagTr := I.tagTr) (tg := tg) (Pt := Pt) (hPtA := hPtA)
    (hshift := hshift) (roleOf := physRoleOf T R) (Fam := FamR) (fun z refs b c => (hAbs z refs b c).1)
    (fun z refs b c => (hAbs z refs b c).2)

set_option maxHeartbeats 260000 in
open Classical in
/-- **The sector vectors at the type-Q cut with the readers and the root read off their laws**
(Lemmas 17.26 and 17.27): `cutQ_hεC` with the sectors of the tags at the readers of `A`
(`cutQ_readSecs`), and the sector zero
at the root, whose port law holds at the summed sectors on the live coordinates (`hXTroot`, `hrSA`). -/
theorem cutQ_hεC_abs
    (rdF : ∀ x : Fin (physTables T R).letters, Fin I.D → ∀ b c : I.J₀,
      Matrix ((PΦ).Idx (.letter (PL x)) b c) ((PΦ).Idx (.letter (PL x)) b c) ℂ)
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀),
      codeCompOf (CodeFibre.gauge I.Pp GG C₀) ⟨RQ x, (h_rq x).mem⟩ b c (e v) = rdF x v b c)
    (hkeepL : ∀ (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀), IsSortT PRo x →
      codeCompOf (CodeFibre.gauge I.Pp GG C₀) ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * rdF x v b c = rdF x v b c)
    (hkeepR : ∀ (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀), IsSortT PRo x →
      rdF x v b c * codeCompOf (CodeFibre.gauge I.Pp GG C₀) ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = rdF x v b c)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R BF PΦ (CodeFibre.gauge I.Pp GG C₀) RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (tg : Fin I.D → I.Gy (cutL .even))
    (hPtA : ∀ v (p : I.J₀ × I.J₀) (c : I.Rg.Idx (.letter (cutL .even)) p.1 p.2),
      InSupp (Pt ((PRo).letter .even) v) (totEquiv PΦ PL ((PRo).letter .even) ⟨p, c⟩) → famA p.1 p.2 c = tg v)
    (hshift : ∀ x v s, IsSortT PRo x → InSupp (Pt x v) s →
      (coordLabels PΦ PL x s).2 = (tagSteps I.tagTr v : Equiv.Perm I.J₀) • (coordLabels PΦ PL x s).1)
    (hL : LineDims PRo I.lineR PΦ PL)
    (rS : Fin (physTables T R).letters → Bool) (hrSA : rS ((PRo).letter .even) = true)
    (hXTroot : ∀ (z : List (Fin I.D)) (refs : TagRefs) (b c : I.J₀),
      KHolds (hQ.qCoordsQ PRo PσL hlA2 hlX2 HS)
        (fun x t => hQ.qSecQ PRo PσL hlA2 hlX2 HS x t + hQ.qSecA PRo PσL hlA2 hlX2 HS x t) rS
        (fun j i => kronFam PΦ PL
          (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
          (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt z) (ptAt PΦ PL Pt z) (FamR z))
          (Fin.castAdd (physTables T R).letters ((PRo).coupon .root), refs) b c
          (embW (liveEmb (fullCoords PΦ PL) (hQ.LiveKG PRo PσL)) _ j)
          (embW (liveEmb (fullCoords PΦ PL) (hQ.LiveKG PRo PσL)) _ i))
        (.out false true 0 0 0))
    (blkSec : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → Config I.D → I.J₀ → I.J₀ → Fin 2)
    (hBlock : hQ.BlockSecs PRo PσL Pt (physRoleOf T R) FamR blkSec)
    (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) (a : RefAtom PSig)
    (b c : I.J₀) (j : WordIdx (CC).Cq.dim₀ ((PSig).output a.1)) (i : WordIdx (CC).Cq.dim₀ ((PSig).input a.1))
    (h : bitBlk (CC).Cq.sp ((PFL G t) a b c) j i ≠ 0) :
    epsOfA (hQ.qSecA PRo PσL hlA2 hlX2 HS) ((PRo).letter .even) j i =
      CutGaugeQ.εCut PRo (soCut (SA) (STEP) (fun _ _ _ => 0) (fun τ b _ => (SA) τ.1 b) blkSec (physRoleOf T R))
        (siCut (SA) I.lineR (fun τ b _ => (SA) τ.1 b) (physRoleOf T R)) a.1
        (refConfig (List.ofFn t, List.ofFn t) a.2) b c := by
  have hRA := cutQ_readerAbsorbs I R hQ C₀ RQℓ hRQℓ gR hgR e rdF hkeepL hkeepR Pt hPj
  have hRead := cutQ_readSecs I R hQ gR hgR rdF Pt hRA tg hPtA hshift
  have hRoot := hQ.rootSecs_of_law PRo PσL hlA2 hlX2 (Pt := Pt) (roleOf := physRoleOf T R) (Fam := FamR) HS rS hrSA
    hXTroot
  have r := cutQ_hεC I R hQ hlA2 hlX2 C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e rdF hcomp Pt hPj tg hPtA hshift hL
    (fun _ _ _ => 0) (fun τ b _ => (SA) τ.1 b) blkSec hRoot hBlock hRead G t a b c j i h
  exact r

end CutQEpsC

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
