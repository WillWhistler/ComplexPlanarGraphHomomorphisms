module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.AvailableTransport
public import SymPlGH.Evaluation.Odd.Record.AvailableRootBelow
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberVacuaOf
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The members below a corner: cuts of the corner by its transported minimal available roots

Lemma 15.17 (available projections; the transport `h Y = Y k` of minimal
available projections, whose proof runs at the members below the action corner; `e = h c_*`,
`h` the minimal available root), Theorem 15.1 (the type is fixed along live transport while the
support moves per reader).

At a corner `c₀` and a seed `s` (the root of the datum or a slot translate `α_g h` of it, chosen for a top label) the
roots of the members are the least family containing `s` and closed under transport along the readers of the slot
pieces cut by the corner (`CellBentData.CutRoot`): from `h'` to every central idempotent `h''` that is minimal
available (`RNatCell.cellAvail`, the actual elements of the frame placed by ranges), lies below the position of every
pair of copied points that `h'` lies below, and satisfies `h'' (c₀ Θ_p) = (c₀ Θ_p) h'`. The members of the class of
`s` below `c₀` are the cuts `h' c₀` (`CellBentData.CutMember`); the seed's own member is `s c₀`.

* `cutRoot_central`, `cutRoot_idem`, `cutRoot_star`: the roots are self-adjoint central idempotents;
* `cutRoot_minimalAvail`: with a minimal available seed, every root is minimal available (`minimalAvail_root`: the
  root of a datum rooted at a minimal available projection is one);
* `cutMember_root`: every member is the cut `h c₀` of its corner by a minimal available root;
* `cutMember_seed`: the seed's member `s c₀`;
* `cutRoot_transport`: a minimal available `e` with `e (c₀ Θ_p) = (c₀ Θ_p) h'` (the local transport of Lemma 15.17 at
  one live chart) is a root, given an available lift of each position above `h'` with a nonzero left overlap;
* `cutMember_vacua`: every member passes every vacuum of cell premises over the same wire cell
  (`BentCellPremises.memberVacua_of_available`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

/-- **A minimal available projection lies below an available one it overlaps on the left** (Section 15): if
`z (e B) ≠ 0` for a minimal available `e` and an available `z`, then `e z = e`. -/
theorem MinimalAvail.prod_eq_of_leftOverlap {L : ExactFieldPresentation} {R : RecordDatum L} (hl : R.Laws)
    {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) {e z : R.Reg → L.K} (he : R.MinimalAvail Av e) (hz : Av z)
    {u v : List (Fin R.letters)} {B : R.OMap u v} (hlive : ocut R z (ocut R e B) ≠ 0) : R.prod e z = e := by
  obtain ⟨hc, hi⟩ := hAv e he.1
  have hle : R.prod (R.prod e z) e = R.prod e z := by
    rw [R.prod_assoc hl, ← R.prod_comm_of_central hc z, ← R.prod_assoc hl, hi]
  refine (he.2.2 _ (hmul _ _ he.1 hz) hle).resolve_left ?_
  intro h
  exact hlive (by rw [ocut_ocut hl, ← R.prod_comm_of_central hc z, h, ocut_zero_left])

end RecordDatum

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped RNatCell.Notation.Eb RNatCell.Notation.Ib RNatCell.Notation.Wb RNatCell.Notation.hWb RNatCell.Notation.Rb
  RNatCell.Notation.lawsb_4 RNatCell.Notation.rdW RNatCell.Notation.AtI_2 RNatCell.Notation.WFPB_3 Notation.SAB

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

/-- **The available projections of the bend datum** (for Lemma 15.17): the elements whose image is a central idempotent
which is zero or actual for the ranges of the frame. -/
def cellAvail (z : (Rb).Reg → X.L.K) : Prop :=
  ComplexRecordData.AvailableProj (C := X.complexData)
    ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') (fun a => X.L.complexEmbedding (z a))

/-- The products of the bend datum read in `ℂ` are those of the complex data. -/
theorem emb_bendAdjoin_prod (z z' : (Rb).Reg → X.L.K) (i : (Rb).Reg) :
    X.L.complexEmbedding ((Rb).prod z z' i) =
      X.complexData.prod (fun a => X.L.complexEmbedding (z a)) (fun a => X.L.complexEmbedding (z' a)) i := by
  kernel_exact ComplexRecordData.emb_prod X.complexData X.L X.f X.conj X.hf z z' i

/-- The root of the bend datum read in `ℂ` is the root of the complex data. -/
theorem emb_bendAdjoin_root : (fun a : Fin X.complexData.rdim => X.L.complexEmbedding ((Rb).root a)) = X.h := by
  funext a
  kernel_exact ComplexRecordData.emb_root X.complexData X.L X.f X.hf a

variable {Y Np R' X E}

/-- **The roots of the members below a corner from a seed** (Theorem 15.1, Lemma 15.17): the least family
containing the seed `s` and closed under transport along the readers of the slot pieces cut by the corner `c₀` and
its reverse: from `h'` to every minimal available central idempotent `h''` with
`h'' (c₀ Θ_p) = (c₀ Θ_p) h'`, and to every minimal available central idempotent `k` with `h' (c₀ Θ_p) = (c₀ Θ_p) k`,
lying below the position of every pair of copied points that `h'` lies below. -/
inductive CellBentData.CutRoot (I : CellBentData Y Np R' X E) (c₀ s : (Rb).Reg → X.L.K) :
    ((Rb).Reg → X.L.K) → Prop
  | seed : I.CutRoot c₀ s s
  | transport {h' h'' : (Rb).Reg → X.L.K} (p : Fin (Ib).datum.slotMatePieces) :
      I.CutRoot c₀ s h' → (Rb).IsCentral h'' → (Rb).prod h'' h'' = h'' →
      (∀ c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
        X.complexData.prod (fun a => X.L.complexEmbedding (h' a)) (N.copiedPointPattern R' c.1 c.2) =
            (fun a => X.L.complexEmbedding (h' a)) →
          X.complexData.prod (fun a => X.L.complexEmbedding (h'' a)) (N.copiedPointPattern R' c.1 c.2) =
            fun a => X.L.complexEmbedding (h'' a)) →
      RecordDatum.ocut (Rb) h'' (RecordDatum.ocut (Rb) c₀ (rdW p)) =
        RecordDatum.rcut (lawsb) h' (RecordDatum.ocut (Rb) c₀ (rdW p)) →
      RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h'' → I.CutRoot c₀ s h''
  | reverse {h' k : (Rb).Reg → X.L.K} (p : Fin (Ib).datum.slotMatePieces) :
      I.CutRoot c₀ s h' → (Rb).IsCentral k → (Rb).prod k k = k →
      (∀ c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
        X.complexData.prod (fun a => X.L.complexEmbedding (h' a)) (N.copiedPointPattern R' c.1 c.2) =
            (fun a => X.L.complexEmbedding (h' a)) →
          X.complexData.prod (fun a => X.L.complexEmbedding (k a)) (N.copiedPointPattern R' c.1 c.2) =
            fun a => X.L.complexEmbedding (k a)) →
      RecordDatum.ocut (Rb) h' (RecordDatum.ocut (Rb) c₀ (rdW p)) =
        RecordDatum.rcut (lawsb) k (RecordDatum.ocut (Rb) c₀ (rdW p)) →
      RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) k → I.CutRoot c₀ s k

/-- **The members below a corner in the class of a seed** (Theorem 15.1 and Lemma 15.17): the cuts `h' c₀` of a
reading atom `c₀` by the roots at `c₀` from the seed `s`. -/
def CellBentData.CutMember (I : CellBentData Y Np R' X E) (s c₀ e : (Rb).Reg → X.L.K) : Prop :=
  AtI c₀ ∧ ∃ h', I.CutRoot c₀ s h' ∧ (Rb).prod h' c₀ = e

/-- **The seed's member** `s c₀`. -/
theorem CellBentData.cutMember_seed (I : CellBentData Y Np R' X E) {s c₀ : (Rb).Reg → X.L.K} (hc : AtI c₀) :
    I.CutMember s c₀ ((Rb).prod s c₀) :=
  ⟨hc, s, CellBentData.CutRoot.seed, rfl⟩

/-- The cut of the corner by a central root is central. -/
theorem CellBentData.cutRoot_central (I : CellBentData Y Np R' X E) {c₀ s h : (Rb).Reg → X.L.K}
    (hs : (Rb).IsCentral s) (hh : I.CutRoot c₀ s h) : (Rb).IsCentral h := by
  induction hh with
  | seed => exact hs
  | transport _ _ hc _ _ _ _ _ => exact hc
  | reverse _ _ hc _ _ _ _ _ => exact hc

/-- The cut of the corner by an idempotent root is idempotent. -/
theorem CellBentData.cutRoot_idem (I : CellBentData Y Np R' X E) {c₀ s h : (Rb).Reg → X.L.K}
    (hs : (Rb).prod s s = s) (hh : I.CutRoot c₀ s h) : (Rb).prod h h = h := by
  induction hh with
  | seed => exact hs
  | transport _ _ _ hi _ _ _ _ => exact hi
  | reverse _ _ _ hi _ _ _ _ => exact hi

/-- The cut of the corner by a central idempotent root is self-adjoint. -/
theorem CellBentData.cutRoot_star (I : CellBentData Y Np R' X E) {c₀ s h : (Rb).Reg → X.L.K}
    (hs : (Rb).IsCentral s) (hss : (Rb).prod s s = s) (hh : I.CutRoot c₀ s h) : (Rb).star h = h :=
  RecordDatum.star_eq_of_centralIdem (lawsb) (I.cutRoot_central hs hh) (I.cutRoot_idem hss hh)

/-- **The root of the datum is minimal available** when its image is a minimal nonzero available projection. -/
theorem minimalAvail_root
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h) :
    RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) (Rb).root := by
  have hr := emb_bendAdjoin_root R' X E
  refine ⟨?_, ?_, fun p hp hpr => ?_⟩
  · show ComplexRecordData.AvailableProj _ (fun a : Fin X.complexData.rdim => X.L.complexEmbedding ((Rb).root a))
    exact hr.symm ▸ hav.1
  · intro h0
    apply hav.2.1
    refine hr.symm.trans (funext fun a => ?_)
    show X.L.complexEmbedding ((Rb).root a) = 0
    rw [h0]
    exact map_zero _
  · have he : X.complexData.prod (fun a => X.L.complexEmbedding (p a)) X.h =
        fun a => X.L.complexEmbedding (p a) := by
      refine (congrArg (X.complexData.prod (fun a => X.L.complexEmbedding (p a))) hr.symm).trans (funext fun i => ?_)
      exact (emb_bendAdjoin_prod R' X E p (Rb).root i).symm.trans (congrArg X.L.complexEmbedding (congrFun hpr i))
    rcases hav.2.2 _ hp he with h0 | h1
    · left
      funext a
      exact X.L.complexEmbedding.injective ((congrFun h0 a).trans (map_zero _).symm)
    · right
      funext a
      exact X.L.complexEmbedding.injective ((congrFun h1 a).trans (congrFun hr a).symm)

/-- **Every root at a corner is minimal available** (Lemma 15.17, Lemma 15.17), from a minimal available seed. -/
theorem CellBentData.cutRoot_minimalAvail (I : CellBentData Y Np R' X E) {c₀ s h : (Rb).Reg → X.L.K}
    (hs : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) s) (hh : I.CutRoot c₀ s h) :
    RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h := by
  induction hh with
  | seed => exact hs
  | transport _ _ _ _ _ _ hm _ => exact hm
  | reverse _ _ _ _ _ _ hm _ => exact hm

/-- **The available projections are central idempotents** (Section 15). -/
theorem cellAvail_centralIdem {z : (Rb).Reg → X.L.K} (hz : cellAvail Y Np R' X E z) :
    (Rb).IsCentral z ∧ (Rb).prod z z = z := by
  refine ⟨?_, ?_⟩
  · have h := (ComplexRecordData.isCentral_iff X.complexData X.L X.f X.conj X.hf z).mpr hz.1
    kernel_exact h
  · funext i
    apply X.L.complexEmbedding.injective
    exact (emb_bendAdjoin_prod R' X E z z i).trans (congrFun hz.2.1 i)

/-- **The product of two available projections is available** (Section 15). -/
theorem cellAvail_prod {z z' : (Rb).Reg → X.L.K} (hz : cellAvail Y Np R' X E z) (hz' : cellAvail Y Np R' X E z') :
    cellAvail Y Np R' X E ((Rb).prod z z') := by
  have hprod := (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct_prod Cd R'
    (local_emptyWire Y.xfer S.charts Y.roots C Y.conj Y.keep)
  have hp : ∀ a b, (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R' a →
      (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R' b →
      X.complexData.prod a b = 0 ∨
        (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R' (X.complexData.prod a b) :=
    fun a b ha hb => hprod a b ha hb
  have hassoc : ∀ a b c : Fin X.complexData.rdim → ℂ,
      X.complexData.prod (X.complexData.prod a b) c = X.complexData.prod a (X.complexData.prod b c) := by
    kernel_exact ComplexRecordData.prod_assoc X.claws.to_reference_laws
  have h := ComplexRecordData.availableProj_prod_of_assoc (C := X.complexData)
    (Act := (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') hassoc hp hz hz'
  have e : (fun a => X.L.complexEmbedding ((Rb).prod z z' a)) =
      X.complexData.prod (fun a => X.L.complexEmbedding (z a)) (fun a => X.L.complexEmbedding (z' a)) :=
    funext fun i => emb_bendAdjoin_prod R' X E z z' i
  exact (congrArg (ComplexRecordData.AvailableProj (C := X.complexData)
    ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R')) e).mpr h

/-- **Every member is the cut of its corner by a minimal available root** (Lemma 15.17: `e = h c_*`, `h` the minimal
available root), from a minimal available seed. -/
theorem CellBentData.cutMember_root (I : CellBentData Y Np R' X E) {s c₀ e : (Rb).Reg → X.L.K}
    (hs : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) s) (he : I.CutMember s c₀ e) :
    ∃ h, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h ∧ (Rb).IsCentral h ∧ (Rb).prod h h = h ∧
      (Rb).prod h c₀ = e := by
  obtain ⟨-, h, hh, rfl⟩ := he
  have hm := I.cutRoot_minimalAvail hs hh
  obtain ⟨hc, hi⟩ := cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') hm.1
  exact ⟨h, hm, hc, hi, rfl⟩

/-- **The transport of a root through a reader cut by the corner** (Lemma 15.17, `h Y = Y k`, at one live chart
below the action corner; Theorem 15.1): at a root `h'`, a minimal available `e` with `e (c₀ Θ_p) = (c₀ Θ_p) h'` (the
local transport) is a root, when every position of a pair of copied points that `h'` lies below has an available
lift `P` with one nonzero left overlap `P ((c₀ Θ_p) h') ≠ 0`. -/
theorem CellBentData.cutRoot_transport (I : CellBentData Y Np R' X E) {c₀ s h' : (Rb).Reg → X.L.K}
    (hh : I.CutRoot c₀ s h') (p : Fin (Ib).datum.slotMatePieces) {e : (Rb).Reg → X.L.K}
    (hmin : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) e)
    (heq : RecordDatum.ocut (Rb) e (RecordDatum.ocut (Rb) c₀ (rdW p)) =
      RecordDatum.rcut (lawsb) h' (RecordDatum.ocut (Rb) c₀ (rdW p)))
    (hpat : ∀ c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
      X.complexData.prod (fun a => X.L.complexEmbedding (h' a)) (N.copiedPointPattern R' c.1 c.2) =
          (fun a => X.L.complexEmbedding (h' a)) →
        ∃ z : (Rb).Reg → X.L.K, (∀ i, X.L.complexEmbedding (z i) = N.copiedPointPattern R' c.1 c.2 i) ∧
          cellAvail Y Np R' X E z ∧
          RecordDatum.ocut (Rb) z (RecordDatum.rcut (lawsb) h' (RecordDatum.ocut (Rb) c₀ (rdW p))) ≠ 0) :
    I.CutRoot c₀ s e := by
  have hAv := fun z (hz : cellAvail Y Np R' X E z) => cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') hz
  obtain ⟨hce, hie⟩ := hAv e hmin.1
  refine CellBentData.CutRoot.transport p hh hce hie (fun c hc => ?_) heq hmin
  obtain ⟨z, hz, hzA, hzo⟩ := hpat c hc
  have hzf : (fun a => X.L.complexEmbedding (z a)) = N.copiedPointPattern R' c.1 c.2 := funext hz
  have hfix : (Rb).prod e z = e := RecordDatum.MinimalAvail.prod_eq_of_leftOverlap (lawsb) hAv
    (fun a b ha hb => cellAvail_prod (Y := Y) (Np := Np) (R' := R') ha hb) hmin hzA (heq ▸ hzo)
  funext i
  refine (congrArg (fun w => X.complexData.prod (fun a => X.L.complexEmbedding (e a)) w i) hzf.symm).trans ?_
  exact (emb_bendAdjoin_prod R' X E e z i).symm.trans (congrArg X.L.complexEmbedding (congrFun hfix i))

/-- **The members pass the vacua** (Section 15): every member of the class of a minimal available seed
below a corner passes every vacuum of cell premises whose reading atoms are those of the wire cell of the data; this
is `B.MemberVacua (I.CutMember s)`. -/
theorem CellBentData.cutMember_vacua (I : CellBentData Y Np R' X E) {s : (Rb).Reg → X.L.K}
    (hs : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) s)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (B : BentCellPremises Y Np R' X E)
    (hat : ∀ c₀, AtI c₀ → (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb)) :
    ∀ c₀ e, I.CutMember s c₀ e → ∀ v, ocut (Rb) e (B.Cw.vacua.e v) = rcut (lawsb) e (B.Cw.vacua.e v) := by
  refine B.memberVacua_of_available rd hw hRP (I.CutMember s) fun c₀ e he => ?_
  obtain ⟨h, hm, hc, hi, he'⟩ := I.cutMember_root hs he
  exact ⟨hat c₀ he.1, h, hc, hi, hm.2.1, hm.1, he'⟩

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
