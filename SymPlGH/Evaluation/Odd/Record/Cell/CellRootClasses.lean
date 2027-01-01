module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSeedClassCover
public import Mathlib.Logic.Relation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The classes of the slot translates of the root as a partition

Lemma 15.17 (distinct minimal available projections are orthogonal; the
transport `h Y = Y k` of minimal available projections and its inverse), Theorem 15.1 (the type
is fixed along live transport while the support moves per reader).

The roots of a class at a reading atom `c₀` are the minimal available projections joined to the seed by a chain of
live transports through the readers of the slot pieces cut by `c₀`, in either direction (`CellBentData.RootStep`,
`CellBentData.ClassRoot`: the equivalence closure). A live transport `h (c₀ Θ) = (c₀ Θ) k` is one arrow read from
either end, so the classes of two seeds are equal as soon as they share a root (`CellBentData.rootSet_eq_of_mem`).
The class corner of a slot translate `s = α_g h₀` of the root is the sum of the cuts `h c₀` over its roots
(`CellBentData.RootClass`). Since distinct minimal available projections are orthogonal, distinct class corners are
orthogonal (`CellBentData.rootClass_orth`); the corners are scalars of the whole lifts
(`CellBentData.rootClass_scalar`),
cover the atoms below the cut of the corner by the root (`CellBentData.rootClass_cover_root`) and every atom below the
corner at its translated reading (`CellBentData.rootClass_cover`), and are finite families of members closed under
live transport and its reverse (`CellBentData.rootClass_liveTransport`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The cuts of a corner by two disjoint families of minimal available projections have orthogonal sums**
(Lemma 15.17). -/
theorem prod_cutSums_eq_zero (hl : R.Laws) {Av : (R.Reg → L.K) → Prop}
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z) (hmul : ∀ x y, Av x → Av y → Av (R.prod x y))
    (F F' : Finset (R.Reg → L.K)) (hF : ∀ h ∈ F, R.MinimalAvail Av h) (hF' : ∀ h ∈ F', R.MinimalAvail Av h)
    (hdisj : ∀ h ∈ F, h ∉ F') {c₀ : R.Reg → L.K} (hc : R.IsCentral c₀) (hcc : R.prod c₀ c₀ = c₀) :
    R.prod (∑ h ∈ F, R.prod h c₀) (∑ h ∈ F', R.prod h c₀) = 0 := by
  rw [R.prod_sum_left]
  refine Finset.sum_eq_zero fun h hh => ?_
  rw [R.prod_sum_right]
  refine Finset.sum_eq_zero fun h' hh' => ?_
  have hne : h ≠ h' := fun e => hdisj h hh (e ▸ hh')
  rw [prod_cut_cut hl hc hcc, MinimalAvail.prod_eq_zero_of_ne hl hAv hmul (hF h hh) (hF' h' hh') hne,
    R.prod_zero_left']

end RecordDatum

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped RNatCell.Notation.Eb RNatCell.Notation.Ib RNatCell.Notation.Wb RNatCell.Notation.hWb RNatCell.Notation.Rb
  RNatCell.Notation.lawsb_4 RNatCell.Notation.rdW RNatCell.Notation.AtI_2 RNatCell.Notation.WFPB_3 Notation.SAB

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

/-- **One step between the roots of a class** (Lemma 15.17): two minimal available projections joined by a live
transport through the reader of a slot piece cut by the corner, `h'' (c₀ Θ_p) = (c₀ Θ_p) h'` or
`h' (c₀ Θ_p) = (c₀ Θ_p) h''`. -/
def CellBentData.RootStep (_I : CellBentData Y Np R' X E) (c₀ h' h'' : (Rb).Reg → X.L.K) : Prop :=
  RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h' ∧ RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h'' ∧
    ∃ p : Fin (Ib).datum.slotMatePieces,
      RecordDatum.ocut (Rb) h'' (RecordDatum.ocut (Rb) c₀ (rdW p)) =
          RecordDatum.rcut (lawsb) h' (RecordDatum.ocut (Rb) c₀ (rdW p)) ∨
        RecordDatum.ocut (Rb) h' (RecordDatum.ocut (Rb) c₀ (rdW p)) =
          RecordDatum.rcut (lawsb) h'' (RecordDatum.ocut (Rb) c₀ (rdW p))

/-- **The roots of the class of a seed at a corner** (Theorem 15.1 and Lemma 15.17): those joined to the seed by a chain
of steps in either direction. -/
def CellBentData.ClassRoot (I : CellBentData Y Np R' X E) (c₀ s h : (Rb).Reg → X.L.K) : Prop :=
  Relation.EqvGen (I.RootStep c₀) s h

open Classical in
/-- **The finite set of the roots of the class of a seed at a corner.** -/
def CellBentData.rootSet (I : CellBentData Y Np R' X E) (c₀ s : (Rb).Reg → X.L.K) : Finset ((Rb).Reg → X.L.K) :=
  (RecordDatum.finite_centralIdem (lawsb)).toFinset.filter fun h => I.ClassRoot c₀ s h

/-- **The class corners** (Theorem 15.1): at a reading atom `c₀`, the sum of the cuts `h c₀` by the roots of
the class of a slot translate `α_g h₀` of the root. -/
def CellBentData.RootClass (I : CellBentData Y Np R' X E) (c₀ c : (Rb).Reg → X.L.K) : Prop :=
  AtI c₀ ∧ ∃ g : (Rb).Perms, c = ∑ h ∈ I.rootSet c₀ ((Rb).slotAction g *ᵥ (Rb).root), (Rb).prod h c₀

/-- **The members of the classes** (Theorem 15.1, Lemma 15.17): the cuts `h c₀` of a reading atom by the roots of the
class of a slot translate of the root. -/
def CellBentData.ClassMember (I : CellBentData Y Np R' X E) (c₀ e : (Rb).Reg → X.L.K) : Prop :=
  AtI c₀ ∧ ∃ (g : (Rb).Perms) (h : (Rb).Reg → X.L.K), I.ClassRoot c₀ ((Rb).slotAction g *ᵥ (Rb).root) h ∧
    (Rb).prod h c₀ = e

/-- **The local transports at the roots of a class** (Lemma 15.17 at one live chart): at
every root `h` of the class of `s` at `c₀` and every slot piece, a live left cut `h (c₀ Θ)` is `(c₀ Θ) k` for a
minimal available `k`, and a live right cut `(c₀ Θ) h` is `e (c₀ Θ)` for a minimal available `e`. -/
def CellBentData.RootTransports (I : CellBentData Y Np R' X E) (c₀ s : (Rb).Reg → X.L.K) : Prop :=
  ∀ h, I.ClassRoot c₀ s h → ∀ p : Fin (Ib).datum.slotMatePieces,
    (RecordDatum.ocut (Rb) h (RecordDatum.ocut (Rb) c₀ (rdW p)) ≠ 0 →
      ∃ k, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) k ∧
        RecordDatum.ocut (Rb) h (RecordDatum.ocut (Rb) c₀ (rdW p)) =
          RecordDatum.rcut (lawsb) k (RecordDatum.ocut (Rb) c₀ (rdW p))) ∧
    (RecordDatum.rcut (lawsb) h (RecordDatum.ocut (Rb) c₀ (rdW p)) ≠ 0 →
      ∃ e, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) e ∧
        RecordDatum.ocut (Rb) e (RecordDatum.ocut (Rb) c₀ (rdW p)) =
          RecordDatum.rcut (lawsb) h (RecordDatum.ocut (Rb) c₀ (rdW p)))

/-- Minimal availability is carried along the steps in both directions. -/
theorem CellBentData.classRoot_minimalAvail_iff (I : CellBentData Y Np R' X E) {c₀ x y : (Rb).Reg → X.L.K}
    (h : I.ClassRoot c₀ x y) :
    RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) x ↔
      RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) y := by
  induction h with
  | rel x y hr => exact ⟨fun _ => hr.2.1, fun _ => hr.1⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Every root of the class of a minimal available seed is minimal available.** -/
theorem CellBentData.classRoot_minimalAvail (I : CellBentData Y Np R' X E) {c₀ s h : (Rb).Reg → X.L.K}
    (hs : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) s) (hh : I.ClassRoot c₀ s h) :
    RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h :=
  (I.classRoot_minimalAvail_iff hh).1 hs

theorem CellBentData.mem_rootSet (I : CellBentData Y Np R' X E) {c₀ s h : (Rb).Reg → X.L.K}
    (hs : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) s) (hh : I.ClassRoot c₀ s h) :
    h ∈ I.rootSet c₀ s := by
  classical
  unfold CellBentData.rootSet
  obtain ⟨hc, hi⟩ := cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') (I.classRoot_minimalAvail hs hh).1
  exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hc, hi⟩, hh⟩

theorem CellBentData.classRoot_of_mem (I : CellBentData Y Np R' X E) {c₀ s h : (Rb).Reg → X.L.K}
    (hh : h ∈ I.rootSet c₀ s) : I.ClassRoot c₀ s h := by
  classical
  unfold CellBentData.rootSet at hh
  exact (Finset.mem_filter.mp hh).2

/-- **Two classes sharing a root are equal** (the steps are read from either end). -/
theorem CellBentData.rootSet_eq_of_mem (I : CellBentData Y Np R' X E) {c₀ s s' k : (Rb).Reg → X.L.K}
    (hk : k ∈ I.rootSet c₀ s) (hk' : k ∈ I.rootSet c₀ s') : I.rootSet c₀ s = I.rootSet c₀ s' := by
  classical
  have hss : I.ClassRoot c₀ s s' :=
    Relation.EqvGen.trans _ _ _ (I.classRoot_of_mem hk) (Relation.EqvGen.symm _ _ (I.classRoot_of_mem hk'))
  unfold CellBentData.rootSet
  refine Finset.filter_congr fun h _ => ⟨fun hh => ?_, fun hh => ?_⟩
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hss) hh
  · exact Relation.EqvGen.trans _ _ _ hss hh

/-- **The members are cuts of the corner by minimal available roots** (Lemma 15.17), from minimal available seeds. -/
theorem CellBentData.classMember_root (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    {c₀ e : (Rb).Reg → X.L.K} (he : I.ClassMember c₀ e) :
    ∃ h, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h ∧ (Rb).IsCentral h ∧ (Rb).prod h h = h ∧
      (Rb).prod h c₀ = e := by
  obtain ⟨-, g, h, hh, rfl⟩ := he
  have hm := I.classRoot_minimalAvail (hseed g) hh
  obtain ⟨hc, hi⟩ := cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') hm.1
  exact ⟨h, hm, hc, hi, rfl⟩

set_option maxHeartbeats 300000
/-- **Distinct class corners are orthogonal** (Lemma 15.17): two classes are equal or have no common root, and distinct
minimal available projections are orthogonal. -/
theorem CellBentData.rootClass_orth (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root)) :
    ∀ {c₀ c c' : (Rb).Reg → X.L.K}, I.RootClass c₀ c → I.RootClass c₀ c' → c ≠ c' → (Rb).prod c c' = 0 := by
  rintro c₀ c c' ⟨hc, g, rfl⟩ ⟨-, g', rfl⟩ hne
  have hl : (Rb).Laws := lawsb
  have hAv := fun z (hz : cellAvail Y Np R' X E z) => cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') hz
  have hmul := fun a b (ha : cellAvail Y Np R' X E a) (hb : cellAvail Y Np R' X E b) =>
    cellAvail_prod (Y := Y) (Np := Np) (R' := R') ha hb
  have hdisj : ∀ h ∈ I.rootSet c₀ ((Rb).slotAction g *ᵥ (Rb).root),
      h ∉ I.rootSet c₀ ((Rb).slotAction g' *ᵥ (Rb).root) := by
    intro h hh hh'
    exact hne (by rw [I.rootSet_eq_of_mem hh hh'])
  have r := RecordDatum.prod_cutSums_eq_zero hl hAv hmul _ _
    (fun h hh => I.classRoot_minimalAvail (hseed g) (I.classRoot_of_mem hh))
    (fun h hh => I.classRoot_minimalAvail (hseed g') (I.classRoot_of_mem hh)) hdisj
    (RecordDatum.LetterAlgebra.IsAtom.isCentral hc) (RecordDatum.LetterAlgebra.IsAtom.idem hc)
  kernel_exact r

/-- **The class corner of a seed lies above its member** `s c₀` (Lemma 15.17). -/
theorem CellBentData.prod_rootClassCorner_of_le (I : CellBentData Y Np R' X E) {c₀ s z : (Rb).Reg → X.L.K}
    (hs : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) s) (hc : AtI c₀)
    (hz : (Rb).prod z ((Rb).prod s c₀) = z) :
    (Rb).prod z (∑ h ∈ I.rootSet c₀ s, (Rb).prod h c₀) = z := by
  have hl : (Rb).Laws := lawsb
  have hAv := fun z (hz : cellAvail Y Np R' X E z) => cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') hz
  have hmul := fun a b (ha : cellAvail Y Np R' X E a) (hb : cellAvail Y Np R' X E b) =>
    cellAvail_prod (Y := Y) (Np := Np) (R' := R') ha hb
  have hk := RecordDatum.prod_cut_sum_self hl hAv hmul (I.rootSet c₀ s)
    (fun h hh => I.classRoot_minimalAvail hs (I.classRoot_of_mem hh))
    (RecordDatum.LetterAlgebra.IsAtom.isCentral hc) (RecordDatum.LetterAlgebra.IsAtom.idem hc)
    (I.mem_rootSet (c₀ := c₀) hs (Relation.EqvGen.refl s))
  have r := RecordDatum.prod_eq_of_le_of_le hl hk hz
  kernel_exact r

/-- **The class corners are scalars of the whole lifts of the cell** (Theorem 15.1 and Lemma 15.17): sums of cuts of
the corner by minimal available roots, each passing every vacuum of the cell. -/
theorem CellBentData.rootClass_scalar (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (B : BentCellPremises Y Np R' X E)
    (hat : ∀ c₀, AtI c₀ → (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb)) :
    ∀ {c₀ c : (Rb).Reg → X.L.K}, I.RootClass c₀ c → (RecordDatum.WireCell.lifts B.Cw).Scalar c := by
  rintro c₀ c ⟨hc, g, rfl⟩
  have hv := B.memberVacua_of_available rd hw hRP I.ClassMember fun c₀ e he => by
    obtain ⟨h, hm, hhc, hi, he'⟩ := I.classMember_root hseed he
    exact ⟨hat c₀ he.1, h, hhc, hi, hm.2.1, hm.1, he'⟩
  refine RecordDatum.WholeLifts.scalar_finsum _ _ _ fun h hh => ?_
  have hmem : I.ClassMember c₀ ((Rb).prod h c₀) := ⟨hc, g, h, I.classRoot_of_mem hh, rfl⟩
  have hm := I.classRoot_minimalAvail (hseed g) (I.classRoot_of_mem hh)
  have hhc := (cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') hm.1).1
  have hA : RecordDatum.RecordVacua.AvailableCuts B.Cw.vacua (· = (Rb).prod h c₀) := by
    rintro v z rfl
    exact hv c₀ _ hmem v
  exact RecordDatum.WireCell.lifts_scalar_of_available B.hC hA rfl
    ((Rb).isCentral_prod (lawsb) hhc (RecordDatum.LetterAlgebra.IsAtom.isCentral hc))

/-- **The class corners are cuts of sums of orthogonal available roots** (Lemma 15.17): the class corner of a slot
translate `s` of the root is `Σ_{h} h c₀` over its roots, minimal available central idempotents with actual image,
pairwise orthogonal, each passing the vacua by the projection rule at the empty word and so a scalar of the whole
lifts. -/
theorem CellBentData.rootClass_roots (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (B : BentCellPremises Y Np R' X E)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb)) :
    ∀ {c₀ c : (Rb).Reg → X.L.K}, I.RootClass c₀ c → ∃ s : Finset ((Rb).Reg → X.L.K),
      (∀ h ∈ s, (Rb).IsCentral h ∧ (Rb).prod h h = h ∧ (RecordDatum.WireCell.lifts B.Cw).Scalar h ∧
        (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R'
          (fun a => X.L.complexEmbedding (h a))) ∧
      (∀ h ∈ s, ∀ h' ∈ s, h ≠ h' → (Rb).prod h h' = 0) ∧ c = ∑ h ∈ s, (Rb).prod h c₀ := by
  rintro c₀ c ⟨-, g, rfl⟩
  have hl : (Rb).Laws := lawsb
  have hAv := fun z (hz : cellAvail Y Np R' X E z) => cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') hz
  have hmul := fun a b (ha : cellAvail Y Np R' X E a) (hb : cellAvail Y Np R' X E b) =>
    cellAvail_prod (Y := Y) (Np := Np) (R' := R') ha hb
  refine ⟨I.rootSet c₀ ((Rb).slotAction g *ᵥ (Rb).root), fun h hh => ?_, fun h hh h' hh' hne => ?_, rfl⟩
  · have hm := I.classRoot_minimalAvail (hseed g) (I.classRoot_of_mem hh)
    obtain ⟨hhc, hi⟩ := hAv h hm.1
    have hne : (fun a => X.L.complexEmbedding (h a)) ≠ 0 := by
      intro hz
      apply hm.2.1
      funext a
      exact X.L.complexEmbedding.injective ((congrFun hz a).trans (map_zero _).symm)
    have hact := hm.1.2.2.resolve_left hne
    have hA := LinePlacement.realized_flatConj hRP R'.iso (fun g => local_adjoint C Y.conj Y.keep g) B.Fl B.hreal
      (FrobNewCodes.Placement.bendAdjoin_realized_ocut_of_act Np R' Y X E rd h hact)
    have hav := RecordDatum.RecordVacua.availableCuts_of_projRule B.Fl hw hhc hi hA
    exact ⟨hhc, hi, RecordDatum.WireCell.lifts_scalar_of_available B.hC hav rfl hhc, hact⟩
  · exact RecordDatum.MinimalAvail.prod_eq_zero_of_ne hl hAv hmul
      (I.classRoot_minimalAvail (hseed g) (I.classRoot_of_mem hh))
      (I.classRoot_minimalAvail (hseed g) (I.classRoot_of_mem hh')) hne

set_option maxHeartbeats 200000
/-- **The class corners cover the atoms below the cut of the corner by the root** (Lemma 15.17,
Theorem 15.1): the class of the root itself. -/
theorem CellBentData.rootClass_cover_root (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (B : BentCellPremises Y Np R' X E) (hta : ∀ c₀, (SAB).IsAtom c₀ → AtI c₀) :
    ∀ c₀ : (Rb).Reg → (Ib).L.K, (SAB).IsAtom c₀ → ∑ i, (Rb).reading i * c₀ i = 1 →
      ∀ e : (RecordDatum.WireCell.lifts B.Cw).Atom, (Rb).prod e.1 ((Rb).prod (Rb).root c₀) = e.1 →
        ∃ c, I.RootClass c₀ c ∧ (Rb).prod e.1 c = e.1 := by
  intro c₀ hc₀ _ e he
  have he' : (Rb).prod e.1 ((Rb).prod ((Rb).slotAction 1 *ᵥ (Rb).root) c₀) = e.1 := by
    rw [(lawsb).slotAction_one, Matrix.one_mulVec]
    exact he
  exact ⟨_, ⟨hta c₀ hc₀, 1, rfl⟩, I.prod_rootClassCorner_of_le (hseed 1) (hta c₀ hc₀) he'⟩

/-- **The class corners cover every atom below the corner at its translated reading** (Theorem 15.1 and Lemma 15.17): an
atom `e ≤ c₀` with `ζ(α_{g⁻¹} e) = 1` lies below the member `(α_g h₀) c₀` (`CellBentData.atom_le_seedMember`) and so
below the class corner of `α_g h₀`. -/
theorem CellBentData.rootClass_cover (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (B : BentCellPremises Y Np R' X E)
    (hat : ∀ c₀, AtI c₀ → (SAB).IsAtom c₀) (hta : ∀ c₀, (SAB).IsAtom c₀ → AtI c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb)) :
    ∀ c₀ : (Rb).Reg → (Ib).L.K, (SAB).IsAtom c₀ → ∑ i, (Rb).reading i * c₀ i = 1 →
      ∀ e : (RecordDatum.WireCell.lifts B.Cw).Atom, (Rb).prod e.1 c₀ = e.1 → ∀ g : (Ib).datum.Perms,
        ∑ i, (Rb).reading i * ((Rb).slotAction g⁻¹ *ᵥ e.1) i = 1 →
          ∃ c, I.RootClass c₀ c ∧ (Rb).prod e.1 c = e.1 := by
  intro c₀ hc₀ _ e he g hread
  exact ⟨_, ⟨hta c₀ hc₀, g, rfl⟩, I.prod_rootClassCorner_of_le (hseed g) (hta c₀ hc₀)
    (I.atom_le_seedMember hseed rd B hat hw hRP (hta c₀ hc₀) e he g hread)⟩

set_option maxHeartbeats 1200000
/-- **The classes are closed under live transport and its reverse** (Lemma 15.17): every class corner is
the sum of finitely many members below it, and the readers carry a member at which they live to a member of the class
and are reached from one; this is the body of `ClassLiveTransport R' X E I.ClassMember I.RootClass`. -/
theorem CellBentData.rootClass_liveTransport (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (hpass : ∀ c₀, AtI c₀ → ∀ a, RecordDatum.ocut (Rb) c₀ (rdW a) = RecordDatum.rcut (lawsb) c₀ (rdW a))
    (hT : ∀ c₀ (g : (Rb).Perms), AtI c₀ → I.RootTransports c₀ ((Rb).slotAction g *ᵥ (Rb).root)) :
    ∀ c₀ c, I.RootClass c₀ c → ∃ (ι : Type) (_ : Fintype ι) (m : ι → (Rb).Reg → X.L.K),
      (∀ i, I.ClassMember c₀ (m i)) ∧ c = ∑ i, m i ∧ (∀ i, (Rb).prod (m i) c = m i) ∧
      ∀ a : Fin (Ib).datum.slotMatePieces,
        (∀ i, RecordDatum.ocut (Rb) (m i) (rdW a) ≠ 0 →
          ∃ j, RecordDatum.ocut (Rb) (m i) (rdW a) = RecordDatum.rcut (lawsb) (m j) (rdW a)) ∧
        (∀ j, RecordDatum.rcut (lawsb) (m j) (rdW a) ≠ 0 →
          ∃ i, RecordDatum.ocut (Rb) (m i) (rdW a) = RecordDatum.rcut (lawsb) (m j) (rdW a)) := by
  rintro c₀ c ⟨hc, g, rfl⟩
  have hl : (Rb).Laws := lawsb
  have hAv := fun z (hz : cellAvail Y Np R' X E z) => cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') hz
  have hmul := fun a b (ha : cellAvail Y Np R' X E a) (hb : cellAvail Y Np R' X E b) =>
    cellAvail_prod (Y := Y) (Np := Np) (R' := R') ha hb
  have hc₀ := RecordDatum.LetterAlgebra.IsAtom.isCentral hc
  have hcc := RecordDatum.LetterAlgebra.IsAtom.idem hc
  have hmin : ∀ h ∈ I.rootSet c₀ ((Rb).slotAction g *ᵥ (Rb).root),
      RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h :=
    fun h hh => I.classRoot_minimalAvail (hseed g) (I.classRoot_of_mem hh)
  refine ⟨I.rootSet c₀ ((Rb).slotAction g *ᵥ (Rb).root), inferInstance, fun i => (Rb).prod i.1 c₀,
    fun i => ⟨hc, g, i.1, I.classRoot_of_mem i.2, rfl⟩, (Finset.sum_coe_sort _ _).symm,
    fun i => RecordDatum.prod_cut_sum_self hl hAv hmul _ hmin hc₀ hcc i.2, fun a => ⟨fun i hi => ?_, fun j hj => ?_⟩⟩
  · have hi' : RecordDatum.ocut (Rb) i.1 (RecordDatum.ocut (Rb) c₀ (rdW a)) ≠ 0 := by
      intro h0
      apply hi
      have r := RecordDatum.ocut_cut_eq hl i.1 c₀ (rdW a)
      kernel_exact r.trans h0
    obtain ⟨k, hk, heq⟩ := (hT c₀ g hc i.1 (I.classRoot_of_mem i.2) a).1 hi'
    obtain ⟨hkc, -⟩ := hAv k hk.1
    have hkr : I.ClassRoot c₀ ((Rb).slotAction g *ᵥ (Rb).root) k :=
      Relation.EqvGen.trans _ _ _ (I.classRoot_of_mem i.2)
        (Relation.EqvGen.rel _ _ ⟨hmin i.1 i.2, hk, a, Or.inr heq⟩)
    refine ⟨⟨k, I.mem_rootSet (hseed g) hkr⟩, ?_⟩
    have r := RecordDatum.ocut_cut_eq_rcut_cut (laws := hl) (c₀ := c₀) (h := i.1) (k := k) (Θ := rdW a) hc₀ hkc
      (hpass c₀ hc a) heq
    kernel_exact r
  · obtain ⟨hjc, -⟩ := hAv j.1 (hmin j.1 j.2).1
    have hj' : RecordDatum.rcut (lawsb) j.1 (RecordDatum.ocut (Rb) c₀ (rdW a)) ≠ 0 := by
      intro h0
      apply hj
      have r := RecordDatum.rcut_cut_eq hc₀ hjc (hpass c₀ hc a)
      kernel_exact r.trans h0
    obtain ⟨e, he, heq⟩ := (hT c₀ g hc j.1 (I.classRoot_of_mem j.2) a).2 hj'
    have her : I.ClassRoot c₀ ((Rb).slotAction g *ᵥ (Rb).root) e :=
      Relation.EqvGen.trans _ _ _ (I.classRoot_of_mem j.2)
        (Relation.EqvGen.rel _ _ ⟨hmin j.1 j.2, he, a, Or.inl heq⟩)
    refine ⟨⟨e, I.mem_rootSet (hseed g) her⟩, ?_⟩
    have r := RecordDatum.ocut_cut_eq_rcut_cut (laws := hl) (c₀ := c₀) (h := e) (k := j.1) (Θ := rdW a) hc₀ hjc
      (hpass c₀ hc a) heq
    kernel_exact r

set_option maxHeartbeats 200000

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
