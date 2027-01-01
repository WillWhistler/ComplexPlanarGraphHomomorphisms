module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellMemberRoots
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAtomSlots
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The classes of the slot translates of the root below a corner (Lemma 15.17, Theorem 15.1)

Lemma 15.17 (the transport `h Y = Y k` of minimal available projections and its inverse; the copies),
Theorem 15.1 (the type is fixed along live transport while the support moves per reader).

Generic (`RecordDatum`): distinct minimal available projections are orthogonal
(`MinimalAvail.prod_eq_zero_of_ne`), so the cuts `h c₀` of a corner by a finite family of them sum to a corner below
which each lies (`prod_cut_sum_self`); a transport `h (c₀ Θ) = (c₀ Θ) k` of the roots through a reader cut by a corner
passing the reader is the transport `(h c₀) Θ = Θ (k c₀)` of the members (`ocut_cut_eq_rcut_cut`).

At the cell, the seeds are the slot translates `α_g h` of the root (`CellBentData.SeedMember`); the class corner of a
seed at a corner `c₀` is the sum of the cuts `h c₀` of the corner by the roots of its class
(`CellBentData.classRoots`, `CellBentData.SeedClass`). Given the local transports in both directions at every root of
a class (`CellBentData.SeedTransports`: Lemma 15.17 at one live chart, with the positions carried), the classes are
finite families of members below their corners closed under live transport and its reverse
(`CellBentData.seedClass_liveTransport`, the body of `ClassLiveTransport`).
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

/-- **Distinct minimal available projections are orthogonal** (Section 15). -/
theorem MinimalAvail.prod_eq_zero_of_ne (hl : R.Laws) {Av : (R.Reg → L.K) → Prop}
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z) (hmul : ∀ x y, Av x → Av y → Av (R.prod x y))
    {h h' : R.Reg → L.K} (hh : R.MinimalAvail Av h) (hh' : R.MinimalAvail Av h') (hne : h ≠ h') :
    R.prod h h' = 0 := by
  obtain ⟨hc, hi⟩ := hAv h hh.1
  obtain ⟨hc', hi'⟩ := hAv h' hh'.1
  have hx := hmul h h' hh.1 hh'.1
  have h1 : R.prod (R.prod h h') h = R.prod h h' := by
    rw [R.prod_assoc hl, R.prod_comm_of_central hc' h, ← R.prod_assoc hl, hi]
  have h2 : R.prod (R.prod h h') h' = R.prod h h' := by rw [R.prod_assoc hl, hi']
  rcases hh.2.2 _ hx h1 with z | e1
  · exact z
  rcases hh'.2.2 _ hx h2 with z | e2
  · exact z
  exact absurd (e1.symm.trans e2) hne

/-- The product of two cuts of a central idempotent is the cut by the product. -/
theorem prod_cut_cut (hl : R.Laws) {c₀ h h' : R.Reg → L.K} (hc : R.IsCentral c₀) (hcc : R.prod c₀ c₀ = c₀) :
    R.prod (R.prod h c₀) (R.prod h' c₀) = R.prod (R.prod h h') c₀ := by
  rw [R.prod_assoc hl, ← R.prod_assoc hl c₀, R.prod_comm_of_central hc h', R.prod_assoc hl h' c₀, hcc,
    ← R.prod_assoc hl]

/-- **The cuts of a corner by finitely many minimal available projections lie below their sum** (Section 15). -/
theorem prod_cut_sum_self (hl : R.Laws) {Av : (R.Reg → L.K) → Prop}
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z) (hmul : ∀ x y, Av x → Av y → Av (R.prod x y))
    (F : Finset (R.Reg → L.K)) (hF : ∀ h ∈ F, R.MinimalAvail Av h) {c₀ : R.Reg → L.K} (hc : R.IsCentral c₀)
    (hcc : R.prod c₀ c₀ = c₀) {h : R.Reg → L.K} (hh : h ∈ F) :
    R.prod (R.prod h c₀) (∑ j ∈ F, R.prod j c₀) = R.prod h c₀ := by
  rw [R.prod_sum_right]
  rw [Finset.sum_eq_single h (fun j hj hjh => by
    rw [prod_cut_cut hl hc hcc, MinimalAvail.prod_eq_zero_of_ne hl hAv hmul (hF h hh) (hF j hj) (Ne.symm hjh),
      R.prod_zero_left']) (fun hn => absurd hh hn)]
  rw [prod_cut_cut hl hc hcc, (hAv h (hF h hh).1).2]

variable {laws : R.Laws}

/-- **A transport of the roots through a cut reader is a transport of the members**: if `c₀` passes `Θ` and
`h (c₀ Θ) = (c₀ Θ) k`, then `(h c₀) Θ = Θ (k c₀)`. -/
theorem ocut_cut_eq_rcut_cut {c₀ h k : R.Reg → L.K} (hc : R.IsCentral c₀) (hk : R.IsCentral k)
    {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hpass : ocut R c₀ Θ = rcut laws c₀ Θ)
    (heq : ocut R h (ocut R c₀ Θ) = rcut laws k (ocut R c₀ Θ)) :
    ocut R (R.prod h c₀) Θ = rcut laws (R.prod k c₀) Θ := by
  have hl := laws
  calc ocut R (R.prod h c₀) Θ = ocut R h (ocut R c₀ Θ) := (ocut_ocut laws h c₀ Θ).symm
    _ = rcut laws k (ocut R c₀ Θ) := heq
    _ = rcut laws k (rcut laws c₀ Θ) := by rw [hpass]
    _ = rcut laws (R.prod c₀ k) Θ := rcut_rcut hc hk Θ
    _ = rcut laws (R.prod k c₀) Θ := by rw [R.prod_comm_of_central hc k]

/-- The left cut by a member is the left cut of the cut reader by its root. -/
theorem ocut_cut_eq (hl : R.Laws) (h c₀ : R.Reg → L.K) {b : Fin R.letters} (Θ : R.OMap [b] [b]) :
    ocut R (R.prod h c₀) Θ = ocut R h (ocut R c₀ Θ) := (ocut_ocut hl h c₀ Θ).symm

/-- The right cut by a member is the right cut of the cut reader by its root, when the corner passes the reader. -/
theorem rcut_cut_eq {c₀ k : R.Reg → L.K} (hc : R.IsCentral c₀) (hk : R.IsCentral k)
    {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hpass : ocut R c₀ Θ = rcut laws c₀ Θ) :
    rcut laws (R.prod k c₀) Θ = rcut laws k (ocut R c₀ Θ) := by
  rw [hpass, rcut_rcut hc hk Θ, R.prod_comm_of_central hc k]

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

/-- **The members of the classes of the slot translates of the root**: the members below `c₀` in the
class of a seed `α_g h`. -/
def CellBentData.SeedMember (I : CellBentData Y Np R' X E) (c₀ e : (Rb).Reg → X.L.K) : Prop :=
  ∃ g : (Rb).Perms, I.CutMember ((Rb).slotAction g *ᵥ (Rb).root) c₀ e

open Classical in
/-- **The roots of the class of a seed at a corner**: the central idempotents that are roots there (finitely many). -/
def CellBentData.classRoots (I : CellBentData Y Np R' X E) (c₀ s : (Rb).Reg → X.L.K) : Finset ((Rb).Reg → X.L.K) :=
  (RecordDatum.finite_centralIdem (lawsb)).toFinset.filter fun h => I.CutRoot c₀ s h

/-- **The class corners**: at a reading atom `c₀`, the sum of the cuts `h c₀` by the roots of the class
of a seed `α_g h`. -/
def CellBentData.SeedClass (I : CellBentData Y Np R' X E) (c₀ c : (Rb).Reg → X.L.K) : Prop :=
  AtI c₀ ∧ ∃ g : (Rb).Perms, c = ∑ h ∈ I.classRoots c₀ ((Rb).slotAction g *ᵥ (Rb).root), (Rb).prod h c₀

/-- **The local transports of the roots of a class in both directions** (Lemma 15.17 at one live chart, its proof
steps 1 and 4): at every root `h` of the class of `s` at `c₀` and every slot piece, a live left cut
`h (c₀ Θ)` is `(c₀ Θ) k` for a minimal available `k`, and a live right cut `(c₀ Θ) h` is `e (c₀ Θ)` for a minimal
available `e`, with the positions of the copied pairs above `h` carried. -/
def CellBentData.SeedTransports (I : CellBentData Y Np R' X E) (c₀ s : (Rb).Reg → X.L.K) : Prop :=
  ∀ h, I.CutRoot c₀ s h → ∀ p : Fin (Ib).datum.slotMatePieces,
    (RecordDatum.ocut (Rb) h (RecordDatum.ocut (Rb) c₀ (rdW p)) ≠ 0 →
      ∃ k, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) k ∧
        RecordDatum.ocut (Rb) h (RecordDatum.ocut (Rb) c₀ (rdW p)) =
          RecordDatum.rcut (lawsb) k (RecordDatum.ocut (Rb) c₀ (rdW p)) ∧
        (∀ c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
          X.complexData.prod (fun a => X.L.complexEmbedding (h a)) (N.copiedPointPattern R' c.1 c.2) =
              (fun a => X.L.complexEmbedding (h a)) →
            X.complexData.prod (fun a => X.L.complexEmbedding (k a)) (N.copiedPointPattern R' c.1 c.2) =
              fun a => X.L.complexEmbedding (k a))) ∧
    (RecordDatum.rcut (lawsb) h (RecordDatum.ocut (Rb) c₀ (rdW p)) ≠ 0 →
      ∃ e, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) e ∧
        RecordDatum.ocut (Rb) e (RecordDatum.ocut (Rb) c₀ (rdW p)) =
          RecordDatum.rcut (lawsb) h (RecordDatum.ocut (Rb) c₀ (rdW p)) ∧
        (∀ c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
          X.complexData.prod (fun a => X.L.complexEmbedding (h a)) (N.copiedPointPattern R' c.1 c.2) =
              (fun a => X.L.complexEmbedding (h a)) →
            X.complexData.prod (fun a => X.L.complexEmbedding (e a)) (N.copiedPointPattern R' c.1 c.2) =
              fun a => X.L.complexEmbedding (e a)))

/-- A root cut at a minimal available state lies in the class roots. -/
theorem CellBentData.mem_classRoots (I : CellBentData Y Np R' X E) {c₀ s h : (Rb).Reg → X.L.K}
    (hs : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) s) (hh : I.CutRoot c₀ s h) :
    h ∈ I.classRoots c₀ s := by
  classical
  unfold CellBentData.classRoots
  obtain ⟨hc, hi⟩ := cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') (I.cutRoot_minimalAvail hs hh).1
  exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hc, hi⟩, hh⟩

/-- A class root is a cut root. -/
theorem CellBentData.cutRoot_of_mem (I : CellBentData Y Np R' X E) {c₀ s h : (Rb).Reg → X.L.K}
    (hh : h ∈ I.classRoots c₀ s) : I.CutRoot c₀ s h := by
  classical
  unfold CellBentData.classRoots at hh
  exact (Finset.mem_filter.mp hh).2

set_option maxHeartbeats 1200000 in
/-- **The classes of the slot translates of the root are closed under live transport and its
reverse** (Lemma 15.17): every class corner is the sum of finitely many members of the class below
it, and the readers carry a
member at which they live to a member of the class and are reached from one; this is the body of
`ClassLiveTransport R' X E I.SeedMember I.SeedClass`. -/
theorem CellBentData.seedClass_liveTransport (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (hpass : ∀ c₀, AtI c₀ → ∀ a, RecordDatum.ocut (Rb) c₀ (rdW a) = RecordDatum.rcut (lawsb) c₀ (rdW a))
    (hT : ∀ c₀ (g : (Rb).Perms), AtI c₀ → I.SeedTransports c₀ ((Rb).slotAction g *ᵥ (Rb).root)) :
    ∀ c₀ c, I.SeedClass c₀ c → ∃ (ι : Type) (_ : Fintype ι) (m : ι → (Rb).Reg → X.L.K),
      (∀ i, I.SeedMember c₀ (m i)) ∧ c = ∑ i, m i ∧ (∀ i, (Rb).prod (m i) c = m i) ∧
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
  have hmin : ∀ h ∈ I.classRoots c₀ ((Rb).slotAction g *ᵥ (Rb).root),
      RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h :=
    fun h hh => I.cutRoot_minimalAvail (hseed g) (I.cutRoot_of_mem hh)
  refine ⟨I.classRoots c₀ ((Rb).slotAction g *ᵥ (Rb).root), inferInstance, fun i => (Rb).prod i.1 c₀,
    fun i => ⟨g, hc, i.1, I.cutRoot_of_mem i.2, rfl⟩, (Finset.sum_coe_sort _ _).symm,
    fun i => RecordDatum.prod_cut_sum_self hl hAv hmul _ hmin hc₀ hcc i.2, fun a => ⟨fun i hi => ?_, fun j hj => ?_⟩⟩
  · have hi' : RecordDatum.ocut (Rb) i.1 (RecordDatum.ocut (Rb) c₀ (rdW a)) ≠ 0 := by
      intro h0
      apply hi
      have r := RecordDatum.ocut_cut_eq hl i.1 c₀ (rdW a)
      kernel_exact r.trans h0
    obtain ⟨k, hk, heq, hpos⟩ := (hT c₀ g hc i.1 (I.cutRoot_of_mem i.2) a).1 hi'
    obtain ⟨hkc, hki⟩ := hAv k hk.1
    have hkr : I.CutRoot c₀ ((Rb).slotAction g *ᵥ (Rb).root) k :=
      CellBentData.CutRoot.reverse a (I.cutRoot_of_mem i.2) hkc hki hpos heq hk
    refine ⟨⟨k, I.mem_classRoots (hseed g) hkr⟩, ?_⟩
    have r := RecordDatum.ocut_cut_eq_rcut_cut (laws := hl) (c₀ := c₀) (h := i.1) (k := k) (Θ := rdW a) hc₀ hkc
      (hpass c₀ hc a) heq
    kernel_exact r
  · have hj' : RecordDatum.rcut (lawsb) j.1 (RecordDatum.ocut (Rb) c₀ (rdW a)) ≠ 0 := by
      obtain ⟨hjc, -⟩ := hAv j.1 (hmin j.1 j.2).1
      intro h0
      apply hj
      have r := RecordDatum.rcut_cut_eq hc₀ hjc (hpass c₀ hc a)
      kernel_exact r.trans h0
    obtain ⟨e, he, heq, hpos⟩ := (hT c₀ g hc j.1 (I.cutRoot_of_mem j.2) a).2 hj'
    obtain ⟨hec, hei⟩ := hAv e he.1
    obtain ⟨hjc, -⟩ := hAv j.1 (hmin j.1 j.2).1
    have her : I.CutRoot c₀ ((Rb).slotAction g *ᵥ (Rb).root) e :=
      CellBentData.CutRoot.transport a (I.cutRoot_of_mem j.2) hec hei hpos heq he
    refine ⟨⟨e, I.mem_classRoots (hseed g) her⟩, ?_⟩
    have r := RecordDatum.ocut_cut_eq_rcut_cut (laws := hl) (c₀ := c₀) (h := e) (k := j.1) (Θ := rdW a) hc₀ hjc
      (hpass c₀ hc a) heq
    kernel_exact r

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
