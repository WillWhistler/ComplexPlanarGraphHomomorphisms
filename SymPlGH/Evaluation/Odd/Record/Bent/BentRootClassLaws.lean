module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRootClasses
public import SymPlGH.Evaluation.Odd.Record.ClassCornerClosed
public import SymPlGH.Evaluation.Odd.Record.EntryBentMember
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The class corners of the slot translates of the root pass the readers and are closed below (Lemma 15.17)

Lemma 15.17 (a class closed under the live transport of the readers and its reverse
passes them), Lemmas 15.18 and 15.24.

The class corners `CellBentData.RootClass` (sums of the cuts `h c₀` by the roots of the class of a slot translate of
the root) are closed under live transport and its reverse (`CellBentData.rootClass_liveTransport`). Summing the live
equations gives the passage of the readers of the slot pieces and the genuine dual pieces
(`CellBentData.rootClass_classMates`), hence of the readers of the slot pieces (`CellBentData.rootClass_classReaders`).
A class corner is a central idempotent (`CellBentData.rootClass_centralIdem`) and a scalar of the whole lifts
(`CellBentData.rootClass_scalar`); passing its readers, the atoms below it are closed under the paths of the readers
cut by it (`CellBentData.rootClass_classClosed`, through `BentCellPremises.classClosed_of_classReaders`).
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

set_option hygiene false in
local notation "slotW" => RecordDatum.wireSlotReader (Wb) (lawsb)

/-- **Class corners passing the readers of the pieces pass the readers of the slot pieces** (Section 15). -/
theorem BentCellPremises.classReaders_of_classMates (B : BentCellPremises Y Np R' X E)
    (Mc : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) (hm : B.ClassMates Mc) : B.ClassReaders Mc :=
  fun c₀ c hc => RecordDatum.ocut_eq_rcut_wireSlotReader (Ib).laws (hWb) (hm c₀ c hc)

/-- **Scalar idempotent class corners passing the readers of the slot pieces are closed below** (Lemma 15.17): the
atoms below each class corner are closed under the paths of the readers cut by it. -/
theorem BentCellPremises.classClosed_of_classReaders (B : BentCellPremises Y Np R' X E)
    (Mc : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (hS : ∀ c₀ c, Mc c₀ c → (RecordDatum.WireCell.lifts B.Cw).Scalar c)
    (hidem : ∀ c₀ c, Mc c₀ c → (Rb).prod c c = c) (hr : B.ClassReaders Mc) : B.ClassClosed Mc :=
  fun c₀ c hc => RecordDatum.WholeLifts.closedBelow_cutReaders_of_passes slotW (hS c₀ c hc) (hidem c₀ c hc)
    (hr c₀ c hc)

/-- **The class corners are central idempotents below their members** (Section 15): each is the sum of its members,
each member a central element below the class corner. -/
theorem CellBentData.rootClass_centralIdem (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (hpass : ∀ c₀, AtI c₀ → ∀ a, RecordDatum.ocut (Rb) c₀ (rdW a) = RecordDatum.rcut (lawsb) c₀ (rdW a))
    (hT : ∀ c₀ (g : (Rb).Perms), AtI c₀ → I.RootTransports c₀ ((Rb).slotAction g *ᵥ (Rb).root)) :
    ∀ {c₀ c : (Rb).Reg → X.L.K}, I.RootClass c₀ c → (Rb).IsCentral c ∧ (Rb).prod c c = c := by
  intro c₀ c hc
  obtain ⟨ι, _, m, hm, rfl, hb, -⟩ := I.rootClass_liveTransport hseed hpass hT c₀ c hc
  have hcen : ∀ i, (Rb).IsCentral (m i) := fun i => by
    obtain ⟨h, -, hhc, -, he⟩ := I.classMember_root hseed (hm i)
    rw [← he]
    exact (Rb).isCentral_prod (lawsb) hhc (RecordDatum.LetterAlgebra.IsAtom.isCentral (hm i).1)
  exact ⟨(Rb).isCentral_sum Finset.univ m fun i _ => hcen i, RecordDatum.prod_finsum_eq_of_forall m _ hb⟩

/-- **The class corners pass the readers of the slot pieces and the genuine dual pieces**
(Lemma 15.17): summing the live equations `m_i Θ = Θ m_j` of the members closed under live transport and its reverse. -/
theorem CellBentData.rootClass_classMates (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (hpass : ∀ c₀, AtI c₀ → ∀ a, RecordDatum.ocut (Rb) c₀ (rdW a) = RecordDatum.rcut (lawsb) c₀ (rdW a))
    (hT : ∀ c₀ (g : (Rb).Perms), AtI c₀ → I.RootTransports c₀ ((Rb).slotAction g *ᵥ (Rb).root))
    (B : BentCellPremises Y Np R' X E) : B.ClassMates I.RootClass := by
  intro c₀ c hc a
  obtain ⟨ι, _, m, hm, rfl, hb, htr⟩ := I.rootClass_liveTransport hseed hpass hT c₀ c hc
  have hcen : ∀ i, (Rb).IsCentral (m i) := fun i => by
    obtain ⟨h, -, hhc, -, he⟩ := I.classMember_root hseed (hm i)
    rw [← he]
    exact (Rb).isCentral_prod (lawsb) hhc (RecordDatum.LetterAlgebra.IsAtom.isCentral (hm i).1)
  exact RecordDatum.ocut_eq_rcut_of_live_transport m hcen hb (rdW a) (htr a).1 (htr a).2

/-- **The class corners pass the readers of the slot pieces** (Lemma 15.17). -/
theorem CellBentData.rootClass_classReaders (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (hpass : ∀ c₀, AtI c₀ → ∀ a, RecordDatum.ocut (Rb) c₀ (rdW a) = RecordDatum.rcut (lawsb) c₀ (rdW a))
    (hT : ∀ c₀ (g : (Rb).Perms), AtI c₀ → I.RootTransports c₀ ((Rb).slotAction g *ᵥ (Rb).root))
    (B : BentCellPremises Y Np R' X E) : B.ClassReaders I.RootClass :=
  B.classReaders_of_classMates I.RootClass (I.rootClass_classMates hseed hpass hT B)

/-- **The atoms below each class corner are closed under the paths of the readers cut by it** (Lemma 15.17): the class
corners are scalar idempotents of the whole lifts passing the readers of the slot pieces. -/
theorem CellBentData.rootClass_classClosed (I : CellBentData Y Np R' X E)
    (hseed : ∀ g : (Rb).Perms, RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root))
    (hpass : ∀ c₀, AtI c₀ → ∀ a, RecordDatum.ocut (Rb) c₀ (rdW a) = RecordDatum.rcut (lawsb) c₀ (rdW a))
    (hT : ∀ c₀ (g : (Rb).Perms), AtI c₀ → I.RootTransports c₀ ((Rb).slotAction g *ᵥ (Rb).root))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (B : BentCellPremises Y Np R' X E)
    (hat : ∀ c₀, AtI c₀ → (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hRP : (WFPB).RootPieces R'.ι (lawsb)) : B.ClassClosed I.RootClass :=
  B.classClosed_of_classReaders I.RootClass (fun _ _ h => I.rootClass_scalar hseed rd B hat hw hRP h)
    (fun _ _ h => (I.rootClass_centralIdem hseed hpass hT h).2) (I.rootClass_classReaders hseed hpass hT B)

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
