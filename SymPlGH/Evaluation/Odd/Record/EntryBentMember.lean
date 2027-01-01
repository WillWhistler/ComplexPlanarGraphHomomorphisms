module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberCornerParts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberLaws
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberVacua
public import SymPlGH.Evaluation.Odd.Record.Member.MemberCornerGrams
public import SymPlGH.Evaluation.Odd.Record.EntryBentInputs
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostCellForm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The premises of the route at the members below the corners of the bend datum

Section 15, Lemmas 15.16, 15.17, 15.19 and 15.24, Theorem 15.20.

At an atom `c₀` of the scalars passing the embedded letters read as `1`, the route is read at the class corners `c`
below it (`Mb c₀ c`): sums of members of one type, closed under live reader transport and its reverse. With the
positions and carriers at the corner with types at the class corners (`RNatCell.BentCornerPartsMem`), a bound and the
block densities at the atoms below each class corner (`RNatCell.BentCornerDensitiesAt`), the class corners passing the
vacua (`RNatCell.BentCellPremises.MemberVacua`) and the class corners passing the readers of the slot
pieces and their genuine duals (`RNatCell.BentCellPremises.ClassMates`), the premises of the corner inputs hold at
every class corner (`RNatCell.BentCellPremises.cornerPremisesMem`): the exterior actions of the turned pair actions
of the host at its types, lawful when cut by it (`bentExterior_cut_laws_member`), and the Grams of the readers cut by
it (`RecordDatum.wireMemberGrams_of_grams`). With the closure of the atoms below a class corner under the paths of its
cut readers (`RNatCell.BentCellPremises.ClassClosed`, `RNatCell.BentCellPremises.ClassReaders`) and every top label
below a class corner (`RNatCell.BentCellPremises.MemberCover`) they give the premises of the route at the class
corners (`RNatCell.BentCellPremises.bentPremisesMem`) and the complete entries through the route entry at the class
corners (`rnatEntry_of_bentCellsMem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_qB_etc
  SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb Notation.lawsb Notation.wW Notation.dW Notation.HW
  Notation.baseW Notation.rdW Notation.hbW_hιW

variable {cell Np R' X E}

open scoped Notation.SAB

set_option hygiene false in
local notation "EXM" => FrobNewCodes.Placement.bentExterior R' X E B.Fl B.hH B.bp B.ξ (rdW) B.hfl e tyE
  (B.cornerType hc)

set_option hygiene false in
local notation "SCM" => slotCharts Np R' X E (Ib).datum.smSlotPiece (hbW) (hιW) e ((EXM).cut e).charts

set_option genInjectivity false
set_option genSizeOfSpec false
set_option maxHeartbeats 400000
include Np in
/-- **The block densities at a member below a corner** (Theorem 15.20 and Lemma 15.24): at a member
`e` below an atom `c₀` of the scalars passing the embedded letters, every piece at its type `tyE` at the member, a
bound
and, for every parity, lawful readings at the atoms below `e` and table of stored blocks over them with that bound, the
block densities at the atoms below `e`. -/
structure BentCornerDensitiesAt (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a)
    (B : BentCellPremises cell Np R' X E) (c₀ : (Rb).Reg → (Ib).L.K) (hc : (SAB).IsAtom c₀)
    (e : (Rb).Reg → (Ib).L.K) (tyE : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT) where
  bound : ℕ
  hden : ∀ (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ k : (WireCell.lifts B.Cw).Atom, (WireCell.lifts B.Cw).AtomReading (SCM).ty
      ((WireCell.lifts B.Cw).dim ∘ (SCM).ty) par k)
    (hρT : ∀ k : (WireCell.lifts B.Cw).Atom, (Rb).prod k.1 e = k.1 → (ρT k).Laws)
    (T : (WireCell.lifts B.Cw).StoredTable (CLB)
      (LegGens.sup (WholeLifts.LiftGen B.Cw.vacua.wholeLifts (EXM).toLocalActions.charts (qB))
        (B.Cw.vacua.VacGen (qB)))
      (SCM) ((WireCell.lifts B.Cw).dim ∘ (SCM).ty) (fun _ => par) ρT bound fun k => (Rb).prod k.1 e = k.1)
    (k : (WireCell.lifts B.Cw).Atom) (hk : (Rb).prod k.1 e = k.1),
    AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws B.hC) par hρT T) (SCM) e
      (WireCell.lifts_laws B.hC)
      ((WireCell.lifts B.Cw).split (WireCell.lifts_laws B.hC) fun a h => (wire_atom_split (Ib) (Wb) (hWb) hatoms a h).1)
      k hk (ρT k) (hρT k hk) (T.genDataAt k) (wembLetterDom (Wb) (Ib).laws) (T.AtBlock k)
set_option genInjectivity true
set_option genSizeOfSpec true
set_option maxHeartbeats 200000

include Np in
/-- **The members pass the vacua** (Lemmas 15.16 and 15.17: the projection rule at an available cut;
Section 15): every member
below a corner passes the projection of every vacuum of the cell. -/
def BentCellPremises.MemberVacua (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop :=
  ∀ c₀ e, Mb c₀ e → ∀ v, ocut (Rb) e (B.Cw.vacua.e v) = rcut (lawsb) e (B.Cw.vacua.e v)

include Np in
/-- **The class corners pass the readers of the slot pieces and their genuine duals** (Lemma 15.17:
a class closed under live reader transport and its reverse passes the readers and their mates): every class corner
`c` below a corner has `c Θ_a = Θ_a c` for the reader `Θ_a` of every slot mate piece. -/
def BentCellPremises.ClassMates (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop :=
  ∀ c₀ c, Mb c₀ c → ∀ a, ocut (Rb) c (rdW a) = rcut (lawsb) c (rdW a)

include Np in
/-- **The class corners pass the slot readers** (Lemma 15.17: a class closed under the transport of the readers
passes them): every class corner below a corner passes the reader of every slot piece. -/
def BentCellPremises.ClassReaders (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop :=
  ∀ c₀ c, Mb c₀ c → ∀ a, ocut (Rb) c (wireSlotReader (Wb) (lawsb) a) = rcut (lawsb) c (wireSlotReader (Wb) (lawsb) a)

include Np in
/-- **The atoms below a class corner are closed under the paths of its cut readers** (Lemma 15.17). -/
def BentCellPremises.ClassClosed (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop :=
  ∀ c₀ c, Mb c₀ c → ClosedBelow (WireCell.lifts B.Cw) (wireCornerReaders (Ib) (Wb) (hWb) c) c

include Np in
/-- **Every top label lies below a class corner** (Lemmas 15.17 and 15.24): at every corner
read as `1`, every atom of the whole lifts below it whose translate by a slot permutation reads as `1` lies below one
of its class corners (the class of the translated seed `α_g h c₀`). -/
def BentCellPremises.MemberCover (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop :=
  ∀ c₀ (_ : (SAB).IsAtom c₀) (_ : ∑ i, (Rb).reading i * c₀ i = 1) (k : (WireCell.lifts B.Cw).Atom),
    (Rb).prod k.1 c₀ = k.1 → ∀ g : (Ib).datum.Perms, ∑ i, (Rb).reading i * ((Rb).slotAction g⁻¹ *ᵥ k.1) i = 1 →
      ∃ e, Mb c₀ e ∧ (Rb).prod k.1 e = k.1

include Np in
/-- **Every atom below the root cut of a corner lies below a class corner** (Lemmas 15.17 and 15.24):
at every corner `c₀` read as `1`, every atom of the whole lifts below `h c₀`, `h` the root, lies below one of its class
corners. -/
def BentCellPremises.MemberCoverRoot (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop :=
  ∀ c₀ (_ : (SAB).IsAtom c₀) (_ : ∑ i, (Rb).reading i * c₀ i = 1) (k : (WireCell.lifts B.Cw).Atom),
    (Rb).prod k.1 ((Rb).prod (Rb).root c₀) = k.1 → ∃ e, Mb c₀ e ∧ (Rb).prod k.1 e = k.1

include Np in
/-- **Distinct class corners are orthogonal** (Theorem 15.1: the type is fixed along live transport,
so the reach classes
partition the atoms below a corner). -/
def BentCellPremises.ClassOrth (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop :=
  ∀ c₀ c c', Mb c₀ c → Mb c₀ c' → c ≠ c' → (Rb).prod c c' = 0

include Np in
/-- **The class corners are scalars of the whole lifts, cut sums of available roots** (Lemma 15.17: a sum of atoms of
the whole-lift scalars; the class corner `c = Σ_{h} h c₀` over finitely many orthogonal central idempotents `h` with
actual image, each a scalar of the whole lifts). -/
def BentCellPremises.ClassScalar (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop :=
  ∀ c₀ c, Mb c₀ c → (WireCell.lifts B.Cw).Scalar c ∧ ∃ s : Finset ((Rb).Reg → (Ib).L.K),
    (∀ h ∈ s, (Rb).IsCentral h ∧ (Rb).prod h h = h ∧ (WireCell.lifts B.Cw).Scalar h ∧
      (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
        (fun a => X.L.complexEmbedding (h a))) ∧
    (∀ h ∈ s, ∀ h' ∈ s, h ≠ h' → (Rb).prod h h' = 0) ∧ c = ∑ h ∈ s, (Rb).prod h c₀

include Np in
/-- **The block densities at the members below every corner** read as `1` with positions and carriers at the
members. -/
def BentCellPremises.CornerDensitiesMem (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a)
    (B : BentCellPremises cell Np R' X E) (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀), ∑ i, (Rb).reading i * c₀ i = 1 → ∀ tyM, BentCornerPartsMem B c₀ hc Mb tyM →
    ∀ e (he : Mb c₀ e), Nonempty (BentCornerDensitiesAt hatoms B c₀ hc e (tyM e he))

set_option maxHeartbeats 960000 in
include Np in
/-- **The premises of the corner inputs at a member** (Section 15, Theorems 15.1 and 15.20,
Lemmas 15.16, 15.17 and 17.24): the slot pieces and their genuine duals cut by the member, the
exterior actions of the turned pair actions
of the host at the types of the member (`BentCornerPremisesAt.ofBentExterior`), their laws cut by the member from the
carriers (`bentExterior_cut_laws_member`), the physical realizations of the caps, the readings, the cups and the
readers at the bend frame, and the Grams of the readers cut by the member from the dimension counts, the corner passing
the readers (`wireMemberGrams_of_grams`). -/
def BentCellPremises.cornerPremisesMem (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (B : BentCellPremises cell Np R' X E) {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) {c₀ : (Rb).Reg → (Ib).L.K} (hc : (SAB).IsAtom c₀)
    {tyM : ∀ e, Mb c₀ e → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerPartsMem B c₀ hc Mb tyM)
    {e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e) (Dn : BentCornerDensitiesAt hatoms B c₀ hc e (tyM e he))
    (hT : ∀ a, ocut (Rb) e (rdW a) = rcut (lawsb) e (rdW a)) :
    BentCornerPremisesAt cell Np R' X E B.Cw B.hC (wire_atom_split (Ib) (Wb) (hWb) hatoms) e :=
  have hk : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have heC : (Rb).IsCentral e := hMb.central c₀ e he
  have hes : (Rb).star e = e := MemberLaws.star R' X E hMb he
  have hee : (Rb).prod e e = e := hMb.idem c₀ e he
  have hec : (Rb).prod e c₀ = e := hMb.below c₀ e he
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hri : ∀ a, ocomp (lawsb) (rdW a) (rdW a) = rdW a := fun a =>
    wireSmReader_idem (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hG := wireMemberGrams_of_grams (Wb) (hWb) (fun a => (Ib).datum.obimod_smReader (Ib).laws a) heC hes hee
    (fun _ => heC) (fun _ => hes) (fun _ => hee) hT (fun _ => (B.Cw.dB : X.L.K))
    (fun a => (B.gram_spec hk a).1) (fun a => (B.gram_spec hk a).2.1) (fun a => (B.gram_spec hk a).2.2.1)
    (fun a => (B.gram_spec hk a).2.2.2)
  BentCornerPremisesAt.ofBentExterior cell Np R' X E rd hδ B.hC hav hsupp heC hes hee (rdW) hrdb hri
    (fun a => wireSmReader_adj (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) a)
    (Ib).datum.smSlotPiece (hbW) (hιW) B.Y B.hY
    (RecordVacua.readers_cutReaders (WireCell.record_laws B.hC) heC (hV c₀ e he) B.hrdV hrdb) B.hPV B.Fl B.hH B.bp
    B.ξ B.hξ B.hfl (tyM e he) (B.cornerType hc) (Pt.hlive e he)
    (FrobNewCodes.Placement.prod_inc_of_below (B.prod_inc_cornerType hc) hec)
    (FrobNewCodes.Placement.bentExterior_cut_laws_member B.hC B.hbp B.hbpw heC (hV c₀ e he) hee hec hrdb hri
      B.hrdV (Pt.hlive e he) (B.prod_inc_cornerType hc) Pt.hzl Pt.hzz (B.cornerInc_letterCentral hc)
      (B.cornerInc_idem hc) Pt.hsum Pt.hzw (B.cornerInc_prod hc) (Pt.K e he) (Pt.ρL e he) (Pt.ρR e he)
      (Pt.hcar e he))
    (Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _)
    (Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _)
    (fun c => Np.ophys_of_oRealized_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
      false hwire (B.Fl.obimod_φ c) (B.hreal c)) B.hbp_p
    (fun a => Np.ophys_ocup_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire _)
    (fun a => Np.ophys_wireSmReader_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
      false hwire a)
    hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2 Dn.bound Dn.hden

include Np in
/-- **The premises of the route at the bend datum at the members** (Section 15, Lemmas 15.16, 15.17 and 15.24): the
cell premises with the member laws, the members passing the vacua and the readers and covering
the top labels, the positions and carriers and the block densities at the members of every corner. -/
def BentCellPremises.bentPremisesMem (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (B : BentCellPremises cell Np R' X E) {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) (hT : B.ClassMates Mb)
    (hcr : B.ClassReaders Mb) (hcl : B.ClassClosed Mb) (hcov : B.MemberCover Mb) (hcovr : B.MemberCoverRoot Mb)
    (hor : B.ClassOrth Mb)
    (hS : B.ClassScalar Mb) (hP : B.CornerPartsMem Mb)
    (hD : B.CornerDensitiesMem hatoms Mb) :
    BentPremisesMem cell Np R' X E hatoms Mb :=
  ⟨⟨0, Nat.two_pos⟩, B.Cw, B.hC, B.hslot, fun {c₀ e} he => hMb.central c₀ e he, fun {c₀ e} he => hMb.idem c₀ e he,
    fun he => MemberLaws.star R' X E hMb he, fun {c₀ e} he => hMb.below c₀ e he, fun {c₀ e} he => hcr c₀ e he,
    fun {c₀ e} he => hcl c₀ e he, hcov, hcovr, fun {c₀ c c'} h h' hne => hor c₀ c c' h h' hne,
    fun {c₀ c} h => (hS c₀ c h).1,
    fun c₀ hc hζ e he =>
      B.cornerPremisesMem rd hδ hav hsupp hMb hV hc (hP c₀ hc hζ).choose_spec.some he
        (hD c₀ hc hζ _ (hP c₀ hc hζ).choose_spec.some e he).some (hT c₀ e he),
    fun {c₀ c} h => (hS c₀ c h).2⟩

end RNatCell

end Bent


/-- **The cell premises with the member laws and the positions and carriers at the members of every corner**
(Section 15, Lemmas 15.16, 15.17, 15.19 and 15.24): as `RNatBentCells`, with a member relation below the
corners satisfying the member laws, passing the vacua and the readers and covering the atoms below
the corners, and the positions and carriers with types at the members. -/
def RNatBentCellsMem : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
        ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
            (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
          (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
          (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
          (hown : cell.OwnReadersAt Np R' X E)
          (_hrank : ∀ (t : N.τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0)
          (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K)
          (hO : MatOverL X.L cell.O.res.ι)
          (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range),
          ComplexRecordData.MinimalAvailableProj (C := X.complexData)
            ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h →
          X.SupportRecord pair →
          ∃ (B : RNatCell.BentCellPremises cell Np R' X E) (Mb : _ → _ → Prop), RNatCell.MemberLaws R' X E Mb ∧
            B.MemberVacua Mb ∧ B.ClassMates Mb ∧ B.ClassReaders Mb ∧ B.ClassClosed Mb ∧
            B.MemberCover Mb ∧ B.MemberCoverRoot Mb ∧ B.ClassOrth Mb ∧ B.ClassScalar Mb ∧
            B.CornerPartsMem Mb ∧
            B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f =>
              (Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false).ORealized R'.ι
                (adjoinWire_laws (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
                  (RecordDatum.WireLetters.Laws.toBend
                    (X.fused_dual_dualSys E.srt E.rs E.readerL)
                    (X.fusedWire_lawsSys E.srt E.rs E.readerL false))) f) ∧
            RNatCell.HostCellForm cell N Np R' X E B.Cw

end SymPlGH.Evaluation.Odd.Record
