module

public import SymPlGH.Evaluation.Odd.Record.EntryCellFrame
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotShared
public import SymPlGH.Evaluation.Odd.Record.EntryCornerFacts
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys

/-!
# The route to the complete entries at the fused frames

Section 15, Lemmas 15.16, 15.17 and 15.24, Theorem 15.20.

At record inputs with wire letters and a lawful cell of the datum with the wire adjoined, the corner is an atom of the
scalars of the whole lifts passing the embedded letters, read as `1` (`WholeLifts.exists_scalarLetterAtom_reads`); the
readers are the slot readers of the wire datum cut by the corner; the atoms below the corner carry lawful readings
with one parity reading the normalized projection states within the bound with algebraic coordinates (Lemma 15.24,
`WholeLifts.exists_atomReadings_readsAlgebraicWithin`); the table of
stored blocks over them exists (`WholeLifts.exists_storedTable`); the shared data are the slot pieces with the fitted
blocks of the table (`RecordDatum.wireSlotShared`), whose block coefficients contain those of the stored blocks and are
algebraic; and below the corner lies the letter atom of the datum read as `1` (`exists_letterAtom_of_corner`). At
any corner passing the slot readers, with the atoms below it closed under the paths of the cut readers, the inputs
there with such data give the inputs at every atom below it (`EntryCornerInputs.cornerCell`). The corner atom passes
the embedded letters, so it is such a corner for every atom below it (one class), and the inputs at the corner
(`EntryCornerInputs`) and the cell (`EntryRouteInputs`) give the inputs at the cell
(`EntryRouteInputs.nonempty_entryCellInputs`), and so `RNatEntry` (`rnatEntry_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

section Inputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The readers of the route**: the slot readers of the wire datum cut by the corner. -/
abbrev wireCornerReaders (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hW : W.Laws)
    (c₀ : (I.datum.adjoinWire W).Reg → I.L.K) :
    (I.datum.adjoinWire W).PieceReaders (wemb ∘ I.datum.slotPieceBase) :=
  cutReaders (I.datum.adjoinWire W) c₀ (wireSlotReader W (adjoinWire_laws I.laws hW))

/-- **The shared data of the route** (Section 15): the slot pieces of the wire datum with the spin
dimensions of the whole types of the charts, a parity and the fitted blocks of a table of stored blocks. -/
abbrev wireTableShared (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hW : W.Laws)
    {Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hW)} (hWh : Wh.Laws)
    {rd : (I.datum.adjoinWire W).PieceReaders (wemb ∘ I.datum.slotPieceBase)} {Ch : Wh.LocalCharts rd}
    (par : Fin I.datum.slotPieces → ℕ → ZMod 2) {q : ℕ}
    {CL : RecordCodeLegs (I.datum.adjoinWire W) (adjoinWire_laws I.laws hW) q} {X : LegGens (I.datum.adjoinWire W) q}
    {ρT : ∀ e : Wh.Atom, Wh.AtomReading Ch.ty (Wh.dim ∘ Ch.ty) par e} {bound : ℕ} {F : Wh.Atom → Prop}
    (_hρT : ∀ e, F e → (ρT e).Laws) (T : Wh.StoredTable CL X Ch (Wh.dim ∘ Ch.ty) (fun _ => par) ρT bound F) :
    VerShared (I.datum.adjoinWire W) (adjoinWire_laws I.laws hW) :=
  wireSlotShared W (adjoinWire_laws I.laws hW) (Wh.dim ∘ Ch.ty) (fun a => hWh.dim_pos (Ch.ty a)) par T.fitCount
    T.fitSites T.fitCoeff

/-- **The inputs of the route at a corner** (Section 15): at an atom
`c₀` of the scalars of the whole lifts of the cell passing the embedded letters, read as `1`, charts of the cut
readers with the laws of the readers and the reach, `c₀` below the incidences of the types of the pieces, a physical
frame of the wire datum with its closure, top wiring and finitely many rays, leg generators physical at it with
charts of a family of pieces over which the whole lifts are actual, a bound, and for every parity, lawful readings at
the atoms below `c₀` and table of stored blocks over them with that bound, the block densities at the atoms below
`c₀`. -/
structure EntryCornerInputs (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hW : W.Laws)
    (C : WireCell (adjoinWire_laws I.laws hW)) (hC : C.Laws)
    (hmin : ∀ a, (I.datum.adjoinWire W).IsAtomIdem a →
      (I.datum.adjoinWire W).MinimalCentral a ∧ (I.datum.adjoinWire W).star a = a)
    (c₀ : (I.datum.adjoinWire W).Reg → I.L.K) : Type 1 where
  Ch : (WireCell.lifts C).LocalCharts (wireCornerReaders I W hW c₀)
  hCh : Ch.Laws
  hR : (WireCell.lifts C).ReaderLaws (wireCornerReaders I W hW c₀)
  hreach : ∀ (a : Fin I.datum.slotPieces) (e : (WireCell.lifts C).Atom),
    ocut (I.datum.adjoinWire W) e.1 (wireCornerReaders I W hW c₀ a) ≠ 0 →
      (WireCell.lifts C).reach (wireCornerReaders I W hW c₀) a e ≠ none
  hinc : ∀ a, (I.datum.adjoinWire W).prod c₀ ((WireCell.lifts C).inc (Ch.ty a)) = c₀
  q : ℕ
  CL : RecordCodeLegs (I.datum.adjoinWire W) (adjoinWire_laws I.laws hW) q
  X : LegGens (I.datum.adjoinWire W) q
  PF : PhysicalFrame (I.datum.adjoinWire W) q
  hcl : PhysicalClosure PF (adjoinWire_laws I.laws hW) CL
  top : TopWiring PF
  finite : ∀ (s t : Shape (I.datum.adjoinWire W).letters) (a : PF.Attach s) (b : PF.Attach t),
    (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite
  hX : PhysicalGens PF X
  pA : ℕ
  baseA : Fin pA → Fin (I.datum.adjoinWire W).letters
  rdA : (I.datum.adjoinWire W).PieceReaders baseA
  ChA : (WireCell.lifts C).LocalCharts rdA
  hA : (WireCell.lifts C).Actual CL X ChA
  bound : ℕ
  hden : ∀ (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (WireCell.lifts C).Atom, (WireCell.lifts C).AtomReading Ch.ty ((WireCell.lifts C).dim ∘ Ch.ty) par e)
    (hρT : ∀ e : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e.1 c₀ = e.1 → (ρT e).Laws)
    (T : (WireCell.lifts C).StoredTable CL X Ch ((WireCell.lifts C).dim ∘ Ch.ty) (fun _ => par) ρT bound
      fun e => (I.datum.adjoinWire W).prod e.1 c₀ = e.1)
    (e : (WireCell.lifts C).Atom) (he : (I.datum.adjoinWire W).prod e.1 c₀ = e.1),
    AtomDensityData (wireTableShared I W hW (WireCell.lifts_laws hC) par hρT T) Ch c₀ (WireCell.lifts_laws hC)
      ((WireCell.lifts C).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e he (ρT e) (hρT e he)
      (T.genDataAt e) (wembLetterDom W I.laws) (T.AtBlock e)

/-- **The atoms of the datum with the wire adjoined are minimal central and self-adjoint** when those of the datum are
minimal central: the wire keeps the product and the unit, and the atoms of the centre are self-adjoint. -/
theorem wire_atom_split (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hW : W.Laws)
    (hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a) :
    ∀ a, (I.datum.adjoinWire W).IsAtomIdem a →
      (I.datum.adjoinWire W).MinimalCentral a ∧ (I.datum.adjoinWire W).star a = a :=
  fun a ha => ⟨hatoms a ha, RecordDatum.star_eq_of_isAtomIdem (adjoinWire_laws I.laws hW) ha⟩

/-- **The inputs at an atom below a corner passing the slot readers** (Section 15):
at a central self-adjoint idempotent `c` passing the slot readers, with the atoms below it closed under the paths of
the readers cut by `c`, the inputs of the route at `c`, readings with one parity lawful at the atoms below `c` and a
table of stored blocks over them with algebraic fitted blocks give the inputs at every atom below `c`: the shared data
are the slot pieces with the fitted blocks of the table, the stored blocks being the first fitted blocks. -/
def EntryCornerInputs.cornerCell {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hW : W.Laws}
    {C : WireCell (adjoinWire_laws I.laws hW)} {hC : C.Laws}
    {hmin : ∀ a, (I.datum.adjoinWire W).IsAtomIdem a →
      (I.datum.adjoinWire W).MinimalCentral a ∧ (I.datum.adjoinWire W).star a = a}
    {c : (I.datum.adjoinWire W).Reg → I.L.K} (K : EntryCornerInputs I W hW C hC hmin c)
    (hc : (I.datum.adjoinWire W).IsCentral c) (hci : (I.datum.adjoinWire W).prod c c = c)
    (hcs : (I.datum.adjoinWire W).star c = c)
    (hpass : ∀ a, ocut (I.datum.adjoinWire W) c (wireSlotReader W (adjoinWire_laws I.laws hW) a) =
      rcut (adjoinWire_laws I.laws hW) c (wireSlotReader W (adjoinWire_laws I.laws hW) a))
    (hclose : ClosedBelow (WireCell.lifts C) (wireCornerReaders I W hW c) c)
    (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (WireCell.lifts C).Atom,
      (WireCell.lifts C).AtomReading K.Ch.ty ((WireCell.lifts C).dim ∘ K.Ch.ty) par e)
    (hρT : ∀ e : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e.1 c = e.1 → (ρT e).Laws)
    (T : (WireCell.lifts C).StoredTable K.CL K.X K.Ch ((WireCell.lifts C).dim ∘ K.Ch.ty) (fun _ => par) ρT K.bound
      fun e => (I.datum.adjoinWire W).prod e.1 c = e.1)
    (ha : (wireTableShared I W hW (WireCell.lifts_laws hC) par hρT T).BlockCoeffAlgebraic)
    (e : (WireCell.lifts C).Atom) (he : (I.datum.adjoinWire W).prod e.1 c = e.1) :
    EntryCornerCell I W hW C hC hmin e where
  S := wireTableShared I W hW (WireCell.lifts_laws hC) par hρT T
  K := ⟨c, wireCornerReaders I W hW c, K.Ch, K.hCh, fun _ => rfl, K.hR, hc, hci, hcs, hpass, K.hreach⟩
  hK := he
  hclose := hclose
  q := K.q
  CL := K.CL
  X := K.X
  PF := K.PF
  hcl := K.hcl
  top := K.top
  finite := K.finite
  hX := K.hX
  pA := K.pA
  baseA := K.baseA
  rdA := K.rdA
  ChA := K.ChA
  hA := K.hA
  ρT := ρT
  bound := K.bound
  F := fun e => (I.datum.adjoinWire W).prod e.1 c = e.1
  T := T
  hρT := hρT
  hFb := fun _ h => h
  hTS := fun b => ⟨Fin.castAdd _ b, fun l => congrFun (T.fitCoeff_castAdd b) l⟩
  ha := ha
  hden := K.hden par ρT hρT T

/-- **The inputs of the route** (Section 15, Lemmas 15.16, 15.17 and 15.24): wire letters with their
laws, an old letter, a
lawful cell of the wire datum whose slot group is the group of all slot permutations, and the inputs at every atom of
the scalars of the whole lifts of the cell passing the embedded letters, read as `1`, the atoms of the datum being
minimal central. -/
structure EntryRouteInputs (I : OddRecordInputs D period)
    (hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a) : Type 1 where
  W : I.datum.WireLetters
  hW : W.Laws
  b₀ : Fin I.datum.letters
  C : WireCell (adjoinWire_laws I.laws hW)
  hC : C.Laws
  hslot : C.slotGroup = ⊤
  corner : ∀ c₀ : (I.datum.adjoinWire W).Reg → I.L.K,
    ((WireCell.lifts C).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, (I.datum.adjoinWire W).reading i * c₀ i = 1 →
        EntryCornerInputs I W hW C hC (wire_atom_split I W hW hatoms) c₀

set_option maxHeartbeats 400000 in
/-- **The inputs at the cell from the inputs of the route and the snake of the datum**
(Theorems 15.1 and 15.20, Lemmas 15.17 and 15.24): the corner atom read as `1` (`exists_scalarLetterAtom_reads`),
readings with one parity at the atoms below it reading the normalized projection states within the bound algebraically
(`exists_atomReadings_readsAlgebraicWithin`), zero readings elsewhere, the table of stored blocks
(`exists_storedTable`), and the slot pieces with its fitted blocks as shared data, the stored blocks being the first
fitted blocks, with algebraic block coefficients
(`StoredTable.fitCoeff_isAlgebraic_of_reads`); the letter atom below the corner read as `1`
(`exists_letterAtom_of_corner`), for all the letters, and every slot permutation in the slot group of the cell. -/
theorem EntryRouteInputs.nonempty_entryCellInputs {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteInputs I hatoms)
    (hs : I.datum.Snake) : Nonempty (EntryCellInputs I) := by
  classical
  have hWh := WireCell.lifts_laws A.hC
  obtain ⟨c₀, hc₀, hζc₀⟩ := exists_scalarLetterAtom_reads (W := WireCell.lifts A.C) hWh (Set.range wemb)
  let K := A.corner c₀ hc₀ hζc₀
  obtain ⟨c₁, hc₁, hζ₁, hc₁c₀, hc₁0⟩ := exists_letterAtom_of_corner A.hW hWh hc₀ hζc₀
  have hsplit := (WireCell.lifts A.C).split hWh fun a h => (wire_atom_split I A.W A.hW hatoms a h).1
  obtain ⟨par, hread⟩ := exists_atomReadings_readsAlgebraicWithin K.hcl K.top K.finite K.hX hWh hsplit hc₀ K.hinc
    K.bound
  let ρ0 : ∀ e : (WireCell.lifts A.C).Atom,
      (WireCell.lifts A.C).AtomReading K.Ch.ty ((WireCell.lifts A.C).dim ∘ K.Ch.ty) par e := fun _ =>
    ⟨fun _ => 0, fun _ _ => 0⟩
  let ρT : ∀ e : (WireCell.lifts A.C).Atom,
      (WireCell.lifts A.C).AtomReading K.Ch.ty ((WireCell.lifts A.C).dim ∘ K.Ch.ty) par e := fun e =>
    if h : (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1 then (hread ⟨e, h⟩).choose else ρ0 e
  have hρe : ∀ e (h : (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1), ρT e = (hread ⟨e, h⟩).choose :=
    fun e h => dite_eq_left h
  have hρT : ∀ e : (WireCell.lifts A.C).Atom, (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1 → (ρT e).Laws :=
    fun e h => by
      rw [hρe e h]
      exact (hread ⟨e, h⟩).choose_spec.1
  have halg : ∀ e : (WireCell.lifts A.C).Atom, (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1 →
      (ρT e).ReadsAlgebraicWithin K.CL K.X K.Ch K.bound :=
    fun e h => by
      rw [hρe e h]
      exact (hread ⟨e, h⟩).choose_spec.2
  obtain ⟨T⟩ := exists_storedTable K.hcl K.top K.finite K.hX hWh _ hρT K.bound
  have ha : (wireTableShared I A.W A.hW hWh par hρT T).BlockCoeffAlgebraic :=
    VerShared.blockCoeffAlgebraic_of_off _ (fun k l hl => T.fitCoeff_off k l hl)
      (fun k _ => T.fitCoeff_isAlgebraic_of_reads halg k _)
  have hstab : ∀ g, (I.datum.adjoinWire A.W).slotAction g *ᵥ c₁ = c₁ → g ∈ (WireCell.lifts A.C).slotGroup :=
    fun g _ => by
      show g ∈ A.C.slotGroup
      rw [A.hslot]
      exact Subgroup.mem_top g
  have hcen := LetterAlgebra.IsAtom.isCentral hc₀
  have hpass : ∀ a, ocut (I.datum.adjoinWire A.W) c₀ (wireSlotReader A.W (adjoinWire_laws I.laws A.hW) a) =
      rcut (adjoinWire_laws I.laws A.hW) c₀ (wireSlotReader A.W (adjoinWire_laws I.laws A.hW) a) := fun a =>
    ocut_eq_rcut_of_letterCentralOn hc₀.1.1 (fun b hb => by rw [List.mem_singleton.1 hb]; exact ⟨_, rfl⟩) _
      ((wireTableShared I A.W A.hW hWh par hρT T).obimod_reader a)
  have hclose : ClosedBelow (WireCell.lifts A.C) (wireCornerReaders I A.W A.hW c₀) c₀ :=
    closedBelow_of_letterCentralOn (ls := Set.range wemb)
      (obimod_cutReaders hcen (wireTableShared I A.W A.hW hWh par hρT T).obimod_reader)
      (fun a => ⟨_, rfl⟩) hc₀.1.1 hc₀.1.2 hc₀.2.1 hc₀.2.2.1
  exact ⟨⟨A.W, A.hW, A.b₀, A.C, A.hC, hs, wire_atom_split I A.W A.hW hatoms, Set.range wemb, c₀, hc₀, hζc₀,
    fun e he => K.cornerCell hcen (LetterAlgebra.IsAtom.idem hc₀) (LetterAlgebra.IsAtom.star hc₀) hpass hclose par ρT
      hρT T ha e he,
    Set.univ, c₁, hc₁, hζ₁, fun _ _ _ _ _ => Set.mem_univ _, hc₁c₀, hc₁0, hstab⟩⟩

end Inputs

/-- **The route to the complete entries** (Section 15, Lemmas 15.16, 15.17 and 15.24, Theorem 15.20): the inputs of the
route at every record frame of the codes of the verification component give `RNatEntry`. -/
theorem rnatEntry_route
    (h : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
          ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
            (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
              (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
            (E : X.ExtendedReaders) {q' : ℕ}
            (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
              (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
            (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
            ∀ hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
                (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF,
              Nonempty (EntryRouteInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws) hF.atoms)) :
    RNatEntry := by
  refine rnatEntry_of_cellInputs ?_
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  exact (h C hs finite roots pair S cell N Np hN R' X E CL PF hF).some.nonempty_entryCellInputs
    (X.fusedBend_snakeSys E.srt E.rs E.readerL)

end SymPlGH.Evaluation.Odd.Record
