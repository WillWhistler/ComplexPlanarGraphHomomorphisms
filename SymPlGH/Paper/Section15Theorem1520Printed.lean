module

public import SymPlGH.Paper.Section15EntryFormEveryPrintedCut
public import SymPlGH.Paper.Section15Theorem1520OneProgram
public import SymPlGH.Paper.Section15CutsPrintedFrames
public import SymPlGH.Paper.Section15CutsPrintedOrbit

/-!
# Theorem 15.20 as printed: the form of one entry at every cut under `h`

Theorem 15.20 (the form of one entry): there is a finite list of vectors of definite parity, depending on the datum
and the signed coordinates alone, such that for every nonzero tree map `u` into the string `T` and every cut `e`
under `h`, `ω_e(uu^*) = ρ(u^* u) ψψ^*` with `ψ` a product vector over the nonempty clusters of the nodes of `u`, whose
vectors belong to the list (one list for all labellings, tree maps and cuts); and a procedure prints, from the tree
alone, whether `u = 0`, the number `ρ(u^* u)` and the index in the list of the vector of each cluster.

At every record frame of the codes of the verification component:

* the cell premises `B` give the inputs `A` of the route at the class corners, with the wire cell of the form of the
  host of the cell, and an atom `c₀` of the scalars passing the embedded letters read as one;
* at every such atom, for every family of tests and at every cut `E` of `𝒞` under `h`, the common list, the form
  `ω_E(uu^*) = ρ(u^* u) ψψ^*` with the clusters of the nodes, for the tree maps and for the maps `c(z)`, the zero test
  and one program for all cuts printing the zero test, `ρ(u^* u)` and the indices in the list
  (`EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram`, which gives
  `EntryRouteClassInputs.FormAtEveryPrintedCut`);
* the signed coordinates at each cut are carried from a cut under `h c₀`: when the slot twists permute the tests and
  `h` and `c₀` lie in `𝒞`, every cut `E` of `𝒞` contains the translate `α_g a'` of an atom `a' ≤ c₀` read as one,
  and `α_{g⁻¹} E` is a cut of `𝒞` under `h c₀` (`PulledBackUnder`, the step "the list is carried along a string"
  and clause (CU)).

* `PulledBackUnder`, `printedCut_pulledBack`: the pull-back of a cut of `𝒞` lies under `h c₀`;
* `theorem_15_20`: **Theorem 15.20 at every record frame**;
* `theorem_15_20_formAtEveryPrintedCut`: its form with a printer at each cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section15Steps

section PullBack

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The cut `E` is carried from a cut under `h c₀`**: a slot permutation `g` and an atom `a' ≤ c₀` of the scalars
of the whole lifts read as one with `α_g a' ≤ E`, such that `α_{g⁻¹} E` is a cut of `𝒞` under `h c₀`. -/
def PulledBackUnder (T : LiftTests R laws) (c₀ E : R.Reg → L.K) : Prop :=
  ∃ (g : R.Perms) (_ : g ∈ W.slotGroup) (a' : W.Atom),
    ∑ i, R.reading i * a'.1 i = 1 ∧ R.prod a'.1 c₀ = a'.1 ∧
      R.prod (R.slotAction g *ᵥ a'.1) E = R.slotAction g *ᵥ a'.1 ∧
      IsPrintedCutUnder W T (R.prod R.root c₀) (R.slotAction g⁻¹ *ᵥ E)

/-- **The pull-back of every cut of `𝒞` lies under `h c₀`** (clause (CU), the step "the list is carried along a
string"): for whole lifts with all slot permutations, an atom `c₀` of the scalars passing a set of letters read as one,
tests permuted by the slot twists with `h` and `c₀` in `𝒞`, every cut `E` of `𝒞` is carried from a cut under
`h c₀`. -/
theorem printedCut_pulledBack (hW : W.Laws) (hall : ∀ g, g ∈ W.slotGroup) {ls : Set (Fin R.letters)}
    {c₀ : R.Reg → L.K} (hc₀ : (W.scalarLetterAlgebra hW ls).IsAtom c₀) (hζ : ∑ i, R.reading i * c₀ i = 1)
    {T : LiftTests R laws} (hT : T.SlotStable) (hh : TestScalar W T R.root) (hc : TestScalar W T c₀)
    {E : R.Reg → L.K} (hE : IsPrintedCut W T E) : PulledBackUnder (W := W) T c₀ E := by
  classical
  have : Fintype W.Atom := @Fintype.ofFinite _ W.finite_atom
  obtain ⟨a, ha⟩ := exists_atom_le_printedCut hE
  obtain ⟨g, e', he'c, he'r, hae⟩ := WholeLifts.exists_slot_below hW hall hc₀ hζ a
  have haE : R.prod (R.slotAction g *ᵥ e'.1) E = R.slotAction g *ᵥ e'.1 := by rw [← hae]; exact ha
  exact ⟨g, hall g, e', he'r, he'c, haE,
    printedCut_slot_inv_under hW hT g (hall g) hE e' he'r haE hh hc
      (RecordDatum.LetterAlgebra.IsAtom.star hc₀) (RecordDatum.LetterAlgebra.IsAtom.idem hc₀) he'c⟩

end PullBack

set_option maxHeartbeats 3000000 in
/-- **Theorem 15.20** (the form of one entry, 15-oddweight lines 4231–4252), at every record frame of the codes of
the verification component: there are cell premises `B` with the member laws whose wire cell has the form of the host
of the cell, giving the inputs `A` of the route at the class corners; there is an atom `c₀` of the scalars passing the
embedded letters read as one; and at every such atom

* one finite list of homogeneous unit vectors serves every family of tests, every cut `E` of `𝒞` under `h`, every
  tree map `u` of top label one into the string of an input with natural letter caps, and the map `c(z)` of every
  input passing the gate (lines 4239–4241; `c(z)` is a tree map by lines 4222–4229): the density of `u` at `E` is
  `ρ(u^* u)` times the graded projection of the product vector over the nonempty clusters of the nodes of `u` with
  vectors of the list (the clusters of the vertices of the tree, the arcs of `c(z)`); a program fixed before the
  input prints from the tree and its labels the string, the indices, the zero test of `u` and `ρ(u^* u)`; and one
  program for all cuts, fixed before the family of tests and the cut, prints at each atom of a fixed list of atoms
  the zero test, `ρ(u^* u)` and the index in the list of the vector of every cluster, the cut `E` reading the entry of
  an atom below it (lines 4248–4251) (`EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram`);
* the coordinates at every cut `E` of `𝒞` are carried from a cut under `h c₀`, for every family of tests permuted by
  the slot twists with `h` and `c₀` in `𝒞` (`PulledBackUnder`).

The list depends on `c₀`: the print fixes the place `c₀` and the projection `h` below it before the theorem (lines
2886–2889), and the list depends on the datum and the signed coordinates alone, one list for all labellings, tree maps
and cuts (lines 4234–4235, 4247, 4459–4462). The cell premises `B` and the member relation are the objects of the
setup at the record frame: the wire `A.W` is the wire of the bend datum, the wire cell `B.Cw` has the form of the
host of the cell (`HostCellForm`), and the tree maps are those of the fused record inputs; the existentials of the
print are the list and the procedure (lines 4234 and 4248). -/
theorem theorem_15_20 {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
      (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ (rd : _) (hδ : _) (B : RNatCell.BentCellPremises cell Np R' X E) (Mb : _) (hMb : _) (hV : _) (hT : _) (hcr : _)
      (hcl : _) (hcov : _) (hcovr : _) (hor : _) (hS : _) (hP : _) (hw : _),
      RNatCell.HostCellForm cell N Np R' X E (by kernel_exact B.Cw) ∧
    let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor hS
      hP hw
    (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
      ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K),
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 →
        EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram A c₀ ∧
          ∀ (T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)), T.SlotStable →
            TestScalar (WireCell.lifts A.C) T (I.datum.adjoinWire A.W).root → TestScalar (WireCell.lifts A.C) T c₀ →
            ∀ E : (I.datum.adjoinWire A.W).Reg → I.L.K, IsPrintedCut (WireCell.lifts A.C) T E →
              PulledBackUnder (W := WireCell.lifts A.C) T c₀ E := by
  intro I
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL
      hF.opening hF.resolution hF.centre hF.available hF.support
  refine ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw, ?_⟩
  intro A
  refine ⟨exists_scalarLetterAtom_reads (W := WireCell.lifts A.C) (WireCell.lifts_laws A.hC) (Set.range wemb),
    fun c₀ hc₀ hζ => ⟨EntryRouteClassInputs.entryForm_everyPrintedCutOneProgram A hc₀ hζ
      (adjoinWire_snake (X.fusedBend_snakeSys E.srt E.rs E.readerL) A.hW)
      (adjoinWire_standardBends hF.bends A.hW) hF.rootScalar,
      fun T hTs hh hc e he => printedCut_pulledBack (WireCell.lifts_laws A.hC)
        (EntryRouteClassInputs.mem_slotGroup A) hc₀ hζ hTs hh hc he⟩⟩

set_option maxHeartbeats 3000000 in
/-- **Theorem 15.20 with a printer at each cut**, at every record frame: `theorem_15_20` with
`EntryRouteClassInputs.FormAtEveryPrintedCut` in place of `EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram`. -/
theorem theorem_15_20_formAtEveryPrintedCut {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
      (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ (rd : _) (hδ : _) (B : RNatCell.BentCellPremises cell Np R' X E) (Mb : _) (hMb : _) (hV : _) (hT : _) (hcr : _)
      (hcl : _) (hcov : _) (hcovr : _) (hor : _) (hS : _) (hP : _) (hw : _),
      RNatCell.HostCellForm cell N Np R' X E (by kernel_exact B.Cw) ∧
    let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor hS
      hP hw
    (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
      ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K),
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 →
        EntryRouteClassInputs.FormAtEveryPrintedCut A c₀ ∧
          ∀ (T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)), T.SlotStable →
            TestScalar (WireCell.lifts A.C) T (I.datum.adjoinWire A.W).root → TestScalar (WireCell.lifts A.C) T c₀ →
            ∀ E : (I.datum.adjoinWire A.W).Reg → I.L.K, IsPrintedCut (WireCell.lifts A.C) T E →
              PulledBackUnder (W := WireCell.lifts A.C) T c₀ E := by
  intro I
  obtain ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw, hex, hall⟩ :=
    theorem_15_20 C hs finite roots pair S cell N Np hN R' X E CL PF hF
  exact ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw, hex, fun c₀ hc₀ hζ =>
    ⟨(hall c₀ hc₀ hζ).1.formAtEveryPrintedCut, (hall c₀ hc₀ hζ).2⟩⟩

end SymPlGH.Paper.EntryForm

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section15Steps SymPlGH.Paper.EntryForm

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "Ob" => bentCellOrbit Y (openedNewCodes Dt L) R' X E

/-- Staging (open input `hh`: the root lies in `𝒞` of the tests of the cuts at the cell, from the projection rule of
the tests, `testStrand_projRule`, whose `hC2` and `hrule` are open). At the tests of the cuts at the cell every cut of
`𝒞` is carried from a cut under `h c₀`. -/
private theorem twoLetterTests_pulledBack_staged (hbr : ∀ t, RealizedBridge Y (Xr t)) {W : (Rb).WholeLifts (lawsb)}
    (hW : W.Laws) (hall : ∀ g, g ∈ W.slotGroup) {c₀ : (Rb).Reg → X.L.K}
    (hc₀ : (W.scalarLetterAlgebra hW (Set.range (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL)))).IsAtom c₀)
    (hζ : ∑ i, (Rb).reading i * c₀ i = 1)
    (hh : TestScalar W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)) (Rb).root)
    {e : (Rb).Reg → X.L.K} (he : IsPrintedCut W (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)) e) :
    PulledBackUnder (W := W) (Y.twoLetterTests Dt L R' X E Xr hK hO hbr (Ob)) c₀ e :=
  printedCut_pulledBack hW hall hc₀ hζ (Y.twoLetterTests_stable Dt L R' X E Xr hK hO hbr) hh
    (Y.testScalar_twoLetterTests Dt L R' X E Xr hK hO hbr (Ob) hc₀.1.1 hc₀.1.2) he

end RNatCell

end SymPlGH.Evaluation.Odd.Record
