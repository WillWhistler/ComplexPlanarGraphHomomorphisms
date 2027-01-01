module

public import SymPlGH.Paper.Section15CutsPrintedRoute
public import SymPlGH.Paper.Section15CutsTestStrandFused

/-!
# Theorem 15.20 at the cuts of `𝒞`, at every record frame of the codes of the verification component

At every record frame of the codes of the verification component the cell premises `B` with the member laws give the
inputs `A` of the route at the class corners (`frameClassInputs`), with the wire cell `B.Cw` of the form of the host of
the cell (`RNatCell.HostCellForm`). The densities of the tree states and cap systems, physical with their adjoints and
realized at the bend frame, pass the whole types and the tests (`RNatCell.BentCellPremises.density_passes`); the tests
pass the realized idempotents of the empty word; the readers of the pieces are passed through the pivotal bends. So
for every atom `c₀` read as one, every family of test passages through the letters carried along the fused letters and
with the projection rule on the words of wire letters for the realized maps, whose strand passes the whole lifts and the
charts, and every cut `e` of `𝒞` under `h c₀`, every gated read input of the domain of the route, and every input of a
tree map, has the form of one entry at `e` (`entryForm_printedCut_atFrames`).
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
open SymPlGH.Paper.Section15Steps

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
  SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb Notation.lawsb

variable {cell Np R' X E}

set_option maxHeartbeats 600000 in
include rd hδ in
/-- **The densities of the states physical with their adjoints and realized at the bend frame pass the whole types
and the tests** (Lemmas 15.16 and 15.17, Theorem 15.20): the square of the density of such a state is a multiple of it,
vanishing with the multiplier (`exists_density_sq_eq_smul`), and its carried density is realized, so the whole types
pass it by the projection rule of the vacua on the words of wire letters (`passes_of_vcables`,
`projRule_of_fused_sq`) and the tests pass it by their projection rule on the words of wire letters
(`TestLetters.projRule_of_wire`, `TestStrand.nat_of_sq_eq_smul`). -/
theorem BentCellPremises.density_passes (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    {T : LiftTests (Rb) (lawsb)} (Pt : TestLetters T) (hFP : Pt.FusedPasses B.Fl)
    (hPW : Pt.ProjRuleOnWire B.Fl (fun {_} J => (WFPB).ORealized R'.ι (lawsb) J))
    {w : List (Fin (Rb).letters)} (v : (Rb).OMap [] w)
    (hv : OPinAdj (RecordCodeLegs.ofSlots (Rb) (le_refl _) (lawsb)) (fun _ => False) v)
    (hr : (WFPB).ORealized R'.ι (lawsb) v) (hD : (Rb).OBimod (lawsb) (ocomp (lawsb) v (oadj (lawsb) v))) :
    (∀ s, (WireCell.lifts B.Cw).PassesMap s (ocomp (lawsb) v (oadj (lawsb) v))) ∧
      ∀ i, Pt.strand.Nat i (ocomp (lawsb) v (oadj (lawsb) v)) := by
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hparts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
    false hwire
  have hroot := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hG : (WFPB).ORealized R'.ι (lawsb) (B.Fl.flatConj (ocomp (lawsb) v (oadj (lawsb) v))) :=
    LinePlacement.realized_flatConj hroot R'.iso (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal
      (hr.ocomp (hr.oadj R'.iso (fun h => local_adjoint C cell.conj cell.keep h)))
  obtain ⟨μ, hsq, h0⟩ := exists_density_sq_eq_smul hparts.1 hparts.2.1 hparts.2.2 (fun h => h.elim) hv hD
  refine ⟨fun s => ?_, fun i => TestStrand.nat_of_sq_eq_smul i (Pt.projRule_of_wire B.Fl hFP hPW) hG hD hsq h0⟩
  by_cases hμ : μ = 0
  · rw [h0 hμ]
    exact passes_zero s _ _
  · exact RecordDatum.RecordVacua.passes_of_vcables B.hY hD (fun w' =>
      RecordDatum.RecordVacua.projRule_of_fused_sq B.Fl hw w' _ hG hD μ hμ hsq) s

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record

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

/-- **The inputs of the route at the class corners from the cell premises at a record frame** (Lemmas 15.16, 15.17,
15.19 and 15.24, Theorem 15.20): the cell premises `B` of the bend datum with a member relation `Mb` satisfying the
member laws, passing the vacua, the readers and their mates, closed, orthogonal, scalar and covering the top labels and
the root, with the positions and carriers at the members and the projection rule on the words of wire letters, give the
inputs of the route at the class corners of the fused record inputs, on the bend datum with the wire and the cell
`B.Cw`. -/
def frameClassInputs {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)}
    {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} {cell : RNatCell S C finite}
    {N : FrobNewCodes S} {Np : N.Placement}
    {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
    {X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
    {E : X.ExtendedReaders}
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hatoms : ∀ a, (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.IsAtomIdem a →
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.MinimalCentral a)
    (B : RNatCell.BentCellPremises cell Np R' X E) {Mb : _ → _ → Prop} (hMb : RNatCell.MemberLaws R' X E Mb)
    (hV : B.MemberVacua Mb) (hT : B.ClassMates Mb) (hcr : B.ClassReaders Mb) (hcl : B.ClassClosed Mb)
    (hcov : B.MemberCover Mb) (hcovr : B.MemberCoverRoot Mb) (hor : B.ClassOrth Mb) (hS : B.ClassScalar Mb)
    (hP : B.CornerPartsMem Mb)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f =>
      (Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false).ORealized R'.ι
        (adjoinWire_laws (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
          (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
            (X.fusedWire_lawsSys E.srt E.rs E.readerL false))) f)) :
    EntryRouteClassInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws) hatoms :=
  ((B.bentPremisesMem rd hδ hav hsupp hMb hV hT hcr hcl hcov hcovr hor hS hP
    (B.cornerDensitiesMem_of rd hδ hav hsupp hatoms hMb hV hT hcr hcl hS hw)).bentRouteInputsMem rd hδ hav
      hsupp).entryRouteClassInputs rd hδ hav hsupp

set_option maxHeartbeats 3000000 in
/-- **The form of one entry at every cut of `𝒞`** (Theorem 15.20, for every cut `e` under `h`): at every record frame
of the codes of the verification component there are cell premises `B` with the member laws whose wire cell has the
form of the host of the cell, giving the inputs `A` of the route at the class corners; there is a scalar letter atom of
the whole lifts read as one, and for every such atom `c₀`, every family `Pt` of passages of tests through the letters
carried along the fused letters of `B` and with the projection rule on the words of wire letters for the maps realized
at the bend frame, whose strand passes the whole lifts and the charts of every corner, and every cut `e` of `𝒞` under
`h c₀`, there are an atom `a ≤ e`, shared data, a corner, a lawful reading of `a`, phase data on the domain of the
route, a realization of the member of `a` and the densities at `e`, through which every gated read input of the domain
and every input of a tree map of top label one into the string of an input with natural letter caps has the form of one
entry at `e`. -/
theorem entryForm_printedCut_atFrames {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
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
      ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K)
        (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
        (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1)
        {T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)} (Pt : TestLetters T)
        (hFP : Pt.FusedPasses B.Fl)
        (hPW : Pt.ProjRuleOnWire B.Fl (fun {_} J =>
          (Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false).ORealized R'.ι
            (adjoinWire_laws I.laws A.hW) J))
        (hN : TestStrand.WholeNat Pt.strand (WireCell.lifts A.C))
        (hch : ∀ (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
          (K : (WireCell.lifts A.C).PassingCorner S) i b, Pt.strand.Nat i (K.Ch.chart b))
        {e : (I.datum.adjoinWire A.W).Reg → I.L.K}
        (he : IsPrintedCutUnder (WireCell.lifts A.C) T
          ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) e)
        {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
        ∃ (a : (WireCell.lifts A.C).Atom) (hae : (I.datum.adjoinWire A.W).prod a.1 e = a.1)
          (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
          (K : (WireCell.lifts A.C).PassingCorner S) (hK : (I.datum.adjoinWire A.W).prod a.1 K.c = a.1)
          (hec : (I.datum.adjoinWire A.W).prod e K.c = e)
          (ρ : (WireCell.lifts A.C).AtomReading K.Ch.ty S.spin S.parity a) (hρ : ρ.Laws)
          (P : PhaseRecipe (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
          (Rl : (atomMember S K.Ch K.c (WireCell.lifts_laws A.hC)
              ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC)
                fun a h => (wire_atom_split I A.W A.hW hF.atoms a h).1) a hK ρ hρ).Realizes P
            ((I.datum.adjoinWire A.W).recordTreeEncodingV (adjoinWire_laws I.laws A.hW) P code code.injective
              (I.datum.adjoinWire A.W).slotAct))
          (hD : CutDensities (printedTestCutDescent (WireCell.lifts_laws A.hC) hN
            (fun a h => (wire_atom_split I A.W A.hW hF.atoms a h).1) S K.Ch K.c he.1 hec
            ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC) fun a h => (wire_atom_split I A.W A.hW hF.atoms a h).1)
            a hK ρ hρ hae) Rl),
          P.dom = wembLetterDom A.W I.laws ∧
            (∀ x : ShapedInput (I.datum.adjoinWire A.W), x.gate → x.IsRead → P.dom x →
              EntryFormAt (PhaseComp.Realizes.toCut _ Rl hD) x) ∧
            ∀ (x₀ : ShapedInput I.datum), I.datum.LetterCapInput I.laws x₀ →
            ∀ (t₀ : Expr I.datum.signature [] x₀.word) (ht₀ : Bend.IsFlatTreeState t₀)
              (ℓ : Expr.Labels I.datum.Perms I.datum.readerCount (Bend.readAll t₀)),
              I.datum.topLabel (Bend.readAll t₀) ℓ = 1 →
              EntryFormAt (PhaseComp.Realizes.toCut _ Rl hD) (treeMapInput A.W x₀ t₀ ht₀ ℓ) := by
  intro I
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL
      hF.opening hF.resolution hF.centre hF.available hF.support
  have hsn := X.fusedBend_snakeSys E.srt E.rs E.readerL
  have hpiv : (X.bendWireDatum E false).PivotalBends' :=
    adjoinWire_pivotalBends' _ (X.fusedBend_pivotalBends'Sys E.srt E.rs E.readerL)
      (X.fusedBendWire_capsSys E.srt E.rs E.readerL false).1 (X.fusedBendWire_capsSys E.srt E.rs E.readerL false).2
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hroot := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hF.support false
    hwire
  refine ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw, ?_⟩
  intro A
  refine ⟨exists_scalarLetterAtom_reads (W := WireCell.lifts A.C) (WireCell.lifts_laws A.hC) (Set.range wemb),
    fun c₀ hc₀ hζ T Pt hFP hPW hN' hch e he d code => ?_⟩
  have hreal : ∀ i (J : (I.datum.adjoinWire A.W).OMap [] []), A.real J →
      (I.datum.adjoinWire A.W).OBimod (adjoinWire_laws I.laws A.hW) J →
      ocomp (adjoinWire_laws I.laws A.hW) J J = J → Pt.strand.Nat i J := fun i J hJ hb hJJ =>
    Pt.projRule_of_wire B.Fl hFP hPW i J
      (LinePlacement.realized_flatConj hroot R'.iso (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal hJ) hb 1 one_ne_zero
      (by rw [inv_one, one_smul, hJJ])
  have htree : ∀ x : ShapedInput (I.datum.adjoinWire A.W), wembLetterDom A.W I.laws x →
      let t := Evaluation.Odd.Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree
        x.treeLabels
      (I.datum.adjoinWire A.W).OBimod (adjoinWire_laws I.laws A.hW) (ocomp (adjoinWire_laws I.laws A.hW) t
          (oadj (adjoinWire_laws I.laws A.hW) t)) ∧
        (∀ s, (WireCell.lifts A.C).PassesMap s (ocomp (adjoinWire_laws I.laws A.hW) t
          (oadj (adjoinWire_laws I.laws A.hW) t))) ∧
        ∀ i, Pt.strand.Nat i (ocomp (adjoinWire_laws I.laws A.hW) t (oadj (adjoinWire_laws I.laws A.hW) t)) := by
    intro x _
    have hD := obimod_ocomp_oadj_twisted _ (twisted_termOf (laws := adjoinWire_laws I.laws A.hW) x.tree x.treeLabels)
      (olin_termOf (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels)
      ((I.datum.adjoinWire A.W).term_leftLinear (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels)
    have h := B.density_passes rd hδ hF.available hF.support hw Pt hFP hPW _
      ⟨opinHolds_termOf _ _ x.tree x.treeLabels, opinHolds_oadj_termOf _ _ x.tree x.treeLabels⟩
      (LinePlacement.realized_termOf hroot R'.iso (fun h => local_adjoint C cell.conj cell.keep h) x.tree x.treeLabels) hD
    exact ⟨hD, h.1, h.2⟩
  have hcap : ∀ x : ShapedInput (I.datum.adjoinWire A.W), wembLetterDom A.W I.laws x →
      let c := Evaluation.Odd.Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps
        x.capLabels
      (I.datum.adjoinWire A.W).OBimod (adjoinWire_laws I.laws A.hW) (ocomp (adjoinWire_laws I.laws A.hW)
          (oadj (adjoinWire_laws I.laws A.hW) c) c) ∧
        (∀ s, (WireCell.lifts A.C).PassesMap s (ocomp (adjoinWire_laws I.laws A.hW)
          (oadj (adjoinWire_laws I.laws A.hW) c) c)) ∧
        ∀ i, Pt.strand.Nat i (ocomp (adjoinWire_laws I.laws A.hW) (oadj (adjoinWire_laws I.laws A.hW) c) c) := by
    intro x _
    have hl := (I.datum.adjoinWire A.W).term_leftLinear (adjoinWire_laws I.laws A.hW) x.caps x.capLabels
    have hD := obimod_ocomp_oadj_twisted _ (twisted_cupOf (laws := adjoinWire_laws I.laws A.hW) x.caps x.capLabels)
      (olin_cupOf (laws := adjoinWire_laws I.laws A.hW) x.caps x.capLabels) (leftLinear_oadj _ _)
    have h := B.density_passes rd hδ hF.available hF.support hw Pt hFP hPW _
      (OPinAdj.oadj ⟨opinHolds_termOf _ _ x.caps x.capLabels, opinHolds_oadj_termOf _ _ x.caps x.capLabels⟩ hl)
      ((LinePlacement.realized_termOf hroot R'.iso (fun h => local_adjoint C cell.conj cell.keep h) x.caps
        x.capLabels).oadj R'.iso (fun h => local_adjoint C cell.conj cell.keep h)) hD
    have e : ocomp (adjoinWire_laws I.laws A.hW)
        (oadj (adjoinWire_laws I.laws A.hW)
          (Evaluation.Odd.Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels))
        (Evaluation.Odd.Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels) =
      ocomp (adjoinWire_laws I.laws A.hW)
        (oadj (adjoinWire_laws I.laws A.hW)
          (Evaluation.Odd.Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels))
        (oadj (adjoinWire_laws I.laws A.hW) (oadj (adjoinWire_laws I.laws A.hW)
          (Evaluation.Odd.Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps
            x.capLabels))) := by
      rw [oadj_oadj _ (Evaluation.Odd.Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps
        x.capLabels) hl]
    simp only
    rw [e]
    exact ⟨hD, h.1, h.2⟩
  exact EntryRouteClassInputs.entryForm_printedCut A hsn hc₀ hζ Pt.strand hN' hreal hch hpiv htree hcap he code

end SymPlGH.Paper.EntryForm
