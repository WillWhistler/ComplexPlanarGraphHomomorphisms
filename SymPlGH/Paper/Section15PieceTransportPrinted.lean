module

public import SymPlGH.Paper.Section15CutsTestStrandFused
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellsMemClosed
public import SymPlGH.Evaluation.Odd.Record.CompiledChoiceInputs
public import SymPlGH.Paper.Section15PieceTransportCuts

/-!
# Lemma 15.72(iii) at every record frame of the codes of the verification component

At every record frame of the codes of the verification component (`RNatFrameFacts`; one exists at every cell,
`RNatCell.exists_rnatFrameFacts`) the record field splits the centre of the fused datum (Lemma 15.19), and the bend
datum has the cell premises of its cell with the projection rule of the vacua on the words of wire letters for the maps
realized at the bend datum. So for the printed `𝒞` of the whole lifts of the cell, tested by any tests whose passages
through the fused letters are the transported passages through the wire letters and which have the projection rule on
the words of wire letters for the realized maps, every clause of (iii) holds; in particular every element of `𝒞`, and
every closed diagram of the lifts, is a scalar on each cut (`lemma_15_72_iii_atFrames`).

Paper: Lemma 15.72(iii); step 15.cuts; clause (CU); step 15.p.9.cuts; Lemma 15.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.72(iii) at every record frame** (clause (CU); step 15.p.9.cuts; Lemma 15.19): at every record frame of
the codes of the verification component there are cell premises `B` of the bend datum such that, for every family of
tests `T` with passages `Pt` through the letters, transported through the fused letters and with the projection rule on
the words of wire letters for the maps realized at the bend datum: on the lifts of the hosts and the tests
(`TestLifts.generators`) the printed `𝒞` is the algebra of the scalars with the tests, and for the lifts `G` of any
family of objects of grade zero containing them:

* the finite test: a central element lies in `𝒞` as soon as its two actions agree on the hosts and on the tests;
* `𝒞` is a commutative algebra closed under adjoints;
* it contains every realisable central projection (a central idempotent whose cut of the empty word, carried to the
  words of wire letters, is realized at the bend datum), and the closed diagrams of the lifts;
* the two actions of each of its elements agree on `𝒩 ⊗ X`, the sum of the parts `p_c X^♮_c` (L3);
* for a realisable central projection `k` the cuts under `k` are finitely many orthogonal central projections with the
  sum `k`, each in `𝒞`, and every element of `𝒞` and every closed diagram of the lifts is a scalar on each of them. -/
theorem lemma_15_72_iii_atFrames {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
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
    let Wb := RecordDatum.WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
      (X.fusedWireSys E.srt E.rs E.readerL false)
    let hWb : Wb.Laws := RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
      (X.fusedWire_lawsSys E.srt E.rs E.readerL false)
    let Rb := I.datum.adjoinWire Wb
    let lawsb := adjoinWire_laws I.laws hWb
    let Act : ∀ {u : List (Fin Rb.letters)}, Rb.OMap u u → Prop := fun {_} f =>
      (Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false).ORealized R'.ι lawsb f
    ∃ B : RNatCell.BentCellPremises cell Np R' X E,
      ∀ {T : LiftTests Rb lawsb} (Pt : TestLetters T), Pt.FusedPasses B.Fl → Pt.ProjRuleOnWire B.Fl Act →
      (∀ z, (TestLifts.generators (WireCell.lifts B.Cw) T (WireCell.lifts_laws B.hC)).InPrintedC z ↔
        TestScalar (WireCell.lifts B.Cw) T z) ∧
      ∀ G : TestLifts (WireCell.lifts B.Cw) T,
      -- the finite test
      (∀ z, G.InPrintedC z ↔ TestScalar (WireCell.lifts B.Cw) T z) ∧
      -- a commutative algebra closed under adjoints
      (G.InPrintedC Rb.unit ∧ G.InPrintedC 0 ∧
        (∀ z z', G.InPrintedC z → G.InPrintedC z' → G.InPrintedC (z + z')) ∧
        (∀ (c : I.L.K) z, G.InPrintedC z → G.InPrintedC (c • z)) ∧
        (∀ z z', G.InPrintedC z → G.InPrintedC z' → G.InPrintedC (Rb.prod z z')) ∧
        (∀ z, G.InPrintedC z → G.InPrintedC (Rb.star z)) ∧
        (∀ z z', G.InPrintedC z → Rb.prod z z' = Rb.prod z' z)) ∧
      -- every realisable central projection
      (∀ z, Rb.IsCentral z → Rb.prod z z = z → Act (B.Fl.flatConj (ocut Rb z (oid lawsb []))) → G.InPrintedC z) ∧
      -- the closed diagrams of the lifts
      (∀ f : Rb.OMap [] [], (WireCell.lifts B.Cw).NeutralMap (U := []) (U' := []) f → (∀ i, Pt.strand.Nat i f) →
        ∃ z, G.InPrintedC z ∧ f = ocut Rb z (oid lawsb [])) ∧
      -- the two actions agree on `𝒩 ⊗ X`
      (∀ z, G.InPrintedC z → ∀ {u : List (Fin Rb.letters)} {ι : Type} (s : Finset ι) (c : ι → Rb.Reg → I.L.K),
        (∀ j ∈ s, G.InPrintedC (c j)) → ∀ (o : ι → G.O) (hu : ∀ j, G.word (o j) = u) {P : Rb.OMap u u},
        P = ∑ j ∈ s, ocut Rb (c j) (ocast Rb (hu j) (hu j) (G.lift (o j))) → ocut Rb z P = rcut lawsb z P) ∧
      -- the cuts under a realisable central projection
      (∀ k, Rb.IsCentral k → Rb.prod k k = k → Act (B.Fl.flatConj (ocut Rb k (oid lawsb []))) →
        ∃ S : Finset (Rb.Reg → I.L.K), (∀ e, e ∈ S ↔ IsPrintedCutUnder (WireCell.lifts B.Cw) T k e) ∧
          k = ∑ e ∈ S, e ∧
          (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Rb.prod e e' = 0) ∧
          (∀ e ∈ S, G.InPrintedC e ∧ Rb.star e = e ∧ Rb.prod e e = e ∧ e ≠ 0) ∧
          (∀ e ∈ S, ∀ z, G.InPrintedC z → ∃ c : I.L.K, Rb.prod e z = c • e) ∧
          (∀ e ∈ S, ∀ f : Rb.OMap [] [], (WireCell.lifts B.Cw).NeutralMap (U := []) (U' := []) f →
            (∀ i, Pt.strand.Nat i f) → ∃ c : I.L.K, ocut Rb e f = c • ocut Rb e (oid lawsb []))) := by
  intro I Wb hWb Rb lawsb Act
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL
      hF.opening hF.resolution hF.centre hF.available hF.support
  refine ⟨B, fun {T} Pt hFP hPW => ⟨TestLifts.generators_inPrintedC_iff (WireCell.lifts_laws B.hC), fun G => ?_⟩⟩
  have hmin : ∀ a, Rb.IsAtomIdem a → Rb.MinimalCentral a := fun a h => (wire_atom_split I Wb hWb hF.atoms a h).1
  have h := TestLifts.lemma_15_72_iii B.hC hmin G hw Pt.strand (Pt.projRule_of_wire B.Fl hFP hPW) (fun _ h => h)
  kernel_exact h

end SymPlGH.Paper.Section15Steps
