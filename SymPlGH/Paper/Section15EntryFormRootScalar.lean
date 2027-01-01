module

public import SymPlGH.Paper.Section15EntryFormOneList
public import SymPlGH.Evaluation.Odd.Record.R.RNatCapFrameBent

/-!
# The root is a scalar in the entry route, and the cut `h c₀`

In the route to the complete entries the root `h` passes the vacua of the cell, so it is a
scalar of the whole lifts of the cell (`BentCellPremises.availableCuts_root`). Hence `h c₀` is a
scalar for every scalar letter atom `c₀`, and the atoms below it sum to it.

* `nonempty_entryRouteClassInputs_rootScalar_atFrames`: at every record frame of the codes of the
  verification component there are inputs of the route at the class corners whose root is a
  scalar of the whole lifts of their cell;
* `EntryRouteClassInputs.sum_atoms_rootCut_of_root`: when the root is a scalar, finitely many atoms
  below `h c₀` sum to `h c₀`;
* `EntryRouteClassInputs.rootCut_eq_of_root_passes`: when the root is a scalar and passes the
  embedded letters, `h c₀ = c₀`: the atom `c₀` read as one lies below `h`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

set_option maxHeartbeats 900000 in
/-- **The root is a scalar in the route at the class corners** at every record frame of the codes of
the verification component: the root passes the vacua of the cell of the inputs of the route. -/
theorem nonempty_entryRouteClassInputs_rootScalar_atFrames {q : ℕ} {P : Presentation q q}
    {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s))
    (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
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
    ∃ A : EntryRouteClassInputs I hF.atoms, (WireCell.lifts A.C).Scalar (I.datum.adjoinWire A.W).root := by
  intro I
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, -⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL
      hF.opening hF.resolution hF.centre hF.available hF.support
  let Bp := B.bentPremisesMem rd hδ hF.available hF.support hMb hV hT hcr hcl hcov hcovr hor hS hP
    (B.cornerDensitiesMem_of rd hδ hF.available hF.support hF.atoms hMb hV hT hcr hcl hS hw)
  have hroot := WireCell.lifts_scalar_of_available B.hC (B.availableCuts_root rd hδ hF.available hF.support hw) rfl
    I.laws.root_central
  exact ⟨(Bp.bentRouteInputsMem rd hδ hF.available hF.support).entryRouteClassInputs rd hδ hF.available
      hF.support, hroot⟩

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

/-- **The atoms below `h c₀` sum to `h c₀`** when the root is a scalar of the whole lifts. -/
theorem EntryRouteClassInputs.sum_atoms_rootCut_of_root {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (hroot : (WireCell.lifts A.C).Scalar (I.datum.adjoinWire A.W).root) {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀) :
    ∃ T : Finset {e : (WireCell.lifts A.C).Atom //
        (I.datum.adjoinWire A.W).prod e.1 ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) = e.1},
      (I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀ = ∑ a ∈ T, a.1.1 :=
  EntryRouteClassInputs.sum_atoms_rootCut A hc₀ ((WireCell.lifts A.C).scalar_prod hroot hc₀.1.2)

/-- **The atom `c₀` lies below the root** when the root is a scalar passing the embedded letters: then
`h c₀` is a nonzero self-adjoint idempotent of the algebra of the scalars passing those letters below
the atom `c₀`, so `h c₀ = c₀`. -/
theorem EntryRouteClassInputs.rootCut_eq_of_root_passes {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (hroot : (WireCell.lifts A.C).Scalar (I.datum.adjoinWire A.W).root)
    (hpass : (I.datum.adjoinWire A.W).LetterCentralOn (adjoinWire_laws I.laws A.hW) (Set.range wemb)
      (I.datum.adjoinWire A.W).root)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) :
    (I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀ = c₀ := by
  have hcC : (I.datum.adjoinWire A.W).IsCentral c₀ := LetterAlgebra.IsAtom.isCentral hc₀
  have hcc : (I.datum.adjoinWire A.W).prod c₀ c₀ = c₀ := LetterAlgebra.IsAtom.idem hc₀
  have hmem : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).mem
      (I.datum.adjoinWire A.W).root := ⟨hpass, hroot⟩
  obtain ⟨heC, hee, -⟩ := prod_root_cut (adjoinWire_laws I.laws A.hW) hcC hcc
  have hz := hc₀.2.2.2.2 ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀)
    ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb) |>.prod_mem hmem hc₀.1)
    (star_eq_of_centralIdem (adjoinWire_laws I.laws A.hW) heC hee) hee
    (by rw [← (I.datum.adjoinWire A.W).prod_assoc (adjoinWire_laws I.laws A.hW),
      prod_comm_of_central hcC, (I.datum.adjoinWire A.W).prod_assoc (adjoinWire_laws I.laws A.hW), hcc])
  rcases hz with h0 | h1
  · exfalso
    have hr := (adjoinWire_laws I.laws A.hW).reading_mul (I.datum.adjoinWire A.W).root c₀
      (adjoinWire_laws I.laws A.hW).root_central hcC
    rw [h0, (adjoinWire_laws I.laws A.hW).reading_root, hζ, mul_one] at hr
    simp at hr
  · exact h1

end SymPlGH.Paper.EntryForm
