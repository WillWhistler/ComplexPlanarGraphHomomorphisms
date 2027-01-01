module

public import SymPlGH.Paper.PrintedFirstB15Parts
public import SymPlGH.Paper.Section15EntryFormFull
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut
public import SymPlGH.Paper.Section15ShoreVacuum

/-!
# Lemma 15.16 at the objects of the print

Lemma 15.16 (fine classes, coordinates, transparency) at the objects of Section 15
(`PrintedFirstB.lemma_15_16_printed_full`). Every two-power cyclic presentation of entry period `2^s`, `s ≥ 2`, of
finite raw type is presented, with the same weighted matrix, over a field with a conjugation and the square roots
(`RootsPresentationOf`). At that presentation, at every support pair, every charged support datum `S` and every cell,
the following hold.

* (a) the fine family at the fine palette of the cell, at the class charts of the pair (`exists_fineFamily`,
  `fineFamily_braids`);
* (b) the vacua `P₀`, with `s > 0`, of the fine carriers of both shores (`ShoreSide.Vacuum`), each `P₀` the vacuum
  projection of the fine code data of the cell and a realisable map (`shoreVacuum_of`), and the position
  groups and the fusion identities of the host at every component of the fine opening (`exists_positionGroup`,
  `hostProj_fusion`, `hostProj_zero`);
* (c) at every record frame of the cell's own codes, with the whole lifts of the corners of the classes, the scalar
  calculus with signed coordinates at every nonzero projection `e` with the two properties (`exists_atomReading`,
  `nonempty_pairSetup_of_closedScalarsAt`, `exists_unitarySuperFibre_of_closedScalarsAt`,
  `exists_atomChart_of_closedScalarsAt`);
* (d) the projection rule for the lifts of the cell and for every object of grade zero, at every place
  (`famLifts_projRule`, `gradeZero_projRule`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.GradeZero

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.Paper.Section15 SymPlGH.Paper.Section15Steps SymPlGH.Paper.EntryForm

/-- **Clauses (a), (b) and (d) of Lemma 15.16 at a cell**: (a) the fine family of the fine palette of the shore
matrices of the cell at the class charts of the pair; (b) the vacua of the fine carriers of the two shores, each `P₀` realisable (`shoreVacuum_of`), and at every
component of the fine opening of the fine code data of the cell the position groups of the two strands and the fusion
identities of the host projections; (d) at every place `c₀` the projection rule of the lifts of the shores
(`famLifts_projRule`), of their native lifts (`native_projRule`) and of every object of grade zero
(`gradeZero_projRule`), at the whole reference of the opening
of the cell. -/
def GradesAtCell {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)}
    {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} (cell : RNatCell S C finite) : Prop :=
  type_of% (SupportFinePalette.exists_fineFamily cell.M.X S.charts.right S.charts.rightForm S.charts.left
      S.charts.leftForm) ∧
  type_of% (SupportFinePalette.fineFamily_braids cell.M.X S.charts.right S.charts.rightForm S.charts.left
      S.charts.leftForm) ∧
  type_of% (shoreVacuum_of cell.M cell.d) ∧
  (∀ c : FineCut cell.d,
    type_of% (StrandComponent.exists_positionGroup c.strands.KR) ∧
    type_of% (StrandComponent.exists_positionGroup c.strands.KL) ∧
    type_of% (CutStrands.hostProj_fusion c.strands) ∧ type_of% (CutStrands.hostProj_zero c.strands)) ∧
  type_of% (fun c₀ => (famLifts_projRule (M := cell.M) (xfer := cell.xfer) (d := cell.d) (O := cell.O)
      (hV := corner_one cell.O.res) (hp := one_mem_refAlg' cell.O.res)
      (pDL := cpass_whole cell.O.res cell.M.DL) (pAR := cpass_whole cell.O.res cell.M.AR)
      (pL1 := cpass_whole cell.O.res cell.M.L1) (pLv := cpass_whole cell.O.res cell.M.Lv)
      (pAL := cpass_whole cell.O.res cell.M.AL) (pR1 := cpass_whole cell.O.res cell.M.R1)
      (pRv := cpass_whole cell.O.res cell.M.Rv) (pDR := cpass_whole cell.O.res cell.M.DR)
      (positive := cell.positive) (conj := cell.conj) (keep := cell.keep) (roots := cell.roots)
      cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.h_vv c₀ cell.lxfer)) ∧
  type_of% (fun c₀ => Detectors.Alpha.native_projRule _ (famLifts_projRule (M := cell.M) (xfer := cell.xfer)
      (d := cell.d) (O := cell.O)
      (hV := corner_one cell.O.res) (hp := one_mem_refAlg' cell.O.res)
      (pDL := cpass_whole cell.O.res cell.M.DL) (pAR := cpass_whole cell.O.res cell.M.AR)
      (pL1 := cpass_whole cell.O.res cell.M.L1) (pLv := cpass_whole cell.O.res cell.M.Lv)
      (pAL := cpass_whole cell.O.res cell.M.AL) (pR1 := cpass_whole cell.O.res cell.M.R1)
      (pRv := cpass_whole cell.O.res cell.M.Rv) (pDR := cpass_whole cell.O.res cell.M.DR)
      (positive := cell.positive) (conj := cell.conj) (keep := cell.keep) (roots := cell.roots)
      cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.h_vv c₀ cell.lxfer)) ∧
  type_of% (fun c₀ => (fun {X} {rX} => gradeZero_projRule (M := cell.M) (xfer := cell.xfer) (d := cell.d) (O := cell.O)
      (hV := corner_one cell.O.res) (hp := one_mem_refAlg' cell.O.res)
      (pDL := cpass_whole cell.O.res cell.M.DL) (pAR := cpass_whole cell.O.res cell.M.AR)
      (pL1 := cpass_whole cell.O.res cell.M.L1) (pLv := cpass_whole cell.O.res cell.M.Lv)
      (pAL := cpass_whole cell.O.res cell.M.AL) (pR1 := cpass_whole cell.O.res cell.M.R1)
      (pRv := cpass_whole cell.O.res cell.M.Rv) (pDR := cpass_whole cell.O.res cell.M.DR)
      (positive := cell.positive) (conj := cell.conj) (keep := cell.keep) (roots := cell.roots)
      cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.h_vv c₀ cell.lxfer
      (X := X) (rX := rX)))

set_option maxHeartbeats 2000000 in
/-- **Clauses (a), (b) and (d) of Lemma 15.16 hold at every cell** (`GradesAtCell`). -/
theorem gradesAtCell {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)}
    {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} (cell : RNatCell S C finite) :
    GradesAtCell cell := by
  have h1 := fun c₀ => (famLifts_projRule (M := cell.M) (xfer := cell.xfer) (d := cell.d) (O := cell.O)
        (hV := corner_one cell.O.res) (hp := one_mem_refAlg' cell.O.res)
        (pDL := cpass_whole cell.O.res cell.M.DL) (pAR := cpass_whole cell.O.res cell.M.AR)
        (pL1 := cpass_whole cell.O.res cell.M.L1) (pLv := cpass_whole cell.O.res cell.M.Lv)
        (pAL := cpass_whole cell.O.res cell.M.AL) (pR1 := cpass_whole cell.O.res cell.M.R1)
        (pRv := cpass_whole cell.O.res cell.M.Rv) (pDR := cpass_whole cell.O.res cell.M.DR)
        (positive := cell.positive) (conj := cell.conj) (keep := cell.keep) (roots := cell.roots)
        cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.h_vv c₀ cell.lxfer)
  have h2 := fun c₀ => (fun {X} {rX} => gradeZero_projRule (M := cell.M) (xfer := cell.xfer) (d := cell.d)
        (O := cell.O)
        (hV := corner_one cell.O.res) (hp := one_mem_refAlg' cell.O.res)
        (pDL := cpass_whole cell.O.res cell.M.DL) (pAR := cpass_whole cell.O.res cell.M.AR)
        (pL1 := cpass_whole cell.O.res cell.M.L1) (pLv := cpass_whole cell.O.res cell.M.Lv)
        (pAL := cpass_whole cell.O.res cell.M.AL) (pR1 := cpass_whole cell.O.res cell.M.R1)
        (pRv := cpass_whole cell.O.res cell.M.Rv) (pDR := cpass_whole cell.O.res cell.M.DR)
        (positive := cell.positive) (conj := cell.conj) (keep := cell.keep) (roots := cell.roots)
        cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.h_vv c₀ cell.lxfer
        (X := X) (rX := rX))
  refine ⟨SupportFinePalette.exists_fineFamily cell.M.X S.charts.right S.charts.rightForm S.charts.left
      S.charts.leftForm,
    SupportFinePalette.fineFamily_braids cell.M.X S.charts.right S.charts.rightForm S.charts.left S.charts.leftForm,
    shoreVacuum_of cell.M cell.d,
    fun c => ⟨StrandComponent.exists_positionGroup _, StrandComponent.exists_positionGroup _,
      CutStrands.hostProj_fusion _, CutStrands.hostProj_zero _⟩, ?_, ?_, ?_⟩
  · kernel_exact_at_goal h1
  · kernel_exact_at_goal fun c₀ => Detectors.Alpha.native_projRule _ (h1 c₀)
  · kernel_exact_at_goal h2

/-- **Clause (c) of Lemma 15.16 at whole lifts `W`** with their laws and split by the field: every atom of the scalars
of `W` under the inclusions of a list of types has a lawful reading (`exists_atomReading`), and at every nonzero
self-adjoint idempotent scalar `e` of `W` on which every closed diagram of the calculus is a multiple of `e`
(`ClosedScalarsAt`) the objects of grade zero cut by `e` are a scalar calculus with signed coordinates: the pair setup
of the calculus, the unitary super fibre of its ranges, and at every type of the list under `e` an atom chart
(`nonempty_pairSetup_of_closedScalarsAt`, `exists_unitarySuperFibre_of_closedScalarsAt`,
`exists_atomChart_of_closedScalarsAt`). -/
def ScalarCalculusAt {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    (W : R.WholeLifts laws) (hW : W.Laws) (hsplit : W.Split) : Prop :=
  (∀ {p : ℕ}, type_of% (exists_atomReading (p := p) hW hsplit)) ∧
  ∀ {p : ℕ} (ty : Fin p → W.T) {e : R.Reg → L.K} (hS : W.Scalar e) (hstar : R.star e = e)
    (hidem : R.prod e e = e) (hne : e ≠ 0) (hcl : ClosedScalarsAt W e),
    type_of% (nonempty_pairSetup_of_closedScalarsAt hW ty hS hstar hidem hne hcl) ∧
    type_of% (exists_unitarySuperFibre_of_closedScalarsAt hW ty hS hstar hidem hne hcl) ∧
    ∀ a : Fin p, type_of% (exists_atomChart_of_closedScalarsAt hW ty hS hstar hidem hne hcl a)

/-- **Clause (c) of Lemma 15.16 holds at all whole lifts with their laws, split by the field.** -/
theorem scalarCalculusAt {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    (W : R.WholeLifts laws) (hW : W.Laws) (hsplit : W.Split) : ScalarCalculusAt W hW hsplit :=
  ⟨fun {_} => exists_atomReading hW hsplit, fun ty _ hS hstar hidem hne hcl =>
    ⟨nonempty_pairSetup_of_closedScalarsAt hW ty hS hstar hidem hne hcl,
      exists_unitarySuperFibre_of_closedScalarsAt hW ty hS hstar hidem hne hcl,
      fun a => exists_atomChart_of_closedScalarsAt hW ty hS hstar hidem hne hcl a⟩⟩

set_option hygiene false in
local notation "NC" => openedNewCodes (cellCodes cell Lc) L

set_option hygiene false in
local notation "NpC" => cellPlacement cell (cellCodes cell Lc) L

set_option maxHeartbeats 3000000 in
/-- **Clause (c) of Lemma 15.16 at a record frame of the cell's own codes**: there are the cell premises `B` with the
members `Mb` (the class corners) and their laws giving the inputs `A` of the route (as in Theorem 15.20), and at
the whole lifts of the cell `A.C` of the inputs, with their laws and split by the field at the minimal central
atoms of the frame, the scalar calculus with signed coordinates (`ScalarCalculusAt`). -/
def GradeZeroAtFrame {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)}
    {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell (NpC) R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
      (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF) : Prop :=
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ (rd : _) (hδ : _) (B : RNatCell.BentCellPremises cell (NpC) R' X E) (Mb : _) (hMb : _) (hV : _) (hT : _)
      (hcr : _) (hcl : _) (hcov : _) (hcovr : _) (hor : _) (hS : _) (hP : _) (hw : _),
    let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor hS
      hP hw
    ScalarCalculusAt (WireCell.lifts A.C) (WireCell.lifts_laws A.hC)
      ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC)
        fun a h => (wire_atom_split I A.W A.hW hF.atoms a h).1)

set_option maxHeartbeats 3000000 in
/-- **Clause (c) of Lemma 15.16 at every record frame of the cell's own codes** (`GradeZeroAtFrame`), at the cell
premises of Theorem 15.20 (`theorem_15_20_printed_all`). -/
theorem gradeZeroAtFrame {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc)) (hLc : cell.OwnCodesJ Lc)
    (hN : RNatCodes cell (NpC))
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell (NpC) R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
      (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF) :
    GradeZeroAtFrame cell Lc L R' X E CL PF hF := by
  obtain ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, -⟩ :=
    theorem_15_20_printed_all C hs finite roots pair S cell Lc L hLc hN R' X E CL PF hF
  exact ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, scalarCalculusAt _ _ _⟩

set_option maxHeartbeats 3000000 in
/-- **Lemma 15.16 (fine classes, coordinates, transparency)** at the objects of the print: every two-power cyclic
presentation of entry period `2^s`, `s ≥ 2`, of finite raw type is presented, with the same weighted matrix, over a
field with a conjugation and the square roots, with finite raw type (`RootsPresentationOf`); at that presentation, at
every support pair, every charged support datum `S` and every cell:
* clauses (a), (b) and (d) hold at the cell (`GradesAtCell`: the fine family at the fine palette of the cell at the
  charts of the pair; the vacua `P₀`, `s > 0`, of both shores and the position groups and fusion identities at
  every component of the fine opening; the projection rule of the lifts of the cell and of every object of grade zero
  at every place);
* clause (c) holds at every record frame of the cell's own codes, with its frame facts: with the whole lifts of the
  class corners of Theorem 15.20, the scalar calculus with signed coordinates at every nonzero projection with the
  two properties (`GradeZeroAtFrame`); such a frame exists, rooted below the place of the cell (Lemma 15.67). -/
theorem _root_.SymPlGH.Paper.PrintedFirstB.lemma_15_16_printed_full {q : ℕ} {P : Presentation q q}
    {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s))),
        haveI : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
        haveI : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
        ∀ (S : ChargedSupportInputs D' (2 ^ s) pair) (cell : RNatCell S C' finite'),
        GradesAtCell cell ∧
        (∀ (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc)) (_ : cell.OwnCodesJ Lc)
          (_ : RNatCodes cell (NpC)) (Cd : (NC).family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D' (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
            (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
          (E : X.ExtendedReaders) (q' : ℕ)
          (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
            (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
          (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
          (hF : RNatFrameFacts cell (NpC) R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
            (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF),
          GradeZeroAtFrame cell Lc L R' X E CL PF hF) ∧
        ∃ (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc)) (_ : cell.OwnCodesJ Lc)
          (_ : RNatCodes cell (NpC)) (Cd : (NC).family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D' (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
            (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
          (E : X.ExtendedReaders) (q' : ℕ)
          (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
            (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
          (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
          (hF : RNatFrameFacts cell (NpC) R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
            (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF),
          GradeZeroAtFrame cell Lc L R' X E CL PF hF := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', finite', roots', rep, fun pair => ?_⟩
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  intro S cell
  refine ⟨gradesAtCell cell, fun Lc L hLc hN Cd k' R'' X E q' CL PF hF =>
    gradeZeroAtFrame C' hs finite' roots' pair S cell Lc L hLc hN R'' X E CL PF hF, ?_⟩
  obtain ⟨N, Np, hN⟩ := lemma_15_67 C' hs finite' roots' pair S cell
  obtain ⟨Lc, L, J, hNe, hLc, hNp⟩ := hN.own
  subst hNe
  obtain rfl := eq_of_heq hNp
  obtain ⟨Cd, k', R'', X, E, q', CL, PF, hF⟩ := cell.exists_rnatFrameFacts hN
  exact ⟨Lc, L, hLc, hN, Cd, k', R'', X, E, q', CL, PF, hF,
    gradeZeroAtFrame C' hs finite' roots' pair S cell Lc L hLc hN R'' X E CL PF hF⟩

/-- **Lemma 15.16 (fine classes, coordinates, transparency).** The printed statement: `SymPlGH.Paper.PrintedFirstB.lemma_15_16_printed_full`. -/
alias _root_.SymPlGH.Paper.PrintedFirstB.lemma_15_16_printed := SymPlGH.Paper.PrintedFirstB.lemma_15_16_printed_full

end SymPlGH.Paper.GradeZero
