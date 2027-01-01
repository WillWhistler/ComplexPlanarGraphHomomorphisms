module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopy
public import SymPlGH.Evaluation.Odd.Codes.FrobDiagAlgebraic
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The entries of the copies of the comparison codes lie in the field of the record (Section 15)

Lemma 15.17 (the copies at the slots of a sort), Lemma 15.23 (the scalars of
the codes in the field of the record), Lemma 15.17.

* `diagEntries`: the entries of the product and the unit of the sub-codes `cellDiagCode (Dd j)` of the comparison
  codes, of their isometries `Dm` and of the slot embeddings of coordinates `Cd`, a finite set of algebraic numbers
  (`diagEntries_algebraic`), so a record frame of the cell can be chosen with them in its field
  (`RNatCell.exists_rnatFrameFacts_extra`);
* `sortCopyField_jCopy`: **the entries of the copies of the comparison codes lie in the field of the record**
  (`SortCopyField` at `comp j`), when the field contains `diagEntries` and the coordinates of the resolution and of the
  old reference are over it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

section Entries

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : Codes.FrobCodeFamily σ} (Cd : F.Coords)
  (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))

/-- **The entries of the sub-codes of the comparison codes, of their isometries and of the slot embeddings.** -/
def diagEntries : Finset ℂ :=
  (Finset.univ.biUnion fun j : Fin 2 =>
    ((Finset.univ.image fun p : (cellDiagCode (Dd j)).H × ((cellDiagCode (Dd j)).H × (cellDiagCode (Dd j)).H) =>
        (cellDiagCode (Dd j)).m p.1 p.2) ∪
      Finset.univ.image fun a : (cellDiagCode (Dd j)).H => (cellDiagCode (Dd j)).η a ()) ∪
    Finset.univ.image fun p : (sc (.comp j)).K.code.H × Fin (kc j) => (Dd j).Dm p.1 p.2) ∪
  (Finset.univ.biUnion fun s => Finset.univ.biUnion fun x : Cd.X s =>
    Finset.univ.image fun p : Cd.frameCode.H × (F.code s).H => Cd.gmat s x p.1 p.2)

/-- **The entries of the sub-codes of the comparison codes, of their isometries and of the slot embeddings are
algebraic.** -/
theorem diagEntries_algebraic (hper : 2 < period) (hF : F.Algebraic) :
    ∀ z ∈ diagEntries Cd sc kc Dd, IsAlgebraic ℚ z := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
        exact ((sc (.comp j)).diagLeft hper (Dd j)).m_algebraic p.1 p.2
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
        exact ((sc (.comp j)).diagLeft hper (Dd j)).η_algebraic a ()
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
      exact (Dd j).Dm_algebraic p.1 p.2
  · obtain ⟨s, -, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨x, -, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
    exact Cd.gmat_algebraic hF s x p.1 p.2

variable {Cd sc kc Dd} {L : ExactFieldPresentation} (h : ∀ z ∈ diagEntries Cd sc kc Dd, z ∈ L.complexEmbedding.range)
  (j : Fin 2)

include h

/-- The product of the sub-code is over a field containing the entries. -/
theorem diagEntries_m : MatOverL L (cellDiagCode (Dd j)).m := fun a p =>
  h _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, p), Finset.mem_univ _, rfl⟩))⟩))

/-- The unit of the sub-code is over a field containing the entries. -/
theorem diagEntries_η : MatOverL L (cellDiagCode (Dd j)).η := fun a _ =>
  h _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))⟩))

/-- The isometry of the sub-code is over a field containing the entries. -/
theorem diagEntries_Dm : MatOverL L (Dd j).Dm := fun a b =>
  h _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩)⟩))

/-- The slot embeddings are over a field containing the entries. -/
theorem diagEntries_gmat (s : σ) (x : Cd.X s) : MatOverL L (Cd.gmat s x) := fun a b =>
  h _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩⟩⟩))

end Entries

open scoped Notation.ND_cellJ

variable {hper : 2 < period} {sc : RNatSort → CellSortCode Y} {kc : Fin 2 → ℕ}
  {Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)}
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) {Cd : (ND).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((ND).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (ND).charged) (ND).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (j : Fin 2)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (ND).G (ND).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

include E hK hO in
/-- **The entries of the copies of the comparison code at the comparison sort `comp j` lie in the field of the
record** (`SortCopyField`), when the field contains `diagEntries` and the coordinates of the resolution and of the old
reference are over it. -/
theorem sortCopyField_jCopy (h : ∀ z ∈ diagEntries Cd sc kc Dd, z ∈ X.L.complexEmbedding.range)
    (hR : MatOverL X.L R'.ι) :
    SortCopyField Y (ND) R' (diagRho sc Dd j) (RNatSort.comp j) (sortsLeftD_G_comp Y L j) X :=
  sortCopyField_of Y (ND) R' (Kc := cellDiagCode (Dd j)) (diagRho sc Dd j) (RNatSort.comp j)
    (sortsLeftD_G_comp Y L j) X E hK hO (diagEntries_m h j) (diagEntries_η h j) (diagEntries_Dm h j) hR
    (diagEntries_gmat h)

end SymPlGH.Evaluation.Odd.Record.RNatCell
