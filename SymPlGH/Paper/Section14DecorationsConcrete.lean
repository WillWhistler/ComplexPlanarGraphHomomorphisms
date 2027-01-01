module

public import SymPlGH.Paper.Section14DecorationsRecord
public import SymPlGH.Paper.Section14DecorationsDatum
public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14RecordTableLedgerRun
public import SymPlGH.Paper.Section14RecordPlusCloseFold
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables
public import SymPlGH.Paper.Section14RecordPlusRunsChainFlatD
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusDatumWords

/-!
# Lemma 14.47 at the records of the run of Lemma 14.23 (Section 14.10)

At the matrix of an even datum, the construction of Lemma 14.23 (`Section14Concrete`, from its clauses
`Section14ConcreteParts` and a wire system) runs from the entrance through the moves to a closed record. At every closed
record of the run, Lemma 14.47 holds for its expansion `D⁺` with no further premise (`lemma_14_47_concrete`,
`lemma_14_47_of_parts`):

* the runs of `D⁺` are arcs and ribbons with their leaf wires, the record is covered, well typed, and the content of its
  plane is a box on the empty string (`Section14Pieces.outcome_spec`, `plusRunInvW_closed`, `legWiresC_closed`);
* the catalogue of the expansion tells its letters apart, keeps the colours, spells in old letters and flattens as the
  datum does (`plusCatalogue_lettersApart`, `plusCatalogue_transColour`, `plusCatalogue_oldWords`,
  `plusCatalogue_wordsListed`, `flatTops_flatD`);
* `D⁺` is typed by its letters, because its expansion closes (`Record.plusWith_closes`, `letTyped_of_expandVars`, with
  the pieces of the table, `Section14Concrete.tableValue`);
* the lifted letters of the typed names of `D⁺` satisfy the laws of the names (`plusLifts_mate`, `plusLifts_dual`,
  `plusTDatum_sort_dual`), with the twists of the slots (`plusSlotTwist`) and principal readers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- The transports of the kit at the matrix of the datum. -/
abbrev concExtra : List PlusKey := kitExtra X (routeBlocks X) (routeBanks X)

/-- **The lifted letters of the typed names of `D⁺`** at the matrix of the datum. -/
abbrev concTL : LiftedLetters (plusTDatum X (routeTyping X) (concExtra X))
    (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters (Equiv.Perm (ClassVariant D DL DR C)) :=
  routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

/-- The twists of the slots of the lifted letters. -/
theorem concHτ : SlotTwist (concTL X) (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X))
    (plusDataKit X (routeBlocks X) (routeBanks X)).R.readerCount
    (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
    (plusTau X (routeTyping X) (concExtra X)) :=
  plusSlotTwist X (routeTyping X) (concExtra X)

instance concPrincipal : (plusTDatum X (routeTyping X) (concExtra X)).PrincipalReaders :=
  EvenDatumCore.principalReaders (plusTD X (routeTyping X) (concExtra X)) _ _

/-- **The conclusions of Lemma 14.47 at the expansion `D⁺` of a closed record of the run** at the matrix of the
datum, for the text tuple `y`: the conditions on the ribbons, the facts of the names, the names at every occurrence
from the reference occurrence, the label at the start of a labelled leaf, and the bijections of the slots. -/
def Lemma1447At (Cp : FramedCyclicPresentation D period') (r : Record)
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) : Prop :=
    let Cat := concreteCat X
    let K := recordKit X Cp.tagPeriod
    let TL := concTL X
    let hτ := concHτ X
    let code := textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
    (Record.ribbonDiagram Cat K r).PathsWF ∧
    (Record.ribbonDiagram Cat K r).Names (Record.leafVals Cat K r TL hτ code y)
      (Record.namesJ Cat K r TL hτ code y) (Record.namesSt Cat K r TL hτ code y) ∧
    (∀ Y x0, ((Record.ribbonDiagram Cat K r).path Y).head? = some x0 → ∀ x ∈ (Record.ribbonDiagram Cat K r).path Y,
      Record.namesJ Cat K r TL hτ code y Y x0 x
        ((Record.ribbonDiagram Cat K r).aOcc (Record.leafVals Cat K r TL hτ code y) Y x.1 x.2)) ∧
    (∀ Y, (Record.ribbonDiagram Cat K r).progNode Y = .leaf → ∀ x0,
      ((Record.ribbonDiagram Cat K r).path Y).head? = some x0 →
      Record.namesSt Cat K r TL hτ code y Y x0
        ((Record.ribbonDiagram Cat K r).wLeaf (Record.leafVals Cat K r TL hτ code y) Y)) ∧
    (∀ Y c ch, Y < Cat.n0 r.program → (Record.ribbonDiagram Cat K r).slotChild Y c = some ch →
      0 < Record.flen Cat K r ch → ∀ x0 xc, ((Record.ribbonDiagram Cat K r).path Y).head? = some x0 →
      ((Record.ribbonDiagram Cat K r).path ch).head? = some xc →
      Record.namesJ Cat K r TL hτ code y ch xc (partOcc Y c x0)
        ((Record.ribbonDiagram Cat K r).bSlot (Record.leafVals Cat K r TL hτ code y) Y c ch))

/-- **Lemma 14.47 at every closed record of the run of Lemma 14.23**, at the matrix of the datum. -/
theorem lemma_14_47_concrete (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) :
    Lemma1447At X Cp r y := by
  unfold Lemma1447At
  intro Cat K TL hτ code
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  obtain ⟨-, hR, hLW⟩ := plusRunInvW_closed hcl hplus.runs
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hf : ∀ ws, Cat.flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, Cat.flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have htyp : LetTyped (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws Cat K r) (Record.plusD Cat K r) := by
    obtain ⟨E, ps, hE⟩ := Record.plusWith_closes Cat (Record.runStarts Cat K r) K r hl hold hinv.typed hplus.covered
      hlt ⟨hs, ht⟩
    exact letTyped_of_expandVars _ _ _ hE
  exact lemma_14_47_record (hPR := concPrincipal X) (Cat := Cat) (K := K) (TL := TL) (hτ := hτ) (code := code)
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hl hold hinv.typed hplus.covered hlt ⟨hs, ht⟩
    hLW (legWiresC_closed hcl hplus.runs) hR hcl hplus.runs (flatTops_flatD Cat (routeBlocks X).wl hf ha r.program)
    hf ha htyp (plusLifts_mate X (routeTyping X) (concExtra X))
    (fun l x => plusLifts_dual X (routeTyping X) (concExtra X) l x)
    (plusTDatum_sort_dual X (routeTyping X) (concExtra X)) y

end SymPlGH.Paper.Decorations
