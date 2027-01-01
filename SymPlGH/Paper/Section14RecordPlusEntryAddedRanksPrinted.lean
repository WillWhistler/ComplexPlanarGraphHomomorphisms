module

public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsKit
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksLifts
public import SymPlGH.Paper.Section14RecordPlusEntryLegAuxKit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14DecorationsDatum
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowReached

/-!
# The values printed at the legs read backwards at the records of the run (Section 14.10, Lemma 14.47;
Lemma 14.37)

At every closed record of the run of Lemma 14.23, at the matrix of the datum, the value proposed at every leg read
backwards (`pvClosed`) is printed there (`printsLegs_concrete`): the slot of a text variable of `D⁺` moved along a chain
of letters of `D⁺` from its reader to the letter of the leg. The crossings pass the letters of the flattened nodes
(`crossStep_passes`), the chains of the flattened nodes have their shape (`Record.chainOfF_spec`), the start of the
run of every leg read backwards is found (`Record.bwdLegWalk_found`), and the flattened program has a node
(`length_flatD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Concrete

open SymPlGH.TwoSorted SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The values proposed at the legs read backwards are printed there at every closed record of the run of Lemma
14.23** (Lemma 14.47; Lemma 14.37), at the matrix of the datum: at every public tuple in range and every leg
read backwards, the value `pvClosed` is the slot of a text variable of `D⁺` moved along a chain of letters of `D⁺` from
its reader to the letter of the leg. -/
theorem printsLegs_concrete (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    (a₀ : Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters)
    (dflt : Fin (plusDataKit X (routeBlocks X) (routeBanks X)).labels) :
    PrintsLegs (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (act := plusAct X (routeTyping X) (concExtra X))
      (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
      (pvClosed (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) a₀ dflt) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  obtain ⟨-, hR, hLW⟩ := plusRunInvW_closed hcl hplus.runs
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  obtain ⟨E, ps, hE⟩ := Record.plusWith_closes (concreteCat X)
    (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) r hl hold hinv.typed
    hplus.covered hlt ⟨hs, ht⟩
  have htyp : LetTyped (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) :=
    letTyped_of_expandVars _ _ _ hE
  have hflatT := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  have hwt : r.WellTyped (recordKit X Cp.tagPeriod) := hinv.typed
  have hcov : r.Covered (concreteCat X) (recordKit X Cp.tagPeriod) := hplus.covered
  have hinvR : PlusRunInvW (concreteCat X) (recordKit X Cp.tagPeriod) r := hplus.runs
  have hLC : Record.LegWiresC (concreteCat X) (recordKit X Cp.tagPeriod) r := legWiresC_closed hcl hplus.runs
  have hn0 : 0 < (concreteCat X).n0 r.program := by
    rw [n0_eq_flatD hf, length_flatD]
    omega
  have hpass : ∀ {Y : ℕ}, Y < (concreteCat X).n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusTagged (concreteCat X) (recordKit X Cp.tagPeriod) r).2 Y B →
      OccAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusTagged (concreteCat X) (recordKit X Cp.tagPeriod) r).2 Y B' → ∀ {o : ℕ},
      CrossStep (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusTagged (concreteCat X) (recordKit X Cp.tagPeriod) r).2 Y o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged (concreteCat X) (recordKit X Cp.tagPeriod) r).2 0 ∧
        ∀ p < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Y, ∃ j,
          j < (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) t).length ∧
          plusPasses (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) l s t j ∧
          blockLetter (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) Y B' p =
            (o, (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) s).length + j) ∧
          blockLetter (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) Y B p =
            (o, tableCont (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) s
              (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) s).length j) :=
    fun hY _ _ hB hB' _ hc => crossStep_passes (concreteCat X) (recordKit X Cp.tagPeriod) htr r hcov hY hB hB' hc
  have hspec : ∀ Y Ch, Y < (concreteCat X).n0 r.program →
      0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Y →
      Record.chainOfF (concreteCat X) (recordKit X Cp.tagPeriod) r Y = some Ch →
      Record.ChainSpec (concreteCat X) (recordKit X Cp.tagPeriod) r Y Ch :=
    fun Y Ch hY hL => (Record.chainOfF_spec htr hcov hcl hinvR hflatT hY hL).1 Ch
  have hwalk : ∀ k < (Record.bwdLegs (concreteCat X) (recordKit X Cp.tagPeriod) r).length,
      (Record.bwdLegWalk (concreteCat X) (recordKit X Cp.tagPeriod) r k).isSome := fun k hk =>
    Record.bwdLegWalk_found hinj htr hl hold hwt hcov hlt ⟨hs, ht⟩ hLW hLC hR hcl hinvR hflatT hf ha
      (plusCatalogue_colour_not_old X (routeBlocks X) (routeBanks X))
      (plusCatalogue_readoutWire_old X (routeBlocks X) (routeBanks X)) hk
  have hsd : ∀ y, (plusTDatum X (routeTyping X) (concExtra X)).letterSort
      ((plusTD X (routeTyping X) (concExtra X)).lo (dualLetter y)) =
      (plusTDatum X (routeTyping X) (concExtra X)).letterSort ((plusTD X (routeTyping X) (concExtra X)).lo y) := by
    intro y
    rw [(plusTD X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K) y]
    exact plusTDatum_sort_dual X (routeTyping X) (concExtra X) _
  exact @printsLegs_pvClosed _ (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r
    (plusTDatum X (routeTyping X) (concExtra X)) (concPrincipal X) _ _ _ (concTL X) _ _ _ _ (concHτ X)
    (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (concTl X) (concReaders X)
    (readerCount_le_textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))
    (plusTD X (routeTyping X) (concExtra X)).lo (routeUntyped X (routeTyping X))
    (plusUntyped_readerCountT X (routeTyping X) (concExtra X))
    (fun a => ⟨0, plusRD_readerCount_pos X (routeTyping X) (concExtra X) a⟩) (fun _ _ => 1) [] dflt htr hcov hn0 htyp
    hpass (plusLifts_mate X (routeTyping X) (concExtra X)) (fun l y => plusLifts_dual X (routeTyping X) (concExtra X) l y)
    (plusTDatum_sort_dual X (routeTyping X) (concExtra X)) hspec
    (fun y => plusWord_hmate X (routeTyping X) (concExtra X) y)
    (fun y l => plusWord_hdual X (routeTyping X) (concExtra X) y l)
    (plusRD_readerCount_pos X (routeTyping X) (concExtra X)) hsd
    (fun y l => plusWord_hlo X (routeTyping X) (concExtra X) y l) a₀
    (List.range (CExpr.varKinds (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r)).length)
    List.pairwise_lt_range List.length_range hwalk

end Concrete

end SymPlGH.Paper.Section14Record
