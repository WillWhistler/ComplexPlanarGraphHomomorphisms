module

public import SymPlGH.Paper.Section14MovingNamesRecordWords
public import SymPlGH.Paper.Section14MovingNamesExpansion
public import SymPlGH.Paper.Section14DecorationsConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTableT
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTable
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Paper.Section14RecordPlusDatumFacts

/-!
# Lemma 14.54 (ML3), "in particular", at the records of the run of Lemma 14.23 (Section 14.10)

At a closed record `r` of the run, the expansion `D⁺` closes, its tables are the crossings and transports
`Y a → a' Y` with `σ a = σ a' = 1` (`concTablesPass`), and its leaves other than the occurrences are untwisted
(`concLeafU`). So the values of Lemma 14.47 at `r` are words in the leaves of the root (`lemma_14_54_words`): the list
of every band (the list of a disc), the bijection `a_o` of every occurrence, the bijections `b₁`, `b₂`, `b` of the
slots and the bijection of every labelled leaf of the program. Every such word is, at the points of `Inv`, a free
word of the lists of the layout, and its labels at a start or a fixed slot commute with `φ` (`pairWord_ML3`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MovingNames

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-- **The leaves of an expression with an expansion have expansions.** -/
theorem leaf_expands {n : ℕ} {S : CouponSignature n} (Xc : CompressedExpansion S) (ws : WordProgram) :
    ∀ (c : CExpr S) (o : ℕ), (CExpr.expandVars Xc ws c).isSome → ∀ e ∈ leavesFrom c o,
      (CExpr.expandVars Xc ws e.2).isSome
  | .comp f g, o, h, e, he => by
      obtain ⟨⟨E, ps⟩, h'⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨Ef, pf, Eg, pg, hf, hg, -⟩ := EvenProg.expandVars_comp_some h'
      rcases List.mem_append.mp he with he | he
      · exact leaf_expands Xc ws f _ (by rw [hf]; rfl) e he
      · exact leaf_expands Xc ws g _ (by rw [hg]; rfl) e he
  | .tensor f g, o, h, e, he => by
      obtain ⟨⟨E, ps⟩, h'⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨Ef, pf, Eg, pg, hf, hg⟩ := EvenProg.expandVars_tensor_some h'
      rcases List.mem_append.mp he with he | he
      · exact leaf_expands Xc ws f _ (by rw [hf]; rfl) e he
      · exact leaf_expands Xc ws g _ (by rw [hg]; rfl) e he
  | .table _ _ _, _, h, e, he | .identity _, _, h, e, he | .cup _, _, h, e, he | .cap _, _, h, e, he
  | .occ _, _, h, e, he | .read _, _, h, e, he | .select _, _, h, e, he => by
      simp only [leavesFrom, List.mem_singleton] at he; subst he; exact h

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

/-- A bank current has permutation one. -/
theorem plusSigma_bank {n : ℕ} (hn : n ∈ (routeLetters X).bankLetterList) :
    (𝐓𝐋𝐔).σ (plusLo X (routeTyping X) (concExtra X) (n, false)) = 1 := by
  rw [routeLifted_σ_lo_canon (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X)),
    canonLetter_of_mem X (routeTyping X) (y := (n, false))
      (routeNames_old X (routeTyping X) _ (routeBankLetter_old X (routeTyping X) hn))]
  exact (routeLetters X).tablePerm_bankLetter X.fixed X.finite hn

/-- **The tables of the expansion of a record whose text expands are crossings `Y a → a' Y` of a word with letters of
permutation one**: a read crossing `Y c → c Y` of the forward colour of a side, or a transport `Y N → N' Y` of a bank
current. -/
theorem concTablesPass (r : Record)
    (hE : (CExpr.expandVars (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r)).isSome) :
    TablesPass (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) := by
  intro o l s t hl
  have hx := leaf_expands _ _ _ 0 hE _ hl
  obtain ⟨⟨E', ps'⟩, hx'⟩ := Option.isSome_iff_exists.mp hx
  simp only [CExpr.expandVars, Option.map_eq_some_iff] at hx'
  obtain ⟨e', he', -⟩ := hx'
  obtain ⟨-, hc | ⟨-, ht⟩⟩ := plusTableT_cases X (routeTyping X) (concExtra X) he'
  · obtain ⟨sc, Y, hu, hv, -⟩ := crossTable_shape X (routeTyping X) (concExtra X) hc
    exact ⟨Y, _, _, hu, hv, plusSigma_colour X (routeTyping X) (concExtra X) sc false,
      plusSigma_colour X (routeTyping X) (concExtra X) sc false⟩
  · obtain ⟨Y, N, hu, hv, hg, -⟩ := transportTableAt_guard _ _ _ _ _ _ _ ht
    have hN : N ∈ (routeLetters X).bankLetterList := by
      have h0 := RouteKeyData.isCurrent_of_transportRail (hg.2 Y [] (List.append_nil Y).symm)
      rw [routeKeyData_isCurrent] at h0
      exact of_decide_eq_true h0
    exact ⟨Y, _, _, hu, hv, plusSigma_bank X hN, plusSigma_bank X (routeTrW_bank X Y hN)⟩

/-- **The leaves of the expansion other than the occurrences have equal input and output permutations.** -/
theorem concLeafU (ws : WordProgram) :
    ∀ c : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature u v} {ps : List ℕ},
        CExpr.expandVars (plusDataKit X (routeBlocks X) (routeBanks X)).X ws c = some (E, ps) →
          wordPerm (concTL X).σ E.1 = wordPerm (concTL X).σ E.2.1 :=
  wordPerm_leaf_eq (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X ws
    (fun l u v e' he => plusTableT_untwistedT X (routeTyping X) (concExtra X) l u v e' he)
    (plusWord_hmate X (routeTyping X) (concExtra X))

/-- **Lemma 14.54 (ML3), "in particular", the values of Lemma 14.47**: at every closed record of the run of Lemma
14.23, the list of every band of `D⁺` (the list of a disc), the bijection `a_o` of every occurrence, the bijections
`b₁`, `b₂`, `b` of the slots and the bijection of every labelled leaf of the program (moving the label at the start of
its run) are, as functions of the text tuple, the values at the leaves of the root of fixed words, products of the
lists of the leaves and of their inverses in an order that does not depend on the labels. -/
theorem lemma_14_54_words (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    (∀ i, i < (compPairs (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0).length → ∀ k,
      PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        (fun y => bandPair (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          (inProgram := inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
          (outP := outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
          (X := (plusDataKit X (routeBlocks X) (routeBanks X)).X) (ws := Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
          (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) y i k)) ∧
    (∀ Y s o, PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
      (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
      (fun y => (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).aOcc
        (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y s o)) ∧
    (∀ Y c ch, PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
      (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
      (fun y => (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).bSlot
        (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y c ch)) ∧
    (∀ Y, (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).progNode Y = .leaf →
      Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y →
      PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        (fun y => (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).wLeaf
          (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y)) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  obtain ⟨-, hR, hLW⟩ := plusRunInvW_closed hcl hplus.runs
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have hcov := hplus.covered
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  obtain ⟨E, ps, hE⟩ := Record.plusWith_closes (concreteCat X)
    (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) r hl hold hinv.typed
    hcov hlt ⟨hs, ht⟩
  have hE' : ∃ (E' : Σ u v, OExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature u v) (ps' : List ℕ),
      CExpr.expandVars (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) = some (E', ps') := ⟨_, ps, hE⟩
  have hpassT := concTablesPass X (Cp := Cp) r (Option.isSome_iff_exists.mpr ⟨_, hE⟩)
  have hleafU := concLeafU X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
  have hspec : ∀ X' C', X' < (concreteCat X).n0 r.program →
      0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r X' →
      Record.chainOfF (concreteCat X) (recordKit X Cp.tagPeriod) r X' = some C' →
      Record.ChainSpec (concreteCat X) (recordKit X Cp.tagPeriod) r X' C' :=
    fun X' C' hX hL => (Record.chainOfF_spec htr hcov hcl hplus.runs hflat hX hL).1 C'
  refine ⟨fun i hi k => ?_, fun Y s o => recordWords_aOcc htr hcov hpassT hleafU hE' hspec Y s o,
    fun Y c ch => recordWords_bSlot htr hcov hpassT hleafU hE' hspec Y c ch,
    fun Y hY hlab => recordWords_wLeaf htr hcov hpassT hleafU hE' hspec Y (fun hd => ?_)⟩
  · obtain ⟨V, hV⟩ := bandPair_rec_word hleafU hE' hi k true
    exact ⟨V, fun y => by have := hV y; simp only [ite_true] at this; exact this⟩
  · obtain ⟨hY', -, C', hC⟩ := descOf_rd_ne_nil hd
    have haux := Record.startFound_of hinj htr hl hold hinv.typed hcov hlt ⟨hs, ht⟩
      (plusRunInvW_closed hcl hplus.runs).1 hcl hplus.runs hflat hY' hlab hC
    obtain ⟨x₀, -, -, h2⟩ := Record.startSteps_spec hinj htr hl hold hinv.typed hcov hlt ⟨hs, ht⟩ hLW
      (legWiresC_closed hcl hplus.runs) hR hcl hplus.runs hflat hf ha hY' (isLetterNode_of_leaf hY) hC haux
    exact ⟨x₀, _, h2⟩

end SymPlGH.Paper.MovingNames
