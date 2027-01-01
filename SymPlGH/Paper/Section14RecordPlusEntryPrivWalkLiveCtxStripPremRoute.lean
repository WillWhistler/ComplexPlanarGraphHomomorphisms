module

public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsKit

/-!
# The record facts of the strip coordinates at the records of the run (Section 14.10, Lemma 14.47;
Lemmas 14.37, 14.47)

At every closed record of the run of Lemma 14.23, at the matrix of the datum, the crossing steps of the occurrences
of a flattened node pass the tables of `D⁺`, the chains of the flattened nodes are the chains of their ribbons
(`route_stripPassSpec`), and every read bend of `D⁺` on a node of the flattened program with letters stands on a
flattened node with a chain and has the names of the node along its ribbon (`route_stripNames`, from
`Record.publicNamesAt`): the record facts used by `kit_stripCoordF`.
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

/-- **The crossing steps and the chains of the flattened nodes at every closed record of the run** (the hypotheses
`hpass` and `hspec` of `kit_stripCoordF`). -/
theorem route_stripPassSpec (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    (∀ {Xn : ℕ}, Xn < (concreteCat X).n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusTagged (concreteCat X) (recordKit X Cp.tagPeriod) r).2 Xn B →
      OccAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusTagged (concreteCat X) (recordKit X Cp.tagPeriod) r).2 Xn B' → ∀ {o : ℕ},
      CrossStep (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusTagged (concreteCat X) (recordKit X Cp.tagPeriod) r).2 Xn o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged (concreteCat X) (recordKit X Cp.tagPeriod) r).2 0 ∧
        ∀ p < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Xn, ∃ j,
          j < (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) t).length ∧
          plusPasses ((concreteCat X).plusProgram r.program) l s t j ∧
          blockLetter (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) Xn B' p =
            (o, (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) s).length + j) ∧
          blockLetter (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) Xn B p =
            (o, tableCont (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) s
              (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) s).length j)) ∧
    ∀ Xn Ch, Xn < (concreteCat X).n0 r.program → 0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r Xn →
      Record.chainOfF (concreteCat X) (recordKit X Cp.tagPeriod) r Xn = some Ch →
      Record.ChainSpec (concreteCat X) (recordKit X Cp.tagPeriod) r Xn Ch := by
  obtain ⟨hcl, -, -, -, -, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have hflatT := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  exact ⟨fun hX _ _ hB hB' _ hs => crossStep_passes (concreteCat X) (recordKit X Cp.tagPeriod) htr r hplus.covered
    hX hB hB' hs, fun Xn Ch hX hL => (Record.chainOfF_spec htr hplus.covered hcl hplus.runs hflatT hX hL).1 Ch⟩

/-- **The names of the read bends of `D⁺` on flattened nodes at every closed record of the run** (the hypothesis
`hbend` of `kit_stripCoordF`, Lemma 14.47 along the ribbons): a cup of `D⁺` with letters on a node that is no literal
letter stands on a flattened node with a chain, whose letters have their names at the values of the chains from the
starts of the ribbons of the letter nodes. -/
theorem route_stripNames (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) :
    ∀ (hh o : ℕ) (qq : ℕ × Bool),
      (hh, o, CExpr.cup qq) ∈ wordNodesFrom (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0 →
      isLitNode ((concreteCat X).plusProgram r.program) qq.1 = false →
      portWordAt ((concreteCat X).plusProgram r.program) qq ≠ [] →
      qq.1 < (concreteCat X).n0 r.program ∧ ∃ Ch, Record.chainOfF (concreteCat X) (recordKit X Cp.tagPeriod) r qq.1 = some Ch ∧
        NamesAt (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
          (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          (plusPasses ((concreteCat X).plusProgram r.program)) y
          (Record.startValR (concreteCat X) (recordKit X Cp.tagPeriod) (concTL X) (concHτ X)
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r y) qq.1 := by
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
  have hlc : ∀ ℓ, ℓ < (concreteCat X).n0 r.program → ∀ c o,
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r).getD ℓ .empty = .letter c o →
      (concreteCat X).isColour (c, o) = false := by
    intro ℓ hℓ c o hg
    rw [tws_getD_flatD hf hℓ] at hg
    have hℓ' : ℓ < (flatD (routeBlocks X).wl r.program).length := by rw [← n0_eq_flatD hf]; exact hℓ
    rw [List.getD_eq_getElem _ _ hℓ'] at hg
    have hm : WordNode.letter c o ∈ flatD (routeBlocks X).wl r.program := hg ▸ List.getElem_mem hℓ'
    obtain ⟨c', o', -, hmem⟩ := flatD_letters (routeBlocks X).wl r.program c o hm
    exact plusCatalogue_wl_isColour X (routeBlocks X) (routeBanks X) (c', o') (c, o) hmem
  have hσ' : ∀ x, (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x)) *
      (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x) = 1 :=
    plusLifts_mate X (routeTyping X) (concExtra X)
  have hdualL' : ∀ (l : Equiv.Perm (ClassVariant D DL DR C)) (x : Letter),
      (concTL X).lo ((concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x) * l)
        ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x)) =
      (plusTDatum X (routeTyping X) (concExtra X)).dual
        ((concTL X).lo l ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x)) :=
    fun l x => plusLifts_dual X (routeTyping X) (concExtra X) l x
  have hds' : ∀ b, (plusTDatum X (routeTyping X) (concExtra X)).letterSort
      ((plusTDatum X (routeTyping X) (concExtra X)).dual b) = (plusTDatum X (routeTyping X) (concExtra X)).letterSort b :=
    plusTDatum_sort_dual X (routeTyping X) (concExtra X)
  have hcov : r.Covered (concreteCat X) (recordKit X Cp.tagPeriod) := hplus.covered
  have hLC : Record.LegWiresC (concreteCat X) (recordKit X Cp.tagPeriod) r := legWiresC_closed hcl hplus.runs
  intro hh o qq hq hlit hne
  have hmem : (o, CExpr.cup qq) ∈ leavesFrom (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 :=
    mem_leaves_of_wordNodes _ 0 0 _ hq
  have hX := Record.bend_lt_n0 htr hcov hflatT.1 (Or.inl hmem) hlit hne
  have hL : 0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r qq.1 := by
    unfold Record.flen
    rcases Nat.eq_zero_or_pos ((Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r).word qq.1).length with h0 | h0
    · exfalso; apply hne; rw [← List.length_eq_zero_iff, length_portWordAt]; exact h0
    · exact h0
  have hocc : OccAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (Record.plusTagged (concreteCat X) (recordKit X Cp.tagPeriod) r).2 qq.1 ⟨o, 0, 0, qq.2⟩ := by
    have hT := Record.bend_tagged htr hcov (Or.inl rfl) hmem
    refine ⟨(o, .cup qq), hT, rfl, (0, qq), ?_, rfl, ?_⟩
    · simp [leafPorts]
    · unfold portOccs
      refine List.mem_map.mpr ⟨(0, false), ?_, ?_⟩
      · simp [subOcc]
      · cases qq.2 <;> simp
  obtain ⟨Ch, hCh⟩ := Option.isSome_iff_exists.mp
    ((Record.chainOfF_spec htr hcov hcl hplus.runs hflatT hX hL).2.mp ⟨_, hocc⟩)
  refine ⟨hX, Ch, hCh, ?_⟩
  haveI : RecordDatum.PrincipalReaders (L := (plusDataKit X (routeBlocks X) (routeBanks X)).L)
      (plusTDatum X (routeTyping X) (concExtra X)) := concPrincipal X
  exact Record.publicNamesAt (RT := plusTDatum X (routeTyping X) (concExtra X)) (Cat := concreteCat X) (wl := (routeBlocks X).wl) (K := recordKit X Cp.tagPeriod)
    (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
    hinj htr hl hold hinv.typed hcov hlt ⟨hs, ht⟩ hLW hLC hR hcl hplus.runs hflatT hf ha htyp hσ' hdualL' hds' hlc y
    qq.1 hX hlit Ch hCh

end Concrete

end SymPlGH.Paper.Section14Record
