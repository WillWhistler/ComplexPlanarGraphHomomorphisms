module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTabOrig
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsWords

/-!
# The origins of the tables of the private expression at the kit (Section 14.10; Lemma 14.37)

The origins of the tables of the private expression (`privIslandTabOrig`) are read off the letters they pass and the
turn slots they carry: a transport its new current at its slot and its travelling letters from the source, a strip the
far letters of its target and their duals at their slots, a leaf every letter of its target from the letter after it in
its source, the other entries of the island cores no origin. Every entry of the table of the island data of `D⁺` is
untwisted (`plusIslandTableI_untwistedAll`), so a table outputs the letters of its target; and where the tables of an
expression pass their letters and carry their turn slots (`TablesPassL`), they have their values at these origins
(`privTablesValL_kit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

/-- **Every entry of the table of the island data of `D⁺` is untwisted** at the lifts of `D⁺`: the transports as
entries of `D⁺`, the others as island entries. -/
theorem plusIslandTableI_untwistedAll : ∀ (l : ℕ) (u v : Word)
    (e : OExpr (plusRD X (𝐑) (𝐱)).signature (u.map (plusLo X (𝐑) (𝐱))) (v.map (plusLo X (𝐑) (𝐱)))),
    plusIslandTableI X B V l u v = some e → Expr.Untwisted (𝐓𝐋𝐔).σ e := by
  intro l u v e he
  by_cases hl : l = plusTrLabel X (𝐑)
  · subst hl
    have he' : plusTableT X (𝐑) (𝐱) (plusTrLabel X (𝐑)) u v = some e := by
      rw [← plusEvalTableT_tr X (𝐑) (𝐱) (kitIslandTableI X B V) u v]; exact he
    exact plusTableT_untwistedT X (𝐑) (𝐱) _ u v e he'
  · exact plusIslandI_untwisted X B V l u v e hl he

/-- **The origins of the tables of the private expression** at the kit: read off the letters they pass and the turn
slots they carry. -/
def privIslandTabOrig (rail : Letter → Bool) (ws : WordProgram) : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc :=
  origOfPass (𝐗) ws (𝐜𝐮) (privPasses X (𝐑) (coreLeafL (𝐤)) ws)
    (privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws)

variable {X B V}

/-- **The tables of an expression of the private expression at the kit have their values at their origins**
(`TablesValL`), where they pass their letters and carry their turn slots (`TablesPassL`). -/
theorem privTablesValL_kit (rail : Letter → Bool) (ws : WordProgram) {d : ℕ} (c : CExpr (plusRD X (𝐑) (𝐱)).signature)
    {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws c = some (E, ps))
    (hP : TablesPassL (𝐗) ws (𝐜𝐮)
      (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d := d))
      (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws) (privPasses X (𝐑) (coreLeafL (𝐤)) ws)
      (privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws) c) :
    TablesValL (𝐗) ws (𝐜𝐮)
      (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d := d))
      (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws) (privIslandTabOrig X B V rail ws) (fun _ _ _ => []) c :=
  tablesValL_of_tablesPassL (𝐗) ws (𝐜𝐮) _ _ _ _
    (fun l s t ρ τ σ ⟨e, he⟩ hσ _ hC => privTabF_letters (coreLeafL (𝐤)) (coreStripL (𝐤)) ws he
      (plusIslandTableI_untwistedAll X B V l _ _ e he) ρ τ σ hσ hC) c hE hP

end Kit

end SymPlGH.Paper.Section14Record
