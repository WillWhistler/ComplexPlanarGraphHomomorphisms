module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareDegree

/-!
# The chains from a reader of a local tensor carry one move (Section 14.10, Lemma 14.47; Lemma 14.37)

In the private expression at the kit, a letter of the target of a selection that is no free selection (the reader layer
of a local tensor) has one port and no dart inside its leaf: no crossing, no reader step and no share step stands at
a selection, and a reader step stands only at a free singleton selection. So it has at most one dart to other letters
(`privBase_sel`), and two chains from a letter reached from it to one letter carry one move
(`privChainTransportS_eq_sel`), as from a letter of an occurrence (`privChainTransportS_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {B : KitBlocks X} {V : KitBanks B}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐭𝐭" => privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐩𝐬" => privPasses X (𝐑) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐨𝐤" => chainDartOK (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c

variable {rail : Letter → Bool} {ws : WordProgram}
variable (hrail : ∀ a, rail a = true → plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) a) = true)
  (c : CExpr (plusRD X (𝐑) (𝐱)).signature) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
  (hE : CExpr.expandVars (𝐗) ws c = some (E, ps))

include hrail hE in
/-- **A letter of a reader layer of a local tensor of the private expression at the kit has at most one dart to
other letters**, up to darts with the same ends and moves (the hypothesis `hbase` of `chainTransportS_eq`). -/
theorem privBase_sel {e : ℕ × ℕ} {ls : List (Fin (plusRD X (𝐑) (𝐱)).letters)}
    (he : (e.1, CExpr.select ls) ∈ leavesFrom c 0)
    (hnf : ∀ a, (e.1, CExpr.select [a]) ∉ freeSelects c 0) {Hh : Type} [Group Hh]
    {Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh} {dd : ℕ}
    {code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd} {act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms →
      (plusTDatum X (𝐑) (𝐱)).Perms} {inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh} {ρ : Hh}
    {y : List (Fin dd)} :
    ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (chainDartW Tt code act inProgram outP (𝐗) ws ρ c y) d₁ d₂ := by
  refine dart_degree_one (fun dt h b hv ht => ?_) ?_
  · rcases chainDartKind_of_band b with kk | kk | kk
    · obtain ⟨l, s, t, hm, -⟩ := kind1_leaf c hE h kk
      rw [hv] at hm
      cases leaf_unique hm he
    · obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, _ | _⟩, z⟩ := dt <;> simp [chainDartKind] at kk
      · obtain ⟨⟨a, ha⟩, rfl, rfl⟩ := h
        have ho : e.1 = o := by rw [← hv]
        rw [ho] at he hnf
        rcases ha with ha | ha
        · cases leaf_unique ha he
        · exact hnf a ha
      · obtain ⟨⟨a, ha⟩, rfl, rfl⟩ := h
        have ho : e.1 = o := by rw [← hv]
        rw [ho] at he hnf
        rcases ha with ha | ha
        · cases leaf_unique ha he
        · exact hnf a ha
    · obtain ⟨l, s, t, p, p', hm, -⟩ := kind3_leaf hrail c hE h kk (by rw [hv]; exact ht)
      rw [hv] at hm
      cases leaf_unique hm he
  · rw [count_portList_leaf c 0 he e rfl]
    exact count_leafPorts_le_one (Or.inr (Or.inr (Or.inl ⟨ls, rfl⟩))) _ e

include hrail hE in
/-- **Chains with share steps of the private expression at the kit from a reader of a local tensor carry one move**
(Lemma 14.47): two chains with share steps from a letter reached from a letter of the target of a selection that
is no free selection to a letter `z` have the same move. -/
theorem privChainTransportS_eq_sel {e : ℕ × ℕ} {ls : List (Fin (plusRD X (𝐑) (𝐱)).letters)}
    (he : (e.1, CExpr.select ls) ∈ leavesFrom c 0)
    (hnf : ∀ a, (e.1, CExpr.select [a]) ∉ freeSelects c 0) {Hh : Type} [Group Hh]
    (Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh) {dd : ℕ}
    (code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd) (act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms →
      (plusTDatum X (𝐑) (𝐱)).Perms) (inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh) (ρ : Hh)
    (y : List (Fin dd)) {x z : ℕ × ℕ} {s₀ : List (Option FlowStep × Bool)}
    (hx : LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c e s₀ x) {s s' : List (Option FlowStep × Bool)}
    (hs : LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c x s z)
    (hs' : LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c x s' z) :
    chainTransportS Tt code act inProgram outP (𝐗) ws ρ c y s = chainTransportS Tt code act inProgram outP (𝐗) ws ρ c y s' :=
  chainTransportS_eq (fun o l s t j hm hj hp => (privCross_kit rail ws c hE o l s t j hm hj hp).1) e
    (fun v _ _ => privDegree_kit hrail c hE v) (privBase_sel hrail c hE he hnf) hx hs hs'

end SymPlGH.Paper.Section14Record
