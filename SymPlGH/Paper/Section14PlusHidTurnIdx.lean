module

public import SymPlGH.Paper.Section14PlusHidTau
public import SymPlGH.Paper.Section14PlusHidCarriers

/-!
# The turn index carried by a letter (Lemma 14.55 (b))

The turn index of a closed expression carried by a letter, where the letter carries one (`plusTurnIdxAt`): the first
index among the carriers of the turn coordinates (`hidCarriers`). Every letter of the target of a cup leaf carries one
(`plusTurnIdxAt_cup`), and the letter carries the turn coordinate of that index (`plusTurnIdxAt_spec`), the first at its
place.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CoreProg (wordLens)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

variable (X R ex) in
/-- **The turn index carried by a letter**: the first index of the letter among the carriers of the turn coordinates,
where it is one. -/
def plusTurnIdxAt (ws : WordProgram) (c : CExpr (plusRD X R ex).signature) (x₁ : ℕ × ℕ) : Option ℕ :=
  if x₁ ∈ hidCarriers X R ex ws c 0 then some ((hidCarriers X R ex ws c 0).idxOf x₁) else none

variable {ws : WordProgram}

/-- **Every letter of the target of a cup leaf is a carrier.** -/
theorem mem_hidCarriers_cup {c : CExpr (plusRD X R ex).signature} {o : ℕ} {qa : ℕ × Bool}
    (hl : (o, CExpr.cup qa) ∈ leavesFrom c 0) {i : ℕ} (hi : i < (portWordAt ws qa).length) :
    (o, i) ∈ hidCarriers X R ex ws c 0 := by
  rw [hidCarriers_leaves]
  refine List.mem_flatMap.mpr ⟨(o, CExpr.cup qa), hl, ?_⟩
  rw [hidCarriers_tok o 0 0 (CExpr.cup qa) (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
  rw [length_portWordAt_lens, List.getD_eq_getElem?_getD] at hi
  simp [leafCarT, nodeTok, CExpr.tokens]
  exact hi

/-- **Every letter of the source of a cap leaf is a carrier.** -/
theorem mem_hidCarriers_cap {c : CExpr (plusRD X R ex).signature} {o : ℕ} {qa : ℕ × Bool}
    (hl : (o, CExpr.cap qa) ∈ leavesFrom c 0) {i : ℕ} (hi : i < (portWordAt ws qa).length) :
    (o, i) ∈ hidCarriers X R ex ws c 0 := by
  rw [hidCarriers_leaves]
  refine List.mem_flatMap.mpr ⟨(o, CExpr.cap qa), hl, ?_⟩
  rw [hidCarriers_tok o 0 0 (CExpr.cap qa) (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
  rw [length_portWordAt_lens, List.getD_eq_getElem?_getD] at hi
  simp [leafCarT, nodeTok, CExpr.tokens]
  exact hi

variable {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}

/-- **A carrier carries a turn index.** -/
theorem plusTurnIdxAt_of_mem {x₁ : ℕ × ℕ} (hx : x₁ ∈ hidCarriers X R ex ws c 0) :
    (plusTurnIdxAt X R ex ws c x₁).isSome := by
  unfold plusTurnIdxAt
  rw [ite_eq_left hx]
  rfl

/-- **The letter carries the turn coordinate of its index**, below the number of the turn coordinates. -/
theorem plusTurnIdxAt_spec (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) {x₁ : ℕ × ℕ}
    {m : ℕ} (h : plusTurnIdxAt X R ex ws c x₁ = some m) :
    (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 ∧
      m < nTurns (plusX X R ex) ws (𝐜𝐮) c ∧ (hidCarriers X R ex ws c 0)[m]? = some x₁ := by
  unfold plusTurnIdxAt at h
  split_ifs at h with hx
  cases h
  obtain ⟨h1, h2⟩ := turnLetters_carriers c 0 0 hE
  have hm : (hidCarriers X R ex ws c 0).idxOf x₁ < (hidCarriers X R ex ws c 0).length :=
    List.idxOf_lt_length_iff.mpr hx
  have hg : (hidCarriers X R ex ws c 0)[(hidCarriers X R ex ws c 0).idxOf x₁]? = some x₁ := by
    rw [List.getElem?_eq_getElem hm, List.getElem_idxOf]
  refine ⟨?_, h2 ▸ hm, hg⟩
  rw [h1]
  refine List.mem_iff_getElem?.mpr ⟨(hidCarriers X R ex ws c 0).idxOf x₁, ?_⟩
  rw [List.getElem?_mapIdx, hg]
  simp

/-- **Every letter of the target of a cup leaf carries a turn index.** -/
theorem plusTurnIdxAt_cup {o : ℕ} {qa : ℕ × Bool} (hl : (o, CExpr.cup qa) ∈ leavesFrom c 0) {i : ℕ}
    (hi : i < (portWordAt ws qa).length) : (plusTurnIdxAt X R ex ws c (o, i)).isSome := by
  unfold plusTurnIdxAt
  rw [ite_eq_left (mem_hidCarriers_cup hl hi)]
  rfl

end SymPlGH.Paper.Section14Record
