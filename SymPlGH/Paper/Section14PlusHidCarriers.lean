module

public import SymPlGH.Paper.Section14PlusHidValue
public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchSeeds

/-!
# The carriers of the turn coordinates, leaf by leaf (Lemma 14.55 (b))

At an expression with an expansion over the letters of `D⁺`, the turn coordinates are numbered leaf by leaf, and every
leaf carries each of its coordinates by one letter: a read cup the letters of its target, a read cap the letters of
its source, a table the first letter of its target (`hidCarriers`, `turnLetters_carriers`). So the carrier of the turn
coordinate of index `m` is the entry `m` of the list of the carriers (`plusHidCarrier_eq`), and there is one exactly
below the number of the turn coordinates (`plusHidCarrier_isSome_iff`). The list is read off the tokens of the
expression, leaf by leaf (`leafCarT`, `hidCarriers_info`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CoreProg (wordLens)

/-! ## Lists -/

section Lists

variable {α : Type}

theorem map_fst_find?_mapIdx (m : ℕ) : ∀ (l : List α) (b : ℕ),
    ((l.mapIdx fun k x => (x, b + k)).find? fun e => e.2 == m).map Prod.fst = if b ≤ m then l[m - b]? else none
  | [], b => by simp
  | x :: l, b => by
      rw [List.mapIdx_cons, List.find?_cons]
      have ih := map_fst_find?_mapIdx m l (b + 1)
      have e : (l.mapIdx fun k x => (x, b + (k + 1))) = l.mapIdx fun k x => (x, b + 1 + k) := by
        congr 1; funext k x; congr 1; omega
      rw [e]
      by_cases hb : b = m
      · subst hb; simp
      · have h1 : ((x, b + 0).2 == m) = false := by simp; omega
        rw [h1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        by_cases hbm : b < m
        · rw [if_pos (by omega), if_pos (by omega)]
          obtain ⟨k, rfl⟩ : ∃ k, m = b + 1 + k := ⟨m - b - 1, by omega⟩
          rw [show b + 1 + k - b = k + 1 by omega, show b + 1 + k - (b + 1) = k by omega, List.getElem?_cons_succ]
        · rw [if_neg (by omega), if_neg (by omega)]

theorem hid_map_range_getD (l : List α) (d : α) : (List.range l.length).map (fun k => l.getD k d) = l := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

end Lists

/-! ## The carriers at the expansion -/

section Plus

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
/-- **The carriers of the turn coordinates of an expression**, leaf by leaf, each leaf in the order of its
coordinates. -/
def hidCarriers (ws : WordProgram) : CExpr (plusRD X R ex).signature → ℕ → List (ℕ × ℕ)
  | .comp f g, o => hidCarriers ws f o ++ hidCarriers ws g (o + leafCount f)
  | .tensor f g, o => hidCarriers ws f o ++ hidCarriers ws g (o + leafCount f)
  | e, o => (turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns e 0 o).map Prod.fst

variable {ws : WordProgram}

/-- **The letters carrying the turn coordinates are the carriers, numbered in order**, and there are as many as turn
coordinates, at an expression with an expansion. -/
theorem turnLetters_carriers : ∀ (c : CExpr (plusRD X R ex).signature) (tb o : ℕ)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (plusX X R ex) ws c = some (E, ps) →
    turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c tb o =
        (hidCarriers X R ex ws c o).mapIdx (fun k x => (x, tb + k)) ∧
      (hidCarriers X R ex ws c o).length = nTurns (plusX X R ex) ws (𝐜𝐮) c
  | .comp f g, tb, o, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      obtain ⟨h1, h2⟩ := turnLetters_carriers f tb o hf
      obtain ⟨h3, h4⟩ := turnLetters_carriers g (tb + nTurns (plusX X R ex) ws (𝐜𝐮) f) (o + leafCount f) hg
      refine ⟨?_, ?_⟩
      · simp only [turnLetters, hidCarriers, List.mapIdx_append, h1, h3, h2]
        congr 1
        congr 1; funext k x; congr 1; omega
      · unfold nTurns at h2 h4 ⊢
        simp only [hidCarriers, wordCoords, List.length_append, List.length_map, h2, h4]
  | .tensor f g, tb, o, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      obtain ⟨h1, h2⟩ := turnLetters_carriers f tb o hf
      obtain ⟨h3, h4⟩ := turnLetters_carriers g (tb + nTurns (plusX X R ex) ws (𝐜𝐮) f) (o + leafCount f) hg
      refine ⟨?_, ?_⟩
      · simp only [turnLetters, hidCarriers, List.mapIdx_append, h1, h3, h2]
        congr 1
        congr 1; funext k x; congr 1; omega
      · unfold nTurns at h2 h4 ⊢
        simp only [hidCarriers, wordCoords, List.length_append, List.length_map, h2, h4]
  | .cup q, tb, o, _, _, _ => by
      refine ⟨List.ext_getElem (by simp [hidCarriers, turnLetters]) fun k h1 h2 => ?_, ?_⟩
      · simp [hidCarriers, turnLetters]
      · unfold nTurns
        simp [hidCarriers, turnLetters, runTgt, lettersAt, wordCoords, turnCoords, length_readsSlots,
          length_dualWord]
  | .cap q, tb, o, _, _, _ => by
      have hn : nTurns (plusX X R ex) ws (𝐜𝐮) (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length := by
        simp only [nTurns, wordCoords, turnCoords]
        exact readSlots_wordCapAt_length _ _ _ _ (by cases (portWordAt ws q) <;> simp [railWord])
      refine ⟨List.ext_getElem (by simp [hidCarriers, turnLetters]) fun k h1 h2 => ?_, ?_⟩
      · simp [hidCarriers, turnLetters]
      · rw [hn]
        simp [hidCarriers, turnLetters, runSrc, lettersAt]
  | .table l s t, tb, o, _, _, h => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      have hn := plus_nTurns_table X R ex ws (𝐜𝐮) he
      refine ⟨?_, ?_⟩
      · simp [hidCarriers, turnLetters, plusTabTurns]
      · rw [hn]; simp [hidCarriers, turnLetters, plusTabTurns]
  | .identity _, _, _, _, _, _ => ⟨by simp [hidCarriers, turnLetters], by simp [hidCarriers, turnLetters]; rfl⟩
  | .occ _, _, _, _, _, _ => ⟨by simp [hidCarriers, turnLetters], by simp [hidCarriers, turnLetters]; rfl⟩
  | .read _, _, _, _, _, _ => ⟨by simp [hidCarriers, turnLetters], by simp [hidCarriers, turnLetters]; rfl⟩
  | .select _, _, _, _, _, _ => ⟨by simp [hidCarriers, turnLetters], by simp [hidCarriers, turnLetters]; rfl⟩

variable {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}

/-- **The carrier of the turn coordinate of index `m` is the entry `m` of the carriers.** -/
theorem plusHidCarrier_eq (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (m : ℕ) :
    plusHidCarrier ws c m = (hidCarriers X R ex ws c 0)[m]? := by
  unfold plusHidCarrier
  rw [(turnLetters_carriers c 0 0 hE).1, map_fst_find?_mapIdx, if_pos (Nat.zero_le _), Nat.sub_zero]

/-- **There is a carrier exactly below the number of the turn coordinates.** -/
theorem plusHidCarrier_isSome_iff (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (m : ℕ) :
    (plusHidCarrier ws c m).isSome ↔ m < nTurns (plusX X R ex) ws (𝐜𝐮) c := by
  rw [plusHidCarrier_eq hE, ← (turnLetters_carriers c 0 0 hE).2, isSome_getElem?]

/-! ## The carriers from the tokens -/

theorem hidCarriers_leaves : ∀ (c : CExpr (plusRD X R ex).signature) (o : ℕ),
    hidCarriers X R ex ws c o = (leavesFrom c o).flatMap fun e => hidCarriers X R ex ws e.2 e.1
  | .comp f g, o | .tensor f g, o => by
      simp only [hidCarriers, leavesFrom, List.flatMap_append, hidCarriers_leaves f, hidCarriers_leaves g]
  | .occ _, o | .read _, o | .select _, o | .table _ _ _, o | .identity _, o | .cup _, o | .cap _, o => by
      simp [leavesFrom]

end Plus

/-- **The carriers of a leaf, from its token**: a cup the letters of its target, a cap the letters of its source, a
table the first letter of its target. -/
def leafCarT (lens : List ℕ) (q : LInfo) : List (ℕ × ℕ) :=
  if q.2.1.1 = 4 then
    (List.range (lens.getD q.2.1.2.2.1.1 0)).map (fun i => (q.1, i)) ++
      ((List.range (lens.getD q.2.1.2.2.1.1 0)).map (fun i => (q.1, i))).reverse
  else if q.2.1.1 = 5 then
    ((List.range (lens.getD q.2.1.2.2.1.1 0)).map (fun i => (q.1, i))).reverse ++
      (List.range (lens.getD q.2.1.2.2.1.1 0)).map (fun i => (q.1, i))
  else if q.2.1.1 = 2 then [(q.1, lens.getD q.2.1.2.2.1.1 0)]
  else []

section PlusTok

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey} {ws : WordProgram}

theorem map_fst_turnLetters_range (l : List ((ℕ × ℕ) × Bool)) :
    ((List.range l.length).map fun k => ((l.getD k letDflt).1, 0 + k)).map Prod.fst = l.map Prod.fst := by
  have := congrArg (List.map Prod.fst) (hid_map_range_getD l letDflt)
  rw [List.map_map] at this
  rw [List.map_map]
  simpa [Function.comp_def] using this

/-- **The carriers of a leaf from its token.** -/
theorem hidCarriers_tok (o vb nv : ℕ) (d : CExpr (plusRD X R ex).signature) (h1 : ∀ f g, d ≠ .comp f g)
    (h2 : ∀ f g, d ≠ .tensor f g) : hidCarriers X R ex ws d o = leafCarT (wordLens ws) (o, nodeTok d, vb, nv) := by
  cases d with
  | comp f g => exact absurd rfl (h1 f g)
  | tensor f g => exact absurd rfl (h2 f g)
  | cup w =>
      simp only [hidCarriers, turnLetters, map_fst_turnLetters_range]
      simp [leafCarT, nodeTok, CExpr.tokens, runTgt, lettersAt, Function.comp_def]
      simp only [length_portWordAt_lens, List.getD_eq_getElem?_getD]
  | cap w =>
      simp only [hidCarriers, turnLetters, map_fst_turnLetters_range]
      simp [leafCarT, nodeTok, CExpr.tokens, runSrc, lettersAt, Function.comp_def]
      simp only [length_portWordAt_lens, List.getD_eq_getElem?_getD]
  | table l s t =>
      simp [hidCarriers, turnLetters, plusTabTurns, leafCarT, nodeTok, CExpr.tokens]
      simp only [length_portWordAt_lens, List.getD_eq_getElem?_getD]
  | identity w => simp [hidCarriers, turnLetters, leafCarT, nodeTok, CExpr.tokens]
  | occ k => simp [hidCarriers, turnLetters, leafCarT, nodeTok, CExpr.tokens]
  | read a => simp [hidCarriers, turnLetters, leafCarT, nodeTok, CExpr.tokens]
  | select ls => simp [hidCarriers, turnLetters, leafCarT, nodeTok, CExpr.tokens]

/-- **The carriers of an expression from its leaves with their tokens.** -/
theorem hidCarriers_info (c : CExpr (plusRD X R ex).signature) :
    (searchLeaves c.tokens).flatMap (leafCarT (wordLens ws)) = hidCarriers X R ex ws c 0 := by
  rw [hidCarriers_leaves, leafInfo_eq, List.flatMap_map]
  apply List.flatMap_congr
  intro e he
  obtain ⟨n1, n2⟩ := leaf_not_comp c 0 e he
  exact (hidCarriers_tok _ _ _ _ n1 n2).symm

end PlusTok

end SymPlGH.Paper.Section14Record
