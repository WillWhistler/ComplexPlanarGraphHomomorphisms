module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCrossLetters
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveStrips
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoKitReads
public import SymPlGH.Paper.Section14DecorationsDatum
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShare
public import SymPlGH.Paper.Section14RecordPlusEntryValuesLifts

/-!
# The two ends of a share step have one sort (Section 14.10, Lemmas 14.46 and 14.47; Lemma 14.37)

The turn coordinates of an expression are numbered leaf by leaf, each leaf carrying the coordinates below its own
number of turn slots at its letters read unsummed (`TurnsIn`). Then two letters read unsummed carrying one turn
coordinate are one letter, or two letters of the target of one table carrying one of its turn slots
(`turnLetters_share`). In the private expression at the kit the turn coordinates are so numbered
(`privTurnsIn_kit`): a cup and a cap read on a word that is no rail word read all their letters, a cap on a rail word
has summed letters only, and a table carries the slots its entry reads. Two letters of one table carrying one turn
slot are the far letter `i` of a strip `F Q Fᵛ` and its dual, the letter `m - 1 - i` of `Fᵛ`; at every lift the typed
target of the strip is the read gate of the typed far word, so these two typed letters are a far letter and its dual,
of one sort (`privShare_kit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The turn coordinates of an expression numbered leaf by leaf**: every leaf, its turn slots numbered from `tb`,
carries at its letters satisfying `U` coordinates below `tb` plus its number of turn slots. -/
def TurnsIn (U : ℕ × ℕ → Prop) : CExpr R.signature → ℕ → ℕ → Prop
  | .comp f g, tb, o => TurnsIn U f tb o ∧ TurnsIn U g (tb + nTurns X ws letterCup f) (o + leafCount f)
  | .tensor f g, tb, o => TurnsIn U f tb o ∧ TurnsIn U g (tb + nTurns X ws letterCup f) (o + leafCount f)
  | c, tb, o => ∀ x k, (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o → U x → k < tb + nTurns X ws letterCup c

/-- The turn coordinates carried by the letters of an expression are past its first number. -/
theorem le_of_mem_turnLetters : ∀ (c : CExpr R.signature) (tb o : ℕ) (x : ℕ × ℕ) (k : ℕ),
    (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o → tb ≤ k
  | .comp f g, tb, o, x, k, h => by
      rcases List.mem_append.mp h with h | h
      · exact le_of_mem_turnLetters f tb o x k h
      · have := le_of_mem_turnLetters g _ _ x k h
        omega
  | .tensor f g, tb, o, x, k, h => by
      rcases List.mem_append.mp h with h | h
      · exact le_of_mem_turnLetters f tb o x k h
      · have := le_of_mem_turnLetters g _ _ x k h
        omega
  | .cup q, tb, o, x, k, h => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨i, -, -, rfl⟩ := h
      omega
  | .cap q, tb, o, x, k, h => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨i, -, -, rfl⟩ := h
      omega
  | .table l s t, tb, o, x, k, h => by
      simp only [turnLetters, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨p, -, -, rfl⟩ := h
      omega
  | .occ _, _, _, _, _, h | .read _, _, _, _, _, h | .select _, _, _, _, _, h | .identity _, _, _, _, _, h => by
      simp [turnLetters] at h

variable {X ws letterCup tabTurns}

/-- The turn coordinates carried at letters satisfying `U` of an expression numbered leaf by leaf are below its
number. -/
theorem lt_of_turnsIn {U : ℕ × ℕ → Prop} : ∀ (c : CExpr R.signature) (tb o : ℕ),
    TurnsIn X ws letterCup tabTurns U c tb o → ∀ (x : ℕ × ℕ) (k : ℕ),
    (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o → U x → k < tb + nTurns X ws letterCup c
  | .comp f g, tb, o, h, x, k, hm, hu => by
      rw [nTurns_comp X ws letterCup f g]
      rcases List.mem_append.mp hm with hm | hm
      · have := lt_of_turnsIn f tb o h.1 x k hm hu
        omega
      · have := lt_of_turnsIn g _ _ h.2 x k hm hu
        omega
  | .tensor f g, tb, o, h, x, k, hm, hu => by
      rw [nTurns_tensor X ws letterCup f g]
      rcases List.mem_append.mp hm with hm | hm
      · have := lt_of_turnsIn f tb o h.1 x k hm hu
        omega
      · have := lt_of_turnsIn g _ _ h.2 x k hm hu
        omega
  | .cup _, _, _, h, x, k, hm, hu | .cap _, _, _, h, x, k, hm, hu | .table _ _ _, _, _, h, x, k, hm, hu
  | .occ _, _, _, h, x, k, hm, hu | .read _, _, _, h, x, k, hm, hu | .select _, _, _, h, x, k, hm, hu
  | .identity _, _, _, h, x, k, hm, hu => h x k hm hu

/-- **Two letters carrying one turn coordinate are one letter, or two letters of the target of one table carrying
one of its turn slots**, when the coordinates are numbered leaf by leaf and both letters satisfy `U`. -/
theorem turnLetters_share {U : ℕ × ℕ → Prop} : ∀ (c : CExpr R.signature) (tb o : ℕ),
    TurnsIn X ws letterCup tabTurns U c tb o → ∀ (x x' : ℕ × ℕ) (k : ℕ),
    (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o → (x', k) ∈ turnLetters X ws letterCup tabTurns c tb o →
    U x → U x' →
    x = x' ∨ ∃ (o' l : ℕ) (s t : ℕ × Bool) (p p' q : ℕ), (o', CExpr.table l s t) ∈ leavesFrom c o ∧
      (p, q) ∈ tabTurns l s t ∧ (p', q) ∈ tabTurns l s t ∧ x = (o', (portWordAt ws s).length + p) ∧
      x' = (o', (portWordAt ws s).length + p')
  | .comp f g, tb, o, h, x, x', k, h1, h2, hu, hu' => by
      rcases List.mem_append.mp h1 with h1 | h1 <;> rcases List.mem_append.mp h2 with h2 | h2
      · rcases turnLetters_share f tb o h.1 x x' k h1 h2 hu hu' with e | ⟨o', l, s, t, p, p', q, hm, H⟩
        · exact Or.inl e
        · exact Or.inr ⟨o', l, s, t, p, p', q, List.mem_append_left _ hm, H⟩
      · have := lt_of_turnsIn f tb o h.1 x k h1 hu
        have := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x' k h2
        omega
      · have := lt_of_turnsIn f tb o h.1 x' k h2 hu'
        have := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x k h1
        omega
      · rcases turnLetters_share g _ _ h.2 x x' k h1 h2 hu hu' with e | ⟨o', l, s, t, p, p', q, hm, H⟩
        · exact Or.inl e
        · exact Or.inr ⟨o', l, s, t, p, p', q, List.mem_append_right _ hm, H⟩
  | .tensor f g, tb, o, h, x, x', k, h1, h2, hu, hu' => by
      rcases List.mem_append.mp h1 with h1 | h1 <;> rcases List.mem_append.mp h2 with h2 | h2
      · rcases turnLetters_share f tb o h.1 x x' k h1 h2 hu hu' with e | ⟨o', l, s, t, p, p', q, hm, H⟩
        · exact Or.inl e
        · exact Or.inr ⟨o', l, s, t, p, p', q, List.mem_append_left _ hm, H⟩
      · have := lt_of_turnsIn f tb o h.1 x k h1 hu
        have := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x' k h2
        omega
      · have := lt_of_turnsIn f tb o h.1 x' k h2 hu'
        have := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x k h1
        omega
      · rcases turnLetters_share g _ _ h.2 x x' k h1 h2 hu hu' with e | ⟨o', l, s, t, p, p', q, hm, H⟩
        · exact Or.inl e
        · exact Or.inr ⟨o', l, s, t, p, p', q, List.mem_append_right _ hm, H⟩
  | .cup q, tb, o, _, x, x', k, h1, h2, _, _ => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h1 h2
      obtain ⟨i, -, rfl, rfl⟩ := h1
      obtain ⟨i', -, rfl, e⟩ := h2
      obtain rfl : i' = i := by omega
      exact Or.inl rfl
  | .cap q, tb, o, _, x, x', k, h1, h2, _, _ => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h1 h2
      obtain ⟨i, -, rfl, rfl⟩ := h1
      obtain ⟨i', -, rfl, e⟩ := h2
      obtain rfl : i' = i := by omega
      exact Or.inl rfl
  | .table l s t, tb, o, _, x, x', k, h1, h2, _, _ => by
      simp only [turnLetters, List.mem_map, Prod.mk.injEq] at h1 h2
      obtain ⟨⟨p, q⟩, hp, rfl, rfl⟩ := h1
      obtain ⟨⟨p', q'⟩, hp', rfl, e⟩ := h2
      obtain rfl : q' = q := by simp only at e; omega
      exact Or.inr ⟨o, l, s, t, p, p', _, by simp [leavesFrom], hp, hp', rfl, rfl⟩
  | .occ _, _, _, _, _, _, _, h1, _, _, _ | .read _, _, _, _, _, _, _, h1, _, _, _
  | .select _, _, _, _, _, _, _, h1, _, _, _ | .identity _, _, _, _, _, _, _, h1, _, _, _ => by
      simp [turnLetters] at h1

end Generic

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature} {ws : WordProgram}
  {sm : Fin R.letters → Bool}

theorem leafCount_of_leaf {d : CExpr R.signature} (h : (∀ f g, d ≠ .comp f g) ∧ (∀ f g, d ≠ .tensor f g)) :
    leafCount d = 1 := by
  cases d <;> first | rfl | exact absurd rfl (h.1 _ _) | exact absurd rfl (h.2 _ _)

/-- **A letter read unsummed is read unsummed at the leaf of its number.** -/
theorem runLetterU_at {c : CExpr R.signature} {x : ℕ × ℕ} (hx : RunLetterU sm X ws c x) {d : CExpr R.signature}
    (hd : (x.1, d) ∈ leavesFrom c 0) :
    (∃ k, ∃ hk : k < (outLettersC X ws d).length,
        ((runTgt ws d x.1).getD k letDflt).1 = x ∧ sm ((outLettersC X ws d)[k]'hk) = false) ∨
      ∃ k, ∃ hk : k < (inLettersC X ws d).length,
        ((runSrc ws d x.1).getD k letDflt).1 = x ∧ sm ((inLettersC X ws d)[k]'hk) = false := by
  rcases hx with ⟨⟨p, d'⟩, he, k, hk, hxe, hs⟩ | ⟨⟨p, d'⟩, he, k, hk, hxe, hs⟩
  · have hlc := leafCount_of_leaf (not_comp_of_mem_leavesFrom c 0 he)
    have hkl : k < (runTgt ws d' p).length := by rw [length_runTgt_out X]; exact hk
    have hm : (runTgt ws d' p).getD k letDflt ∈ runTgt ws d' p := by
      rw [List.getD_eq_getElem _ _ hkl]; exact List.getElem_mem hkl
    have hr := runTgt_range ws d' p _ hm
    simp only at hxe
    rw [hxe, hlc] at hr
    obtain rfl : x.1 = p := by omega
    obtain rfl := leaf_unique he hd
    exact Or.inl ⟨k, hk, hxe, hs⟩
  · have hlc := leafCount_of_leaf (not_comp_of_mem_leavesFrom c 0 he)
    have hkl : k < (runSrc ws d' p).length := by rw [length_runSrc, ← length_inLettersC X]; exact hk
    have hm : (runSrc ws d' p).getD k letDflt ∈ runSrc ws d' p := by
      rw [List.getD_eq_getElem _ _ hkl]; exact List.getElem_mem hkl
    have hr := runSrc_range ws d' p _ hm
    simp only at hxe
    rw [hxe, hlc] at hr
    obtain rfl : x.1 = p := by omega
    obtain rfl := leaf_unique he hd
    exact Or.inr ⟨k, hk, hxe, hs⟩

/-- **A table among the leaves of an expression with an expansion has an entry.** -/
theorem table_entry_of_leaf : ∀ (c : CExpr R.signature) (o : ℕ) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ {o' l : ℕ} {s t : ℕ × Bool}, (o', CExpr.table l s t) ∈ leavesFrom c o →
      ∃ e, X.table l (portWordAt ws s) (portWordAt ws t) = some e
  | .comp f g, o, _, _, h, _, _, _, _, hm => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      rcases List.mem_append.mp hm with hm | hm
      · exact table_entry_of_leaf f o hf hm
      · exact table_entry_of_leaf g _ hg hm
  | .tensor f g, o, _, _, h, _, _, _, _, hm => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      rcases List.mem_append.mp hm with hm | hm
      · exact table_entry_of_leaf f o hf hm
      · exact table_entry_of_leaf g _ hg hm
  | .table l₀ s₀ t₀, o, _, _, h, _, _, _, _, hm => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hm
      obtain ⟨-, rfl, rfl, rfl⟩ := hm
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      exact ⟨e, he⟩
  | .occ _, _, _, _, _, _, _, _, _, hm | .read _, _, _, _, _, _, _, _, _, hm
  | .select _, _, _, _, _, _, _, _, _, hm | .identity _, _, _, _, _, _, _, _, _, hm
  | .cup _, _, _, _, _, _, _, _, _, hm | .cap _, _, _, _, _, _, _, _, _, hm => by
      simp [leavesFrom] at hm

end Leaves

/-- **Two letters of a table carrying one turn slot of the private expression** are one letter, or the far letter `i`
of a strip and the letter `m - 1 - i` of the dual of its far word, `m` the length of the far word. -/
theorem privTabTurns_pair {trL : ℕ} {stripL leafL : ℕ → Bool} {ws : WordProgram} {l : ℕ} {s t : ℕ × Bool}
    {p p' q : ℕ} (hp : (p, q) ∈ privTabTurns trL stripL leafL ws l s t) (hp' : (p', q) ∈ privTabTurns trL stripL leafL ws l s t)
    (hne : p ≠ p') :
    stripL l = true ∧ ((p < ((portWordAt ws t).length - (portWordAt ws s).length) / 2 ∧
        p' = ((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length +
          (((portWordAt ws t).length - (portWordAt ws s).length) / 2 - 1 - p)) ∨
      (p' < ((portWordAt ws t).length - (portWordAt ws s).length) / 2 ∧
        p = ((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length +
          (((portWordAt ws t).length - (portWordAt ws s).length) / 2 - 1 - p'))) := by
  unfold privTabTurns at hp hp'
  split_ifs at hp hp' with h1 h2 h3
  · simp only [List.mem_singleton, Prod.mk.injEq] at hp hp'
    omega
  · refine ⟨h2, ?_⟩
    simp only [privStripTurns, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at hp hp'
    generalize ((portWordAt ws t).length - (portWordAt ws s).length) / 2 = m at hp hp' ⊢
    rcases hp with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ <;>
    rcases hp' with ⟨j, hj, rfl, e⟩ | ⟨j, hj, rfl, e⟩ | ⟨j, hj, rfl, e⟩ | ⟨j, hj, rfl, e⟩ <;> omega
  · simp only [privLeafTurns, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hp hp'
    obtain ⟨j, -, i, hi, rfl, rfl⟩ := hp
    obtain ⟨j', -, i', hi', rfl, e⟩ := hp'
    omega
  · simp at hp

theorem length_flatMap_four (v : Word) :
    (v.flatMap fun y => [y, dualLetter y, dualLetter y, y]).length = 4 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp only [List.length_cons, List.length_nil]
      omega

section Kit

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
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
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
set_option hygiene false in
local notation "𝐭𝐭" => privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws

variable (rail : Letter → Bool) (ws : WordProgram)

/-- **The number of turn slots of a table of the private expression** is the length of the letters its entry
reads. -/
theorem privNTurns_table {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X (𝐑) (𝐱)).signature ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))
      ((portWordAt ws t).map (plusLo X (𝐑) (𝐱)))}
    (he : (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e) :
    nTurns (𝐗) ws (𝐜𝐮) (.table l s t) = (islReads (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (plusLo X (𝐑) (𝐱)) l (portWordAt ws t)).length := by
  have h := plusIslandTableI_islReads X B V (show plusIslandTableI X B V l _ _ = some e from he)
  simp only [nTurns, wordCoords, turnCoords, he]
  exact (length_readLetters_expr e).symm.trans (congrArg List.length h)

/-- **The turn coordinates of the private expression at the kit are numbered leaf by leaf** at its letters read
unsummed: a cup and a cap on a word that is no rail word read all their letters, a cap on a rail word has summed
letters only, a table carries the slots its entry reads. -/
theorem privTurnsIn_kit (hrail : ∀ a, rail a = true → plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) a) = true)
    (c : CExpr (plusRD X (𝐑) (𝐱)).signature) :
    ∀ (c' : CExpr (plusRD X (𝐑) (𝐱)).signature) (tb o : ℕ) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v}
      {ps : List ℕ}, CExpr.expandVars (𝐗) ws c' = some (E, ps) → (∀ e ∈ leavesFrom c' o, e ∈ leavesFrom c 0) →
      TurnsIn (𝐗) ws (𝐜𝐮) (𝐭𝐭) (RunLetterU (plusSm X (𝐑) (𝐱)) (𝐗) ws c) c' tb o
  | .comp f g, tb, o, _, _, h, hsub => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨privTurnsIn_kit hrail c f tb o hf fun e he => hsub e (List.mem_append_left _ he),
        privTurnsIn_kit hrail c g _ _ hg fun e he => hsub e (List.mem_append_right _ he)⟩
  | .tensor f g, tb, o, _, _, h, hsub => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨privTurnsIn_kit hrail c f tb o hf fun e he => hsub e (List.mem_append_left _ he),
        privTurnsIn_kit hrail c g _ _ hg fun e he => hsub e (List.mem_append_right _ he)⟩
  | .cup q, tb, o, _, _, _, _ => by
      intro x k hm _
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, -, rfl⟩ := hm
      have h1 : (runTgt ws (CExpr.cup (S := (plusRD X (𝐑) (𝐱)).signature) q) o).length =
          (portWordAt ws q).length + (portWordAt ws q).length := by simp [runTgt, lettersAt]
      have h2 : nTurns (𝐗) ws (𝐜𝐮) (.cup q) = (portWordAt ws q).length + (portWordAt ws q).length := by
        simp [nTurns, wordCoords, turnCoords, length_readsSlots, length_dualWord]
      omega
  | .cap q, tb, o, _, _, _, hsub => by
      intro x k hm hu
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, rfl, rfl⟩ := hm
      have h1 : (runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o).length =
          (portWordAt ws q).length + (portWordAt ws q).length := by simp [runSrc, lettersAt]
      cases hw : railWord rail (portWordAt ws q) with
      | false =>
          have hcap : (𝐗).cap (portWordAt ws q) =
              some (readCap (plusLo X (𝐑) (𝐱)) (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
                ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := 𝐟) (conj := 𝐜))) (portWordAt ws q)) := by
            show some (wordCapAt _ _ rail _) = _
            rw [wordCapAt_of_not_railWord hw]
          have hl : ∀ a, readSlots (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
              ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) = [] := fun a => by
            unfold letterCapOf
            simp [readSlots_castSource, readSlots_castTarget, readSlots]
          have h2 : nTurns (𝐗) ws (𝐜𝐮) (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length := by
            simp only [nTurns, wordCoords]
            rw [turnCoords_cap_of (letterCup := 𝐜𝐮) hcap]
            refine (congrArg List.length (readSlots_readCap_of hl (portWordAt ws q))).trans ?_
            simp [length_readsSlots, length_dualWord]
          omega
      | true =>
          exfalso
          have hsum : ∀ a ∈ portWordAt ws q, plusSm X (𝐑) (𝐱) ((𝐗).letterOf a) = true :=
            fun a ha => hrail a (rail_of_railWord hw a ha)
          have hm : (runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o).getD i letDflt ∈
              runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o := by
            rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
          have hr := runSrc_range ws _ o _ hm
          simp only [leafCount] at hr
          have hx1 : ((runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o).getD i letDflt).1.1 = o := by
            omega
          have hd : (((runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o).getD i letDflt).1.1,
              CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) ∈ leavesFrom c 0 := by
            rw [hx1]; exact hsub _ (by simp [leavesFrom])
          rcases runLetterU_at hu hd with ⟨k, hk, -, -⟩ | ⟨k, hk, -, hs⟩
          · simp [outLettersC] at hk
          · have := sm_inLetters_cap (sm := plusSm X (𝐑) (𝐱)) (X := 𝐗) (ws := ws) (plusSm_dual X (𝐑) (𝐱)) q hsum _
              (List.getElem_mem hk)
            rw [this] at hs
            cases hs
  | .table l s t, tb, o, _, _, h, _ => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      intro x k hm _
      simp only [turnLetters, List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨p, hp, -, rfl⟩ := hm
      rw [privNTurns_table rail ws he]
      suffices p.2 < (islReads (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) (plusLo X (𝐑) (𝐱)) l
          (portWordAt ws t)).length by omega
      unfold privTabTurns at hp
      unfold islReads
      split_ifs at hp ⊢ with h1 h2 h3
      · simp only [List.mem_singleton] at hp
        subst hp
        simp
      · obtain ⟨W, -, -, hQ, -, -⟩ := plusIslandTableI_stripEntry X B V l _ _ e h2 he
        have h3 : ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))).length = 3 := by
          simp only [SymPlGH.Record.Direct.legPorts, List.mem_cons, List.not_mem_nil, or_false] at hQ
          rcases hQ with h | h <;> rw [h] <;> simp [legW, enlargedLegWord]
        rw [List.length_map] at h3
        simp only [privStripTurns, h3, List.mem_append, List.mem_map, List.mem_range] at hp
        simp only [List.length_map, List.length_append, length_dualWord, stripWord, List.length_take]
        rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> dsimp only <;> omega
      · simp only [privLeafTurns, List.mem_flatMap, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, i, hi, rfl⟩ := hp
        rw [List.length_map, length_flatMap_four]
        dsimp only
        omega
      · simp at hp
  | .occ _, _, _, _, _, _, _ | .read _, _, _, _, _, _, _ | .select _, _, _, _, _, _, _
  | .identity _, _, _, _, _, _, _ => by
      intro x k hm
      simp [turnLetters] at hm

/-- **The typed target of a strip at a lift is the read gate of its typed far word**: its far letters, its inner
port, and the duals of its far letters reversed. -/
theorem privStrip_word {l : ℕ} {s t : ℕ × Bool} (hl : coreStripL (𝐤) l = true)
    {e : OExpr (plusRD X (𝐑) (𝐱)).signature ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))
      ((portWordAt ws t).map (plusLo X (𝐑) (𝐱)))}
    (he : (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    ∃ A M : List (Fin (plusTDatum X (𝐑) (𝐱)).letters), M.length = (portWordAt ws s).length ∧
      (𝐓𝐋𝐔).word ((portWordAt ws t).map (plusLo X (𝐑) (𝐱)))
        (leftLift (𝐓𝐋𝐔).σ ((portWordAt ws t).map (plusLo X (𝐑) (𝐱))) ρ) =
        A ++ (M ++ (A.map (plusTDatum X (𝐑) (𝐱)).dual).reverse) := by
  have hne := plusStripL_ne_trLabel X l hl
  have he' : plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) = some e := he
  have hU := plusIslandI_untwisted X B V l _ _ e hne he'
  obtain ⟨W, hW, -, hQ, hv, he0⟩ := plusIslandTableI_stripEntry X B V l _ _ e hl he'
  have gl := plusGateLaws X (𝐑) (𝐱)
  have hsig : (⟨_, _, LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) ρ e hU⟩ :
      Σ a b, OExpr (plusTDatum X (𝐑) (𝐱)).signature a b) =
      ⟨_, _, readFold (farOf (lineTest (plusML X (𝐑) (𝐱))) ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false))))
        (dualOf (plusTDatum X (𝐑) (𝐱)) (lineTest (plusML X (𝐑) (𝐱)))
          ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false))))
        (typedNext (𝐓𝐋𝐔) (fun P => P ∈ SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋)) (coreGood (𝕋))
            (lineTest (plusML X (𝐑) (𝐱)))
          ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false))))
        (typedGate (𝐓𝐋𝐔) (fun P => P ∈ SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋)) (coreGood (𝕋))
            (lineTest (plusML X (𝐑) (𝐱))) ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false))) _ _ _ _ gl
          (plusTypedImage X (𝐑) (𝐱)))
        ((𝐓𝐋𝐔).word W ρ) ((𝐓𝐋𝐔).word ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))) ρ)⟩ := by
    subst he0
    exact (congrArg (fun x => (⟨_, _, x⟩ : Σ a b, OExpr (plusTDatum X (𝐑) (𝐱)).signature a b))
      (typedImage_castTarget (plusTypedImage X (𝐑) (𝐱)) ρ hv _ _)).trans ((sigma_castTarget _ _).trans
        (gl.sigma_typedImage_readFold (plusTypedImage X (𝐑) (𝐱)) hW hQ ρ ((untwisted_castTarget hv _).mp hU)))
  have hinT : (innerPort (typedNext (𝐓𝐋𝐔) (fun P => P ∈ SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋))
      (coreGood (𝕋)) (lineTest (plusML X (𝐑) (𝐱)))
      ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false)))) ((𝐓𝐋𝐔).word W ρ)
      ((𝐓𝐋𝐔).word ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))) ρ)).length = (portWordAt ws s).length := by
    rw [gl.innerPort_typed W hW _ hQ ρ, LiftedLetters.length_word, List.length_map]
  refine ⟨((𝐓𝐋𝐔).word W ρ).map (farOf (lineTest (plusML X (𝐑) (𝐱)))
    ((𝐓𝐋𝐔).lo 1 ((plusCore X (𝐑) (𝐱)).lo (0, false)))), _, hinT, ?_⟩
  have h := congrArg (fun z : Σ a b, OExpr (plusTDatum X (𝐑) (𝐱)).signature a b => z.2.1) hsig
  refine h.trans ?_
  rw [List.map_map]
  rfl

/-- **The two ends of a share step of the private expression at the kit have one sort** (the hypothesis `hshare` of
the pairs along chains with share steps): two letters read unsummed carrying one turn coordinate are one letter or the
far letter `i` of a strip and the letter `m - 1 - i` of the dual of its far word, whose typed letters at the lift of
the strip are a typed far letter and its dual. -/
theorem privShare_kit (hrail : ∀ a, rail a = true → plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) a) = true)
    (c : CExpr (plusRD X (𝐑) (𝐱)).signature) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws c = some (E, ps)) :
    ∀ x x', ShareJoins (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐭𝐭) c x x' → ∀ a,
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c 0 x a →
        ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c 0 x' a' ∧
          (plusTDatum X (𝐑) (𝐱)).letterSort a' = (plusTDatum X (𝐑) (𝐱)).letterSort a := by
  rintro x x' ⟨k, h1, h2, hu1, hu2⟩ a ⟨⟨o₁, d₁, ρ₁⟩, hem, kk, hk⟩
  rcases turnLetters_share c 0 0 (privTurnsIn_kit rail ws hrail c c 0 0 hE fun _ h => h) x x' k h1 h2 hu1 hu2 with
    rfl | ⟨o', l, s, t, p, p', q, hm, hp, hp', rfl, rfl⟩
  · exact ⟨a, ⟨⟨o₁, d₁, ρ₁⟩, hem, kk, hk⟩, rfl⟩
  by_cases hpp : p = p'
  · subst hpp
    exact ⟨a, ⟨⟨o₁, d₁, ρ₁⟩, hem, kk, hk⟩, rfl⟩
  have hle : (o₁, d₁) ∈ leavesFrom c 0 := by
    rw [leavesFrom_eq_leafInfo (outP := outPC (𝐓𝐋𝐔) (𝐗) ws) 1 c 0]
    exact List.mem_map.mpr ⟨_, hem, rfl⟩
  have hlc := leafCount_of_leaf (not_comp_of_mem_leavesFrom c 0 hle)
  -- the leaf of the letter is the table
  have hfix : ∀ (y : (ℕ × ℕ) × Bool), (y ∈ runSrc ws d₁ o₁ ∨ y ∈ runTgt ws d₁ o₁) →
      y.1 = (o', (portWordAt ws s).length + p) → o₁ = o' ∧ d₁ = CExpr.table l s t := by
    intro y hy hyx
    have hr : o₁ ≤ y.1.1 ∧ y.1.1 < o₁ + leafCount d₁ := by
      rcases hy with hy | hy
      · exact runSrc_range ws d₁ o₁ y hy
      · exact runTgt_range ws d₁ o₁ y hy
    rw [hyx, hlc] at hr
    obtain rfl : o₁ = o' := by simp only at hr; omega
    exact ⟨rfl, leaf_unique hle hm⟩
  rcases hk with ⟨hk1, -⟩ | ⟨hk1, hk2⟩
  · exfalso
    obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.mp hk1
    obtain ⟨rfl, rfl⟩ := hfix y (Or.inl (List.mem_of_getElem? hy)) hyx
    have hy' := List.mem_of_getElem? hy
    simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at hy'
    obtain ⟨i, hi, rfl⟩ := hy'
    simp only [Prod.mk.injEq] at hyx
    omega
  obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.mp hk1
  obtain ⟨rfl, rfl⟩ := hfix y (Or.inr (List.mem_of_getElem? hy)) hyx
  have hkk : kk = p := by
    obtain ⟨hlt0, hyk⟩ := List.getElem?_eq_some_iff.mp hy
    simp only [runTgt, List.getElem_map, List.getElem_range] at hyk
    subst hyk
    simp only [Prod.mk.injEq] at hyx
    omega
  rw [hkk] at hk2
  obtain ⟨hstr, hpair⟩ := privTabTurns_pair hp hp' hpp
  obtain ⟨e, he⟩ := table_entry_of_leaf c 0 hE hm
  obtain ⟨A, M, hM, hw⟩ := privStrip_word rail ws hstr he ρ₁
  have hw' : (𝐓𝐋𝐔).word (outLettersC (𝐗) ws (CExpr.table l s t))
      (permLift (outPC (𝐓𝐋𝐔) (𝐗) ws (CExpr.table l s t)) ρ₁) = A ++ (M ++ (A.map (plusTDatum X (𝐑) (𝐱)).dual).reverse) :=
    hw
  have hlen : 2 * A.length + (portWordAt ws s).length = (portWordAt ws t).length := by
    have := congrArg List.length hw
    rw [LiftedLetters.length_word, List.length_map] at this
    simp only [List.length_append, List.length_reverse, List.length_map, hM] at this
    omega
  have hm' : ((portWordAt ws t).length - (portWordAt ws s).length) / 2 = A.length := by omega
  rw [hm'] at hpair
  rw [hw'] at hk2
  have hget : ∀ i (hi : i < A.length),
      (A ++ (M ++ (A.map (plusTDatum X (𝐑) (𝐱)).dual).reverse))[i]? = some A[i] ∧
        (A ++ (M ++ (A.map (plusTDatum X (𝐑) (𝐱)).dual).reverse))[A.length + (portWordAt ws s).length +
          (A.length - 1 - i)]? = some ((plusTDatum X (𝐑) (𝐱)).dual A[i]) := by
    intro i hi
    refine ⟨by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi], ?_⟩
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_reverse (by simp; omega)]
    simp only [List.length_map, hM]
    rw [show A.length - 1 - (A.length + (portWordAt ws s).length + (A.length - 1 - i) - A.length -
      (portWordAt ws s).length) = i by omega, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  have hlt : ∀ i, i < A.length → (portWordAt ws s).length + i < (portWordAt ws s).length + (portWordAt ws t).length := by
    intro i hi; omega
  have hentry : ∀ (j : ℕ) (b : Fin (plusTDatum X (𝐑) (𝐱)).letters), j < (portWordAt ws t).length →
      (A ++ (M ++ (A.map (plusTDatum X (𝐑) (𝐱)).dual).reverse))[j]? = some b →
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c 0
        (o₁, (portWordAt ws s).length + j) b := by
    intro j b hj hb
    refine ⟨⟨o₁, CExpr.table l s t, ρ₁⟩, hem, j, Or.inr ⟨?_, by rw [hw']; exact hb⟩⟩
    simp [runTgt, List.getElem?_range hj]
  rcases hpair with ⟨hpl, rfl⟩ | ⟨hpl, rfl⟩
  · obtain ⟨g1, g2⟩ := hget p hpl
    rw [g1] at hk2
    cases hk2
    exact ⟨_, hentry _ _ (by omega) g2, plusTDatum_sort_dual X (𝐑) (𝐱) _⟩
  · obtain ⟨g1, g2⟩ := hget p' hpl
    rw [g2] at hk2
    cases hk2
    exact ⟨_, hentry _ _ (by omega) g1, (plusTDatum_sort_dual X (𝐑) (𝐱) _).symm⟩

end Kit

end SymPlGH.Paper.Section14Record
