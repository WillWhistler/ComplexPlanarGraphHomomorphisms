module

public import SymPlGH.Paper.Section14RecordZstarGateTurnCarriersKit
public import SymPlGH.Paper.Section14RecordPlusRunsFlowStarts
public import SymPlGH.Paper.Section14RecordPlusEntrySiteHoles
public import SymPlGH.Paper.Section14RecordPlusEntryValuesAssembly

/-!
# Every turn coordinate of the private expression has a carrier (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

When every leaf carries each of its turn slots by a letter with a property `P`, every turn coordinate of an expression
is carried by a letter with `P` (`exists_turnLetter_of`). At the kit every turn coordinate of the private expression is
carried by a carrier (`privCoord_carrier`): a cup reads all its letters, a cap with turn slots is off the rail words and
reads all its letters, and a table carries the slots its entry reads.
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

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) (P : ℕ × ℕ → Prop)

/-- **Every turn coordinate is carried by a letter with a property** when every leaf carries each of its turn slots by
a letter with it. -/
theorem exists_turnLetter_of :
    ∀ (c : CExpr R₀.signature) (tb o : ℕ),
      (∀ o' e, (o', e) ∈ leavesFrom c o → ∀ tb', ∀ i < nTurns X ws letterCup e,
        ∃ x, (x, tb' + i) ∈ turnLetters X ws letterCup tabTurns e tb' o' ∧ P x) →
      ∀ k < nTurns X ws letterCup c, ∃ x, (x, tb + k) ∈ turnLetters X ws letterCup tabTurns c tb o ∧ P x
  | .comp f g, tb, o, h, k, hk => by
      rw [Evaluation.Odd.Record.nTurns_comp] at hk
      simp only [turnLetters, List.mem_append]
      by_cases hf : k < nTurns X ws letterCup f
      · obtain ⟨x, hx, hp⟩ := exists_turnLetter_of f tb o (fun o' e he => h o' e (List.mem_append_left _ he)) k hf
        exact ⟨x, Or.inl hx, hp⟩
      · obtain ⟨x, hx, hp⟩ := exists_turnLetter_of g (tb + nTurns X ws letterCup f) (o + leafCount f)
          (fun o' e he => h o' e (List.mem_append_right _ he)) (k - nTurns X ws letterCup f) (by omega)
        refine ⟨x, Or.inr ?_, hp⟩
        rw [show tb + k = tb + nTurns X ws letterCup f + (k - nTurns X ws letterCup f) by omega]
        exact hx
  | .tensor f g, tb, o, h, k, hk => by
      rw [Evaluation.Odd.Record.nTurns_tensor] at hk
      simp only [turnLetters, List.mem_append]
      by_cases hf : k < nTurns X ws letterCup f
      · obtain ⟨x, hx, hp⟩ := exists_turnLetter_of f tb o (fun o' e he => h o' e (List.mem_append_left _ he)) k hf
        exact ⟨x, Or.inl hx, hp⟩
      · obtain ⟨x, hx, hp⟩ := exists_turnLetter_of g (tb + nTurns X ws letterCup f) (o + leafCount f)
          (fun o' e he => h o' e (List.mem_append_right _ he)) (k - nTurns X ws letterCup f) (by omega)
        refine ⟨x, Or.inr ?_, hp⟩
        rw [show tb + k = tb + nTurns X ws letterCup f + (k - nTurns X ws letterCup f) by omega]
        exact hx
  | .table l s t, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .identity q, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .cup q, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .cap q, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .occ _, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .read _, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk
  | .select _, tb, o, h, k, hk => h o _ (by simp [leavesFrom]) tb k hk

/-- **The leaves of an expression with an expansion have expansions.** -/
theorem expands_of_mem_leavesFrom : ∀ (c : CExpr R₀.signature) (o : ℕ), (CExpr.expandVars X ws c).isSome →
    ∀ e ∈ leavesFrom c o, (CExpr.expandVars X ws e.2).isSome
  | .comp f g, o, h, e, he => by
      obtain ⟨hf, hg⟩ := expandVars_comp_isSome X ws h
      rcases List.mem_append.mp he with he | he
      · exact expands_of_mem_leavesFrom f _ hf e he
      · exact expands_of_mem_leavesFrom g _ hg e he
  | .tensor f g, o, h, e, he => by
      obtain ⟨hf, hg⟩ := expandVars_tensor_isSome X ws h
      rcases List.mem_append.mp he with he | he
      · exact expands_of_mem_leavesFrom f _ hf e he
      · exact expands_of_mem_leavesFrom g _ hg e he
  | .table _ _ _, _, h, e, he | .identity _, _, h, e, he | .cup _, _, h, e, he | .cap _, _, h, e, he
  | .occ _, _, h, e, he | .read _, _, h, e, he | .select _, _, h, e, he => by
      simp only [leavesFrom, List.mem_singleton] at he; subst he; exact h

end Generic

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
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐭𝐭" => privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws

variable (rail : Letter → Bool) (ws : WordProgram)

/-- **Every turn coordinate of the private expression at the kit is carried by a carrier.** -/
theorem privCoord_carrier (c : CExpr (plusRD X (𝐑) (𝐱)).signature) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (𝐗) ws c = some (E, ps)) :
    ∀ k < nTurns (𝐗) ws (𝐜𝐮) c, ∃ x, (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐭𝐭) c 0 0 ∧ CarrierAt (𝐗) ws (𝐜𝐮) c x := by
  intro k hk
  have hT := tableNode_entry hE
  have hleaf : ∀ o' e, (o', e) ∈ leavesFrom c 0 → ∀ tb', ∀ i < nTurns (𝐗) ws (𝐜𝐮) e,
      ∃ x, (x, tb' + i) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐭𝐭) e tb' o' ∧ CarrierAt (𝐗) ws (𝐜𝐮) c x := by
    intro o' e he tb' i hi
    -- a carrier at a leaf `o'` that is no cap, or a cap reading slots
    have hcar : ∀ x : ℕ × ℕ, x.1 = o' → (∀ q, e = .cap q → turnCoords (𝐗) (𝐜𝐮) ws (.cap q) ≠ []) →
        CarrierAt (𝐗) ws (𝐜𝐮) c x := by
      intro x hx hcap q hq
      rw [hx] at hq
      exact hcap q (leaf_unique he hq)
    cases e with
    | cup q =>
        have hn : nTurns (𝐗) ws (𝐜𝐮) (.cup q) = (portWordAt ws q).length + (portWordAt ws q).length := by
          simp [nTurns, wordCoords, turnCoords, length_readsSlots, length_dualWord]
        rw [hn] at hi
        refine ⟨((runTgt ws (.cup (S := (plusRD X (𝐑) (𝐱)).signature) q) o').getD i letDflt).1, ?_, ?_⟩
        · simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq]
          exact ⟨i, by simp [runTgt, lettersAt]; omega, rfl, rfl⟩
        · have hlt : i < (runTgt ws (CExpr.cup (S := (plusRD X (𝐑) (𝐱)).signature) q) o').length := by
            simp [runTgt, lettersAt]; omega
          have hr := runTgt_range ws _ o' _ (List.getElem_mem hlt)
          simp only [leafCount] at hr
          refine hcar _ ?_ (fun q' h => by cases h)
          rw [List.getD_eq_getElem _ _ hlt]; omega
    | cap q =>
        have hne : turnCoords (𝐗) (𝐜𝐮) ws (.cap q) ≠ [] := by
          intro h0
          have : nTurns (𝐗) ws (𝐜𝐮) (.cap q) = 0 := by simp only [nTurns, wordCoords, h0, List.length_nil]
          omega
        have hn : nTurns (𝐗) ws (𝐜𝐮) (.cap q) ≤ (portWordAt ws q).length + (portWordAt ws q).length := by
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
              simp only [nTurns, wordCoords]
              rw [turnCoords_cap_of (letterCup := 𝐜𝐮) hcap]
              refine le_of_eq ((congrArg List.length (readSlots_readCap_of hl (portWordAt ws q))).trans ?_)
              simp [length_readsSlots, length_dualWord]
          | true =>
              have hl : ∀ a, readSlots (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
                  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) = [] := fun a => by
                unfold letterCapOf
                simp [readSlots_castSource, readSlots_castTarget, readSlots]
              have hcap : (𝐗).cap (portWordAt ws q) =
                  some (wordCap (plusLo X (𝐑) (𝐱)) (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
                    ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := 𝐟) (conj := 𝐜))) (portWordAt ws q)) := by
                show some (wordCapAt _ _ rail _) = _
                rw [wordCapAt_of_railWord hw]
              have h0 : turnCoords (𝐗) (𝐜𝐮) ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) = [] := by
                rw [turnCoords_cap_of (letterCup := 𝐜𝐮) hcap]
                exact readSlots_wordCap_of hl (portWordAt ws q)
              exact absurd h0 hne
        refine ⟨((runSrc ws (.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o').getD i letDflt).1, ?_, ?_⟩
        · simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq]
          exact ⟨i, by simp [runSrc, lettersAt]; omega, rfl, rfl⟩
        · have hlt : i < (runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o').length := by
            simp [runSrc, lettersAt]; omega
          have hr := runSrc_range ws _ o' _ (List.getElem_mem hlt)
          simp only [leafCount] at hr
          refine hcar _ ?_ (fun q' h => by cases h; exact hne)
          rw [List.getD_eq_getElem _ _ hlt]; omega
    | table l s t =>
        have hEe := expands_of_mem_leavesFrom (𝐗) ws c 0 (by rw [hE]; rfl) _ he
        obtain ⟨⟨E', ps'⟩, hE'⟩ := Option.isSome_iff_exists.mp hEe
        obtain ⟨e', he', -, -⟩ := LiftedLetters.expandVars_table_inv hE'
        rw [privNTurns_table rail ws he'] at hi
        suffices hp : ∃ p ∈ (𝐭𝐭) l s t, p.2 = i by
          obtain ⟨p, hp, rfl⟩ := hp
          refine ⟨(o', (portWordAt ws s).length + p.1), ?_, hcar _ rfl (fun q h => by cases h)⟩
          exact List.mem_map.mpr ⟨p, hp, rfl⟩
        unfold islReads at hi
        unfold privTabTurns
        split_ifs at hi ⊢ with h1 h2 h3
        · simp only [List.length_cons, List.length_nil] at hi
          exact ⟨(0, 0), List.mem_singleton_self _, by omega⟩
        · obtain ⟨W, -, -, hQ, -, -⟩ := plusIslandTableI_stripEntry X B V l _ _ e' h2 he'
          have h3 : ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))).length = 3 := by
            simp only [SymPlGH.Record.Direct.legPorts, List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with h | h <;> rw [h] <;> simp [legW, enlargedLegWord]
          rw [List.length_map] at h3
          have hlen : (stripWord (portWordAt ws t) ++ WordNode.dualWord (stripWord (portWordAt ws t))).length =
              2 * (((portWordAt ws t).length - 3) / 2) := by
            simp [stripWord, WordNode.dualWord]; omega
          rw [List.length_map, hlen] at hi
          simp only [privStripTurns, h3, List.mem_append, List.mem_map, List.mem_range]
          by_cases hm : i < ((portWordAt ws t).length - 3) / 2
          · exact ⟨(i, i), Or.inl ⟨i, hm, rfl⟩, rfl⟩
          · refine ⟨(((portWordAt ws t).length - 3) / 2 + 3 + (i - ((portWordAt ws t).length - 3) / 2), i),
              Or.inr (Or.inl ⟨i - ((portWordAt ws t).length - 3) / 2, by
                have h2 := hi
                rw [two_mul] at h2
                exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hm) h2, by
                simp only [Prod.mk.injEq]; exact ⟨trivial, Nat.add_sub_cancel' (Nat.le_of_not_lt hm)⟩⟩), rfl⟩
        · rw [List.length_map, length_flatMap_four] at hi
          refine ⟨(i / 4, i), ?_, rfl⟩
          simp only [privLeafTurns, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨i / 4, by omega, i % 4, Nat.mod_lt _ (by omega), ?_⟩
          rw [Prod.mk.injEq]
          exact ⟨rfl, Nat.div_add_mod i 4⟩
        · exact absurd hi (by simp)
    | occ _ => exact absurd hi (Nat.not_lt_zero i)
    | read _ => exact absurd hi (Nat.not_lt_zero i)
    | select _ => exact absurd hi (Nat.not_lt_zero i)
    | identity _ => exact absurd hi (Nat.not_lt_zero i)
    | comp f g => exact absurd rfl ((not_comp_of_mem_leavesFrom c 0 he).1 f g)
    | tensor f g => exact absurd rfl ((not_comp_of_mem_leavesFrom c 0 he).2 f g)
  obtain ⟨x, hx, hp⟩ := exists_turnLetter_of (𝐗) ws (𝐜𝐮) (𝐭𝐭) (CarrierAt (𝐗) ws (𝐜𝐮) c) c 0 0 hleaf k hk
  rw [Nat.zero_add] at hx
  exact ⟨x, hx, hp⟩

end Kit

end SymPlGH.Paper.Section14Record
