module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesSlotLetters
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareSorts
public import SymPlGH.Paper.Section14RecordPlusEntryValuesSorts
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnData
public import SymPlGH.Paper.Section14RecordPlusEntryValuesPaths
public import SymPlGH.Even.Direct.TD.TDSlotRuns
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLifts
public import SymPlGH.Paper.Section14RecordPlusEntryDecoAppend
/-!
# The typed letter at a carrier of a turn coordinate is the read letter at the coordinate (Section 14.10, Step
'decorations'; Lemma 14.37)

The read letters of the word nodes of an expression at the lifts of their readers (`nodeReadLetters`) are numbered leaf
by leaf like the turn coordinates: at a turn coordinate carried by a letter, the read letter is the read letter of the
leaf of that letter at the place of the coordinate among its turn slots (`nodeReadLetters_at_turnsIn`). A read cup reads
its output, a read cap its input of trivial permutation, a transport entry the first letter of its output, each in one
run from the left lift of its output; so the read letter at a turn slot is a typed letter of the letter carrying it
(`leafEntry_carrier_cup`, `leafEntry_carrier_cap`, `leafEntry_carrier_table`). The typed letters of a letter of the
leaves have one sort, so every typed letter of the carrier of a turn coordinate has the sort of its read letter
(`carrier_sort`). The read letters of an expression with its ports in a program are those over a longer program
(`nodeReadLetters_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-! ## The read letters at the turn coordinates -/

/-- **One read letter per turn slot at the leaves gives one read letter per turn coordinate.** -/
theorem length_nodeReadLetters : ∀ (ρ : H) (c : CExpr R₀.signature) (o : ℕ),
    (∀ e ∈ leafInfo (outP := outPC T X ws) ρ c o,
      (nodeReadLetters T X ws e.2.2 e.2.1).length = nTurns X ws letterCup e.2.1) →
    (nodeReadLetters T X ws ρ c).length = nTurns X ws letterCup c
  | ρ, .comp f g, o, h => by
      simp only [nodeReadLetters, List.length_append, SymPlGH.Evaluation.Odd.Record.nTurns_comp]
      rw [length_nodeReadLetters ρ f o fun e he => h e (by simp only [leafInfo, List.mem_append]; exact Or.inl he),
        length_nodeReadLetters ρ g (o + leafCount f) fun e he => h e (by
          simp only [leafInfo, List.mem_append]; exact Or.inr he)]
  | ρ, .tensor f g, o, h => by
      simp only [nodeReadLetters, List.length_append, SymPlGH.Evaluation.Odd.Record.nTurns_tensor]
      rw [length_nodeReadLetters _ f o fun e he => h e (by simp only [leafInfo, List.mem_append]; exact Or.inl he),
        length_nodeReadLetters ρ g (o + leafCount f) fun e he => h e (by
          simp only [leafInfo, List.mem_append]; exact Or.inr he)]
  | ρ, .occ k, o, h => h (o, .occ k, ρ) (by simp [leafInfo])
  | ρ, .read a, o, h => h (o, .read a, ρ) (by simp [leafInfo])
  | ρ, .select ls, o, h => h (o, .select ls, ρ) (by simp [leafInfo])
  | ρ, .identity q, o, h => h (o, .identity q, ρ) (by simp [leafInfo])
  | ρ, .cup q, o, h => h (o, .cup q, ρ) (by simp [leafInfo])
  | ρ, .cap q, o, h => h (o, .cap q, ρ) (by simp [leafInfo])
  | ρ, .table l s t, o, h => h (o, .table l s t, ρ) (by simp [leafInfo])

/-- **The read letter at a turn coordinate carried by a letter satisfying `U` is the read letter of the leaf of its
letter** at the place of the coordinate, when every leaf has one read letter per turn slot and the turn coordinates are
numbered leaf by leaf at the letters satisfying `U`. -/
theorem nodeReadLetters_at_turnsIn (U : ℕ × ℕ → Prop) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (tb o : ℕ),
      (∀ e ∈ leafInfo (outP := outPC T X ws) ρ c o,
        (nodeReadLetters T X ws e.2.2 e.2.1).length = nTurns X ws letterCup e.2.1) →
      TurnsIn X ws letterCup tabTurns U c tb o →
      ∀ (x : ℕ × ℕ) (k : ℕ), (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o → U x →
        k < tb + nTurns X ws letterCup c ∧ ∃ e ∈ leafInfo (outP := outPC T X ws) ρ c o, ∃ i,
          (nodeReadLetters T X ws ρ c)[k - tb]? = (nodeReadLetters T X ws e.2.2 e.2.1)[i]? ∧
            LeafTurn (R₀ := R₀) ws tabTurns e.1 e.2.1 x i
  | ρ, .comp f g, tb, o, hfit, hT, x, k, hm, hu => by
      obtain ⟨hTf, hTg⟩ := hT
      simp only [turnLetters, List.mem_append] at hm
      have hlf := length_nodeReadLetters T X ws letterCup ρ f o
        (fun e he => hfit e (by simp only [leafInfo, List.mem_append]; exact Or.inl he))
      have hd : nodeReadLetters T X ws ρ (.comp f g) = nodeReadLetters T X ws ρ f ++ nodeReadLetters T X ws ρ g := rfl
      rw [hd, SymPlGH.Evaluation.Odd.Record.nTurns_comp]
      rcases hm with hm | hm
      · have h0 := le_of_mem_turnLetters X ws letterCup tabTurns f tb o x k hm
        obtain ⟨h1, e, he, i, hdi, hl⟩ := nodeReadLetters_at_turnsIn U ρ f tb o
          (fun e he => hfit e (by simp only [leafInfo, List.mem_append]; exact Or.inl he)) hTf x k hm hu
        refine ⟨by omega, e, by simp only [leafInfo, List.mem_append]; exact Or.inl he, i, ?_, hl⟩
        rw [List.getElem?_append_left (by omega)]
        exact hdi
      · have h0 := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x k hm
        obtain ⟨h1, e, he, i, hdi, hl⟩ := nodeReadLetters_at_turnsIn U ρ g _ (o + leafCount f)
          (fun e he => hfit e (by simp only [leafInfo, List.mem_append]; exact Or.inr he)) hTg x k hm hu
        refine ⟨by omega, e, by simp only [leafInfo, List.mem_append]; exact Or.inr he, i, ?_, hl⟩
        rw [List.getElem?_append_right (by omega), hlf, show k - tb - nTurns X ws letterCup f =
          k - (tb + nTurns X ws letterCup f) by omega]
        exact hdi
  | ρ, .tensor f g, tb, o, hfit, hT, x, k, hm, hu => by
      obtain ⟨hTf, hTg⟩ := hT
      simp only [turnLetters, List.mem_append] at hm
      have hlf := length_nodeReadLetters T X ws letterCup _ f o
        (fun e he => hfit e (by simp only [leafInfo, List.mem_append]; exact Or.inl he))
      have hd : nodeReadLetters T X ws ρ (.tensor f g) =
          nodeReadLetters T X ws (permLift (outPC T X ws g) ρ) f ++ nodeReadLetters T X ws ρ g := rfl
      rw [hd, SymPlGH.Evaluation.Odd.Record.nTurns_tensor]
      rcases hm with hm | hm
      · have h0 := le_of_mem_turnLetters X ws letterCup tabTurns f tb o x k hm
        obtain ⟨h1, e, he, i, hdi, hl⟩ := nodeReadLetters_at_turnsIn U _ f tb o
          (fun e he => hfit e (by simp only [leafInfo, List.mem_append]; exact Or.inl he)) hTf x k hm hu
        refine ⟨by omega, e, by simp only [leafInfo, List.mem_append]; exact Or.inl he, i, ?_, hl⟩
        rw [List.getElem?_append_left (by omega)]
        exact hdi
      · have h0 := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x k hm
        obtain ⟨h1, e, he, i, hdi, hl⟩ := nodeReadLetters_at_turnsIn U ρ g _ (o + leafCount f)
          (fun e he => hfit e (by simp only [leafInfo, List.mem_append]; exact Or.inr he)) hTg x k hm hu
        refine ⟨by omega, e, by simp only [leafInfo, List.mem_append]; exact Or.inr he, i, ?_, hl⟩
        rw [List.getElem?_append_right (by omega), hlf, show k - tb - nTurns X ws letterCup f =
          k - (tb + nTurns X ws letterCup f) by omega]
        exact hdi
  | ρ, .cup q, tb, o, _, hT, x, k, hm, hu => by
      have hb : k < tb + nTurns X ws letterCup (.cup q) := hT x k hm hu
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, rfl, rfl⟩ := hm
      exact ⟨hb, (o, .cup q, ρ), by simp [leafInfo], i, by rw [show tb + i - tb = i by omega],
        Or.inl ⟨q, rfl, hi, rfl⟩⟩
  | ρ, .cap q, tb, o, _, hT, x, k, hm, hu => by
      have hb : k < tb + nTurns X ws letterCup (.cap q) := hT x k hm hu
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, rfl, rfl⟩ := hm
      exact ⟨hb, (o, .cap q, ρ), by simp [leafInfo], i, by rw [show tb + i - tb = i by omega],
        Or.inr (Or.inl ⟨q, rfl, hi, rfl⟩)⟩
  | ρ, .table l s t, tb, o, _, hT, x, k, hm, hu => by
      have hb : k < tb + nTurns X ws letterCup (.table l s t) := hT x k hm hu
      simp only [turnLetters, List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨p, hp, rfl, rfl⟩ := hm
      exact ⟨hb, (o, .table l s t, ρ), by simp [leafInfo], p.2, by rw [show tb + p.2 - tb = p.2 by omega],
        Or.inr (Or.inr ⟨l, s, t, p, rfl, hp, rfl, rfl⟩)⟩
  | _, .identity _, _, _, _, _, _, _, hm, _ => by simp [turnLetters] at hm
  | _, .occ _, _, _, _, _, _, _, hm, _ => by simp [turnLetters] at hm
  | _, .read _, _, _, _, _, _, _, hm, _ => by simp [turnLetters] at hm
  | _, .select _, _, _, _, _, _, _, hm, _ => by simp [turnLetters] at hm

/-! ## The read letter at a turn slot is a typed letter of its carrier -/

/-- The read letters of an expression reading one run from a lift are its read word typed from that lift. -/
theorem zipWith_readLifts_of_run {u v : List (Fin R₀.letters)} {e : OExpr R₀.signature u v} (ρ l : H)
    (h : T.readLifts ρ e = runLifts l ((Expr.readLetters e).map T.σ)) :
    List.zipWith (fun l a => T.lo l a) (T.readLifts ρ e) (Expr.readLetters e) = T.word (Expr.readLetters e) l := by
  rw [h, word_eq_zipWith]

/-- **The read letter at a turn slot of a read cup is a typed letter of the letter carrying the slot**: the cup reads
its output in one run from the left lift of its output. -/
theorem leafEntry_carrier_cup {q : ℕ × Bool}
    (hcup : ∀ e, X.cup (portWordAt ws q) = some e → ReadsInRunAt T e ∧
      Expr.readLetters e = (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf)
    {ρ : H} {c : CExpr R₀.signature} {o₀ o : ℕ} {ρo : H}
    (he : (o, CExpr.cup q, ρo) ∈ leafInfo (outP := outPC T X ws) ρ c o₀) {x : ℕ × ℕ} {i : ℕ}
    (hx : LeafTurn (R₀ := R₀) ws tabTurns o (.cup q) x i) {b : Fin RT.letters}
    (hb : (nodeReadLetters T X ws ρo (.cup q))[i]? = some b) :
    LeafEntry T (inPC T X ws) (outPC T X ws) X ws ρ c o₀ x b := by
  rcases hx with ⟨q', hq, hi, hxe⟩ | ⟨q', hq, -⟩ | ⟨l, s, t, p, hq, -⟩
  · cases hq
    simp only [nodeReadLetters, nodeReadLetters.nodeReadAt, CExpr.expandVars] at hb
    cases hc : X.cup (portWordAt ws q) with
    | none => rw [hc] at hb; simp at hb
    | some e =>
        rw [hc] at hb
        obtain ⟨hrun, hrl⟩ := hcup e hc
        simp only [Option.map_some] at hb
        rw [zipWith_readLifts_of_run T _ _ (hrun ρo), hrl] at hb
        refine ⟨_, he, i, Or.inr ⟨?_, ?_⟩⟩
        · simp only
          rw [List.getElem?_eq_getElem hi, Option.map_some, hxe, List.getD_eq_getElem _ _ hi]
        · simp only
          rw [← hb]
          rfl
  · cases hq
  · cases hq

/-- **The read letter at a turn slot of a read cap is a typed letter of the letter carrying the slot**: the cap reads
a prefix of its input, of trivial permutation, in one run from its right lift. -/
theorem leafEntry_carrier_cap {q : ℕ × Bool}
    (hcap : ∀ e, X.cap (portWordAt ws q) = some e → ReadsInRunAt T e ∧
      (∃ r, Expr.readLetters e = ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).take r) ∧
      wordPerm T.σ ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) = 1)
    {ρ : H} {c : CExpr R₀.signature} {o₀ o : ℕ} {ρo : H}
    (he : (o, CExpr.cap q, ρo) ∈ leafInfo (outP := outPC T X ws) ρ c o₀) {x : ℕ × ℕ} {i : ℕ}
    (hx : LeafTurn (R₀ := R₀) ws tabTurns o (.cap q) x i) {b : Fin RT.letters}
    (hb : (nodeReadLetters T X ws ρo (.cap q))[i]? = some b) :
    LeafEntry T (inPC T X ws) (outPC T X ws) X ws ρ c o₀ x b := by
  rcases hx with ⟨q', hq, -⟩ | ⟨q', hq, hi, hxe⟩ | ⟨l, s, t, p, hq, -⟩
  · cases hq
  · cases hq
    simp only [nodeReadLetters, nodeReadLetters.nodeReadAt, CExpr.expandVars] at hb
    cases hc : X.cap (portWordAt ws q) with
    | none => rw [hc] at hb; simp at hb
    | some e =>
        rw [hc] at hb
        obtain ⟨hrun, ⟨r, hrl⟩, hw⟩ := hcap e hc
        simp only [Option.map_some] at hb
        rw [zipWith_readLifts_of_run T _ _ (hrun ρo), hrl, getElem?_word] at hb
        obtain ⟨a, ha, hab⟩ := Option.map_eq_some_iff.mp hb
        rw [List.getElem?_take] at ha
        split_ifs at ha with hir
        rw [List.take_take, Nat.min_eq_left hir.le] at hab
        refine ⟨_, he, i, Or.inl ⟨?_, ?_⟩⟩
        · simp only
          rw [List.getElem?_eq_getElem hi, Option.map_some, hxe, List.getD_eq_getElem _ _ hi]
        · simp only
          have h1 : permLift (inPC T X ws (.cap q)) ρo = leftLift T.σ [] ρo := by
            simp only [permLift, inPC, inLettersC, leftLift, wordPerm_nil, hw]
          rw [h1, show inLettersC X ws (CExpr.cap q) =
            (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf from rfl, getElem?_word,
            ha, Option.map_some, ← hab]
  · cases hq

/-- **The read letter at a turn slot of a table entry reading the first letters of its output is a typed letter of the
letter carrying the slot**, when its turn slots are at the places of their letters in the output: the entry reads its
output in one run from the left lift of its output. -/
theorem leafEntry_carrier_table {l : ℕ} {s t : ℕ × Bool}
    (htab : ∀ e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → ReadsInRunAt T e ∧
      ∃ r, Expr.readLetters e = ((portWordAt ws t).map X.letterOf).take r)
    (hpl : ∀ p ∈ tabTurns l s t, p.2 = p.1)
    {ρ : H} {c : CExpr R₀.signature} {o₀ o : ℕ} {ρo : H}
    (he : (o, CExpr.table l s t, ρo) ∈ leafInfo (outP := outPC T X ws) ρ c o₀) {x : ℕ × ℕ} {i : ℕ}
    (hx : LeafTurn (R₀ := R₀) ws tabTurns o (.table l s t) x i) {b : Fin RT.letters}
    (hb : (nodeReadLetters T X ws ρo (.table l s t))[i]? = some b) :
    LeafEntry T (inPC T X ws) (outPC T X ws) X ws ρ c o₀ x b := by
  rcases hx with ⟨q', hq, -⟩ | ⟨q', hq, -⟩ | ⟨l', s', t', p, hq, hp, hxe, hi⟩
  · cases hq
  · cases hq
  · cases hq
    have hpi : p.2 = p.1 := hpl p hp
    simp only [nodeReadLetters, nodeReadLetters.nodeReadAt, CExpr.expandVars] at hb
    cases hc : X.table l (portWordAt ws s) (portWordAt ws t) with
    | none => rw [hc] at hb; simp at hb
    | some e =>
        rw [hc] at hb
        obtain ⟨hrun, r, hrl⟩ := htab e hc
        simp only [Option.map_some] at hb
        rw [zipWith_readLifts_of_run T _ _ (hrun ρo), hrl, getElem?_word] at hb
        obtain ⟨a, ha, hab⟩ := Option.map_eq_some_iff.mp hb
        rw [List.getElem?_take] at ha
        split_ifs at ha with hir
        rw [List.take_take, Nat.min_eq_left hir.le] at hab
        have hil : i < (portWordAt ws t).length := by
          have := (List.getElem?_eq_some_iff.mp ha).1
          simpa using this
        refine ⟨_, he, i, Or.inr ⟨?_, ?_⟩⟩
        · simp only [runTgt]
          rw [List.getElem?_map, List.getElem?_range hil, Option.map_some, Option.map_some, hxe, hi, hpi]
        · simp only
          rw [show outLettersC X ws (CExpr.table l s t) = (portWordAt ws t).map X.letterOf from rfl, getElem?_word,
            ha, Option.map_some, ← hab]
          rfl

/-! ## Every typed letter of a carrier has the sort of its read letter -/

/-- **Every typed letter of the letter carrying a turn coordinate has the sort of the read letter at the coordinate**: when every leaf has one read letter per turn slot, the turn coordinates are numbered leaf by leaf at the
letters satisfying `U`, and the read letter at every turn slot of the leaf of the carrier is a typed letter of it. -/
theorem carrier_sort (U : ℕ × ℕ → Prop)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (ρ : H) (c : CExpr R₀.signature)
    (hfit : ∀ e ∈ leafInfo (outP := outPC T X ws) ρ c 0,
      (nodeReadLetters T X ws e.2.2 e.2.1).length = nTurns X ws letterCup e.2.1)
    (hT : TurnsIn X ws letterCup tabTurns U c 0 0) {x : ℕ × ℕ} {k : ℕ}
    (hxk : (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0) (hU : U x)
    (hleaf : ∀ e ∈ leafInfo (outP := outPC T X ws) ρ c 0, ∀ (i : ℕ) (b : Fin RT.letters),
      LeafTurn (R₀ := R₀) ws tabTurns e.1 e.2.1 x i → (nodeReadLetters T X ws e.2.2 e.2.1)[i]? = some b →
        LeafEntry T (inPC T X ws) (outPC T X ws) X ws ρ c 0 x b)
    {b : Fin RT.letters} (hb : (nodeReadLetters T X ws ρ c)[k]? = some b) {a : Fin RT.letters}
    (ha : LeafEntry T (inPC T X ws) (outPC T X ws) X ws ρ c 0 x a) :
    RT.letterSort a = RT.letterSort b := by
  obtain ⟨-, e, he, i, hdi, hl⟩ := nodeReadLetters_at_turnsIn T X ws letterCup tabTurns U ρ c 0 0 hfit hT x k hxk hU
  rw [Nat.sub_zero, hb] at hdi
  have hb' := hleaf e he i b hl hdi.symm
  exact leafEntry_sort (fun _ => rfl) (fun _ => rfl) hσ hdualL hds ρ c 0 ha hb'

/-! ## Over a longer program -/

/-- **The read letters of an expression with its ports in a program are those over a longer program.** -/
theorem nodeReadLetters_append (more : WordProgram) :
    ∀ (ρ : H) (c : CExpr R₀.signature), c.PortsBelow ws.length →
      nodeReadLetters T X (ws ++ more) ρ c = nodeReadLetters T X ws ρ c
  | ρ, .comp f g, h => by
      simp only [nodeReadLetters]
      rw [nodeReadLetters_append more ρ f h.1, nodeReadLetters_append more ρ g h.2]
  | ρ, .tensor f g, h => by
      simp only [nodeReadLetters]
      have ho : EvenProg.outPC T X (ws ++ more) g = EvenProg.outPC T X ws g := by
        simp only [EvenProg.outPC, outLettersC_append more trivial g h.2]
      rw [ho, nodeReadLetters_append more _ f h.1, nodeReadLetters_append more ρ g h.2]
  | ρ, .table l s t, h => by
      simp only [nodeReadLetters, nodeReadLetters.nodeReadAt, expandVars_append X ws more _ h]
  | ρ, .identity q, h => by
      simp only [nodeReadLetters, nodeReadLetters.nodeReadAt, expandVars_append X ws more _ h]
  | ρ, .cup q, h => by
      simp only [nodeReadLetters, nodeReadLetters.nodeReadAt, expandVars_append X ws more _ h]
  | ρ, .cap q, h => by
      simp only [nodeReadLetters, nodeReadLetters.nodeReadAt, expandVars_append X ws more _ h]
  | _, .occ _, _ => rfl
  | _, .read _, _ => rfl
  | _, .select _, _ => rfl

end SymPlGH.Paper.Section14Record
