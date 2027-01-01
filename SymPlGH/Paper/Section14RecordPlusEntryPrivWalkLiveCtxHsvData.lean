module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareSorts
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnData
public import SymPlGH.Paper.Section14RecordPlusEntryValuesBendData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxNodeData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurns
public import SymPlGH.Paper.Section14RecordPlusEntryTurnFit

/-!
# The datum of a turn coordinate at the word node of its letter (Section 14.10, Lemma 14.47; Lemma 14.37)

When the turn coordinates of an expression are numbered leaf by leaf at the letters satisfying `U` (`TurnsIn`) and
every word node has one datum per turn slot, the datum at a turn coordinate carried by a letter satisfying `U` is the
datum of the word node of that letter at the place of the coordinate among its turn slots
(`turnDataL_at_turnsIn`, `turnDataL_at_node`). The value of a leaf of an island core is a concatenation of references
to nodes of one letter (`leafSelC`), and the value of a strip reads a node forwards and backwards (`stripSelN`); the
data of both are the members with the typed letters of the nodes read (`selDataL_catAll_refs`, `selDataL_stripSelN`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The letters of a leaf -/

section Leaf

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The letter carrying a turn slot of a leaf is a letter of that leaf.** -/
theorem leafTurn_fst {o : ℕ} {e : CExpr R₀.signature} {x : ℕ × ℕ} {i : ℕ} (h : LeafTurn ws tabTurns o e x i) : x.1 = o := by
  have hmem : ∀ (L : List ((ℕ × ℕ) × Bool)), (∀ z ∈ L, z.1.1 = o) → i < L.length → (L.getD i letDflt).1.1 = o :=
    fun L hL hi => by
      rw [List.getD_eq_getElem _ _ hi]
      exact hL _ (List.getElem_mem hi)
  rcases h with ⟨q, rfl, hi, rfl⟩ | ⟨q, rfl, hi, rfl⟩ | ⟨l, s, t, p, rfl, -, rfl, -⟩
  · refine hmem _ (fun z hz => ?_) hi
    simp only [runTgt, lettersAt, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse] at hz
    rcases hz with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> rfl
  · refine hmem _ (fun z hz => ?_) hi
    simp only [runSrc, lettersAt, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse] at hz
    rcases hz with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> rfl
  · rfl

end Leaf

/-! ## The datum at a turn coordinate -/

section Data

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (P : DecoProgram) (U : ℕ × ℕ → Prop)

/-- **The datum at a turn coordinate carried by a letter satisfying `U` is the datum of the word node of its letter**
at the place of the coordinate, when every word node has one datum per turn slot and the turn coordinates are numbered
leaf by leaf at the letters satisfying `U`. -/
theorem turnDataL_at_turnsIn :
    ∀ (c : CExpr R₀.signature) (off tb o : ℕ),
      (∀ e ∈ wordNodesFrom c off o, (nodeData T lo tl hreaders₀ turns lifts P e).length =
        nTurns X ws letterCup e.2.2) →
      TurnsIn X ws letterCup tabTurns U c tb o →
      ∀ (x : ℕ × ℕ) (k : ℕ), (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o → U x →
        k < tb + nTurns X ws letterCup c ∧ ∃ e ∈ wordNodesFrom c off o, ∃ i, i < nTurns X ws letterCup e.2.2 ∧
          (turnDataL T lo tl hreaders₀ turns lifts P c off)[k - tb]? =
            (nodeData T lo tl hreaders₀ turns lifts P e)[i]? ∧ LeafTurn ws tabTurns e.2.1 e.2.2 x i
  | .comp f g, off, tb, o, hfit, hT, x, k, hm, hu => by
      obtain ⟨hTf, hTg⟩ := hT
      simp only [turnLetters, List.mem_append] at hm
      have hlf := length_turnDataL T lo tl hreaders₀ X ws letterCup turns lifts P f off o
        (fun e he => hfit e (List.mem_append_left _ he))
      have hd : turnDataL T lo tl hreaders₀ turns lifts P (.comp f g) off =
          turnDataL T lo tl hreaders₀ turns lifts P f off ++
            turnDataL T lo tl hreaders₀ turns lifts P g (off + nWord f) := rfl
      rw [hd, SymPlGH.Evaluation.Odd.Record.nTurns_comp]
      rcases hm with hm | hm
      · have h0 := le_of_mem_turnLetters X ws letterCup tabTurns f tb o x k hm
        obtain ⟨h1, e, he, i, hi, hdi, hl⟩ := turnDataL_at_turnsIn f off tb o
          (fun e he => hfit e (List.mem_append_left _ he)) hTf x k hm hu
        refine ⟨by omega, e, List.mem_append_left _ he, i, hi, ?_, hl⟩
        rw [List.getElem?_append_left (by omega)]
        exact hdi
      · have h0 := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x k hm
        obtain ⟨h1, e, he, i, hi, hdi, hl⟩ := turnDataL_at_turnsIn g (off + nWord f) _ (o + leafCount f)
          (fun e he => hfit e (List.mem_append_right _ he)) hTg x k hm hu
        refine ⟨by omega, e, List.mem_append_right _ he, i, hi, ?_, hl⟩
        rw [List.getElem?_append_right (by omega), hlf, show k - tb - nTurns X ws letterCup f =
          k - (tb + nTurns X ws letterCup f) by omega]
        exact hdi
  | .tensor f g, off, tb, o, hfit, hT, x, k, hm, hu => by
      obtain ⟨hTf, hTg⟩ := hT
      simp only [turnLetters, List.mem_append] at hm
      have hlf := length_turnDataL T lo tl hreaders₀ X ws letterCup turns lifts P f off o
        (fun e he => hfit e (List.mem_append_left _ he))
      have hd : turnDataL T lo tl hreaders₀ turns lifts P (.tensor f g) off =
          turnDataL T lo tl hreaders₀ turns lifts P f off ++
            turnDataL T lo tl hreaders₀ turns lifts P g (off + nWord f) := rfl
      rw [hd, SymPlGH.Evaluation.Odd.Record.nTurns_tensor]
      rcases hm with hm | hm
      · have h0 := le_of_mem_turnLetters X ws letterCup tabTurns f tb o x k hm
        obtain ⟨h1, e, he, i, hi, hdi, hl⟩ := turnDataL_at_turnsIn f off tb o
          (fun e he => hfit e (List.mem_append_left _ he)) hTf x k hm hu
        refine ⟨by omega, e, List.mem_append_left _ he, i, hi, ?_, hl⟩
        rw [List.getElem?_append_left (by omega)]
        exact hdi
      · have h0 := le_of_mem_turnLetters X ws letterCup tabTurns g _ _ x k hm
        obtain ⟨h1, e, he, i, hi, hdi, hl⟩ := turnDataL_at_turnsIn g (off + nWord f) _ (o + leafCount f)
          (fun e he => hfit e (List.mem_append_right _ he)) hTg x k hm hu
        refine ⟨by omega, e, List.mem_append_right _ he, i, hi, ?_, hl⟩
        rw [List.getElem?_append_right (by omega), hlf, show k - tb - nTurns X ws letterCup f =
          k - (tb + nTurns X ws letterCup f) by omega]
        exact hdi
  | .cup q, off, tb, o, _, hT, x, k, hm, hu => by
      have hb : k < tb + nTurns X ws letterCup (.cup q) := hT x k hm hu
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, rfl, rfl⟩ := hm
      exact ⟨hb, (off, o, .cup q), by simp [wordNodesFrom], i,
        (by show i < nTurns X ws letterCup (.cup q); omega), by
        rw [show tb + i - tb = i by omega]; rfl, Or.inl ⟨q, rfl, hi, rfl⟩⟩
  | .cap q, off, tb, o, _, hT, x, k, hm, hu => by
      have hb : k < tb + nTurns X ws letterCup (.cap q) := hT x k hm hu
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, rfl, rfl⟩ := hm
      exact ⟨hb, (off, o, .cap q), by simp [wordNodesFrom], i,
        (by show i < nTurns X ws letterCup (.cap q); omega), by
        rw [show tb + i - tb = i by omega]; rfl, Or.inr (Or.inl ⟨q, rfl, hi, rfl⟩)⟩
  | .table l s t, off, tb, o, _, hT, x, k, hm, hu => by
      have hb : k < tb + nTurns X ws letterCup (.table l s t) := hT x k hm hu
      simp only [turnLetters, List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨p, hp, rfl, rfl⟩ := hm
      exact ⟨hb, (off, o, .table l s t), by simp [wordNodesFrom], p.2,
        (by show p.2 < nTurns X ws letterCup (.table l s t); omega), by
        rw [show tb + p.2 - tb = p.2 by omega]; rfl, Or.inr (Or.inr ⟨l, s, t, p, rfl, hp, rfl, rfl⟩)⟩
  | .identity _, _, _, _, _, _, _, _, hm, _ => by simp [turnLetters] at hm
  | .occ _, _, _, _, _, _, _, _, hm, _ => by simp [turnLetters] at hm
  | .read _, _, _, _, _, _, _, _, hm, _ => by simp [turnLetters] at hm
  | .select _, _, _, _, _, _, _, _, hm, _ => by simp [turnLetters] at hm

/-- **The datum at a turn coordinate carried by a letter of a given word node** is the datum of that word node at the
place of the coordinate among its turn slots. -/
theorem turnDataL_at_node (c : CExpr R₀.signature)
    (hfit : ∀ e ∈ wordNodesFrom c 0 0, (nodeData T lo tl hreaders₀ turns lifts P e).length =
      nTurns X ws letterCup e.2.2)
    (hT : TurnsIn X ws letterCup tabTurns U c 0 0) {off o : ℕ} {J : CExpr R₀.signature}
    (hoff : (off, o, J) ∈ wordNodesFrom c 0 0) {j m : ℕ}
    (hm : ((o, j), m) ∈ turnLetters X ws letterCup tabTurns c 0 0) (hu : U (o, j)) :
    ∃ i, i < nTurns X ws letterCup J ∧
      (turnDataL T lo tl hreaders₀ turns lifts P c 0)[m]? =
        (nodeData T lo tl hreaders₀ turns lifts P (off, o, J))[i]? ∧ LeafTurn ws tabTurns o J (o, j) i := by
  obtain ⟨-, e, he, i, hi, hdi, hl⟩ := turnDataL_at_turnsIn T lo tl hreaders₀ X ws letterCup tabTurns turns lifts P U
    c 0 0 0 hfit hT _ m hm hu
  have h1 : (o, j).1 = e.2.1 := leafTurn_fst ws tabTurns hl
  simp only at h1
  obtain ⟨k₁, o₁, J₁⟩ := e
  simp only at h1 hi hdi hl
  subst h1
  obtain ⟨rfl, rfl⟩ := fst_eq_of_mem_wordNodesFrom c 0 0 he hoff
  exact ⟨i, hi, by simpa using hdi, hl⟩

/-! ## The data of the values of the island entries -/

theorem decoSel_map_catAll {G G' : Type} (f : G → G') :
    ∀ xs : List (DecoSel R₀ G), (DecoSel.catAll xs).map f = DecoSel.catAll (xs.map (DecoSel.map f))
  | [] => rfl
  | x :: xs => by
      simp only [DecoSel.catAll, DecoSel.map, List.map_cons, decoSel_map_catAll f xs]

/-- **The data of a concatenation of references to nodes of one letter**: the datum `n` is the member of the
reference `n` with a typed letter carrying the label and the decorations of the letter of its node. -/
theorem selDataL_catAll_refs (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) :
    ∀ (rs : List (ℕ × ℕ × Bool)) (ls : List H) (n : ℕ) (hn : n < rs.length), (∀ r ∈ rs, P.len r.1 = 1) →
      ∃ t, (selDataL T lo tl hreaders₀ P (DecoSel.catAll (rs.map fun r => .ref r.1 r.2.1 r.2.2)) ls)[n]? =
          some (.inl (rs[n].2.1, t)) ∧
        t.2.1 = ((decoWordAt P rs[n].1 rs[n].2.2).getD 0 portDflt).2.1 ∧
        t.2.2.map (decoOfAddr H P) = ((decoWordAt P rs[n].1 rs[n].2.2).getD 0 portDflt).2.2
  | [], _, n, hn, _ => absurd hn (by simp)
  | r :: rs, ls, n, hn, h1 => by
      have hr : P.len r.1 = 1 := h1 r (List.mem_cons_self ..)
      have hl1 := length_selDataL_ref T lo tl hreaders₀ hmate hdual P r.1 r.2.1 r.2.2 ls
      rw [hr] at hl1
      show ∃ t, (selDataL T lo tl hreaders₀ P (.ref r.1 r.2.1 r.2.2) ls ++
        selDataL T lo tl hreaders₀ P (DecoSel.catAll (rs.map fun r => .ref r.1 r.2.1 r.2.2))
          (ls.drop (decoSelLetters lo P (DecoSel.ref r.1 r.2.1 r.2.2 : DecoSel R₀ ℕ)).length))[n]? = _ ∧ _ ∧ _
      cases n with
      | zero =>
          rw [List.getElem?_append_left (by omega)]
          exact selDataL_ref_getElem T lo tl hreaders₀ hmate hdual P r.1 r.2.1 r.2.2 ls (by omega)
      | succ n =>
          rw [List.getElem?_append_right (by omega), hl1, show n + 1 - 1 = n by omega]
          exact selDataL_catAll_refs hmate hdual rs _ n (by simpa using hn)
            (fun r' hr' => h1 r' (List.mem_cons_of_mem _ hr'))

/-- The entry `n` of the blocks of four of a range. -/
theorem getElem?_flatMap_range_four {α : Type} (g : ℕ → List α) (hg : ∀ k, (g k).length = 4) :
    ∀ (N n : ℕ), n < 4 * N → ((List.range N).flatMap g)[n]? = (g (n / 4))[n % 4]?
  | 0, n, hn => absurd hn (by omega)
  | N + 1, n, hn => by
      have hlen : ((List.range N).flatMap g).length = 4 * N := by
        rw [List.length_flatMap]
        simp only [hg, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
        omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases h : n < 4 * N
      · rw [List.getElem?_append_left (by omega)]
        exact getElem?_flatMap_range_four g hg N n h
      · rw [List.getElem?_append_right (by omega), hlen, show n / 4 = N by omega]
        congr 1
        omega

/-- **The letter of a node of one letter read in either orientation** carries the label and the decorations of that
letter. -/
theorem decoWordAt_single_snd {j : ℕ} {t₀ : DecoLetter} (h : P.word j = [t₀]) (b : Bool) :
    ((decoWordAt P j b).getD 0 portDflt).2 = t₀.2 := by
  cases b <;> simp [decoWordAt, h, DecoLetter.dual]

/-- **The letter `p` of a node read in either orientation at the place of `p` in that orientation** carries the label
and the decorations of the letter `p` of the node. -/
theorem decoWordAt_snd_place {j : ℕ} {p : ℕ} (hp : p < P.len j) :
    ((decoWordAt P j true).getD p portDflt).2 = ((P.word j).getD p portDflt).2 ∧
      ((decoWordAt P j false).getD (P.len j - 1 - p) portDflt).2 = ((P.word j).getD p portDflt).2 := by
  have hp' : p < (P.word j).length := hp
  have hlen : P.len j = (P.word j).length := rfl
  refine ⟨by simp [decoWordAt], ?_⟩
  simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte]
  have hl : P.len j - 1 - p < ((P.word j).reverse.map DecoLetter.dual).length := by
    simp only [List.length_map, List.length_reverse]; omega
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hp', List.getElem_map, List.getElem_reverse]
  simp only [DecoLetter.dual]
  congr 3
  show (P.word j).length - 1 - (P.len j - 1 - p) = p
  have : P.len j = (P.word j).length := rfl
  omega

/-- **The data of the value of a strip**: at a slot below the length `K` of the node read, the member with the typed
letter of the node read forwards at the slot; at a slot `K + p'` the typed letter of the node read backwards at `p'`. -/
theorem selDataL_stripSelN (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {j : ℕ} (hK : P.len j ≠ 0) (M : ℕ) (ls : List H) {i : ℕ} (hi : i < P.len j + P.len j) :
    ∃ t, (selDataL T lo tl hreaders₀ P (stripSelN (P.len j) j M) ls)[i]? = some (.inl (M, t)) ∧
      t.2.1 = ((decoWordAt P j (decide (i < P.len j))).getD (if i < P.len j then i else i - P.len j) portDflt).2.1 ∧
      t.2.2.map (decoOfAddr H P) =
        ((decoWordAt P j (decide (i < P.len j))).getD (if i < P.len j then i else i - P.len j) portDflt).2.2 := by
  have hl1 := length_selDataL_ref T lo tl hreaders₀ hmate hdual P j M true ls
  set ls' := ls.drop (decoSelLetters lo P (DecoSel.cat (DecoSel.ref j M true) (DecoSel.lit [])
    : DecoSel R₀ ℕ)).length
  have hl2 := length_selDataL_ref T lo tl hreaders₀ hmate hdual P j M false ls'
  have hS : (stripSelN (P.len j) j M : DecoSel R₀ ℕ) =
      .cat (.cat (.ref j M true) (.lit [])) (.cat (.ref j M false) (.lit [])) := by
    unfold stripSelN; rw [if_neg hK]
  rw [hS]
  show ∃ t, ((selDataL T lo tl hreaders₀ P (.ref j M true) ls ++
      selDataL T lo tl hreaders₀ P (.lit [])
        (ls.drop (decoSelLetters lo P (DecoSel.ref j M true : DecoSel R₀ ℕ)).length)) ++
    (selDataL T lo tl hreaders₀ P (.ref j M false) ls' ++
      selDataL T lo tl hreaders₀ P (.lit [])
        (ls'.drop (decoSelLetters lo P (DecoSel.ref j M false : DecoSel R₀ ℕ)).length)))[i]? = _ ∧ _ ∧ _
  by_cases h : i < P.len j
  · simp only [h, decide_true, ↓reduceIte]
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left (by omega)]
    exact selDataL_ref_getElem T lo tl hreaders₀ hmate hdual P j M true ls (by omega)
  · simp only [h, decide_false, ↓reduceIte]
    have hlit : (selDataL T lo tl hreaders₀ P (.lit [])
        (ls.drop (decoSelLetters lo P (DecoSel.ref j M true : DecoSel R₀ ℕ)).length)).length = 0 := by
      simp [selDataL, LiftedLetters.selWordL]
    rw [List.getElem?_append_right (by simp only [List.length_append]; omega)]
    simp only [List.length_append, hl1, hlit, Nat.add_zero]
    rw [List.getElem?_append_left (by omega)]
    exact selDataL_ref_getElem T lo tl hreaders₀ hmate hdual P j M false ls' (i := i - P.len j) (by omega)

end Data

end SymPlGH.Paper.Section14Record
