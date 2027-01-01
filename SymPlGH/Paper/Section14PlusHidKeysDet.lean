module

public import SymPlGH.Paper.Section14PlusHidKeysLegsP
public import SymPlGH.Paper.Section14RecordPlusDecoProgramEvents

/-!
# The keys of a detached tree from its events (Lemma 14.36)

The keys of a detached tree (`treeKeys`) are read off its events (`treeEvs`) on the stack of segments of the assembly
of its tokens (`asmEvsG`): the keys of a local tensor are one segment, joined by a join token (`keyEnc`); a corner and
an empty forest are one empty segment; a crossing adds none; the exchange at the end of the further legs of an
equality tensor joins the three segments on top, the further legs before the first (`keyEvToks`). Dropping the join
tokens and the empty marks (`keyFilter`) gives the tokens of the keys (`treeKeys_asm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The join token of the segments of keys. -/
def keyJoinTok : CToken := (8, 0, (0, false), (0, false))

/-- The mark of an empty segment of keys. -/
def keyEmptyTok : CToken := (20, 0, (0, false), (0, false))

/-- **A token of a key**: no join token and no empty mark. -/
def keyKeep (t : CToken) : Bool := t.1 != 8 && t.1 != 20

/-- The tokens of the keys in a segment. -/
def keyFilter (l : List CToken) : List CToken := l.filter keyKeep

/-- **The tokens of a list of keys as one segment**: the first key pushed, every further key pushed and joined; an
empty mark for no key. -/
def keyEnc : List CToken → List CToken
  | [] => [keyEmptyTok]
  | k :: ks => k :: ks.flatMap fun k' => [k', keyJoinTok]

/-- **A token pushed as a segment of its own**: no join and no appending token. -/
def PushTok (t : CToken) : Prop := t.1 ≠ 7 ∧ t.1 ≠ 8 ∧ t.1 ≠ 9

theorem keyEnc_asm_cons (σ : List (List CToken)) (a : List CToken) :
    ∀ ks : List CToken, (∀ k ∈ ks, PushTok k ∧ keyKeep k = true) →
      ∃ seg, (ks.flatMap fun k' => [k', keyJoinTok]).foldl asmTok (a :: σ) = seg :: σ ∧
        keyFilter seg = keyFilter a ++ ks
  | [], _ => ⟨a, by simp, by simp⟩
  | k :: ks, h => by
      obtain ⟨hp, hk⟩ := h k (by simp)
      have hstep : ([k, keyJoinTok] : List CToken).foldl asmTok (a :: σ) = (a ++ [k] ++ [keyJoinTok]) :: σ := by
        obtain ⟨h7, h8, h9⟩ := hp
        simp [asmTok, keyJoinTok, h7, h8, h9]
      obtain ⟨seg, h1, h2⟩ := keyEnc_asm_cons σ (a ++ [k] ++ [keyJoinTok]) ks (fun k' hk' => h k' (by simp [hk']))
      refine ⟨seg, ?_, ?_⟩
      · rw [List.flatMap_cons, List.foldl_append, hstep, h1]
      · rw [h2]
        have hk' : ¬k.1 = 8 ∧ ¬k.1 = 20 := by simpa [keyKeep] using hk
        simp [keyFilter, List.filter_append, List.filter_cons, hk', keyKeep, keyJoinTok]

/-- **The encoding of a list of keys is one segment** holding its tokens. -/
theorem keyEnc_asm (σ : List (List CToken)) (ks : List CToken) (h : ∀ k ∈ ks, PushTok k ∧ keyKeep k = true) :
    ∃ seg, (keyEnc ks).foldl asmTok σ = seg :: σ ∧ keyFilter seg = ks := by
  cases ks with
  | nil => exact ⟨[keyEmptyTok], by simp [keyEnc, asmTok, keyEmptyTok], by simp [keyFilter, keyKeep, keyEmptyTok]⟩
  | cons k ks =>
      obtain ⟨hp, hk⟩ := h k (by simp)
      have h0 : asmTok σ k = [k] :: σ := by
        obtain ⟨h7, h8, h9⟩ := hp
        simp [asmTok, h7, h8, h9]
      obtain ⟨seg, h1, h2⟩ := keyEnc_asm_cons σ [k] ks (fun k' hk' => h k' (by simp [hk']))
      refine ⟨seg, ?_, ?_⟩
      · rw [keyEnc, List.foldl_cons, h0, h1]
      · rw [h2]; simp [keyFilter, hk]

/-- The tokens of keys of local tensors and their legs are pushed as segments and kept. -/
theorem keyTok_push_leg (i j o : ℕ) : PushTok (keyTok (.leg i j o 0)) ∧ keyKeep (keyTok (.leg i j o 0)) = true := by
  simp [PushTok, keyKeep, keyTok]

theorem keyTok_push_occ (i j : ℕ) : PushTok (keyTok (.occ i j)) ∧ keyKeep (keyTok (.occ i j)) = true := by
  simp [PushTok, keyKeep, keyTok]

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The keys of a local tensor with legs of at most one variable are keys of legs and of the tensor.** -/
theorem occKeys_push (i j : ℕ) (u v : Word) (h1 : ∀ o a, plusVarCount (leg i j o a) ≤ 1) :
    ∀ k ∈ (occKeys leg i j u v).map keyTok, PushTok k ∧ keyKeep k = true := by
  intro k hk
  obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hk
  unfold occKeys at hkey
  rw [legKeysAt_eq leg i j h1, legKeysAt_eq leg i j h1] at hkey
  simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at hkey
  rcases hkey with (⟨p, -, hp⟩ | rfl) | ⟨p, -, hp⟩
  · split_ifs at hp
    · simp only [List.mem_singleton] at hp; subst hp; exact keyTok_push_leg _ _ _
    · simp at hp
  · exact keyTok_push_occ _ _
  · split_ifs at hp
    · simp only [List.mem_singleton] at hp; subst hp; exact keyTok_push_leg _ _ _
    · simp at hp

variable (ws : WordProgram) (i : ℕ) (s : Bool)

/-- **The tokens of the keys of an event at the counter `j`** on the stack of segments: the keys of the local tensor
of an equality tensor of three legs and of a listed readout as one segment, an empty segment at a corner and at an
empty forest, nothing at a crossing, and the two joins of the exchange. -/
def keyEvToks (j : ℕ) : Ev → Option (List CToken)
  | .dup => some (keyEnc ((occKeys leg i j [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false]).map keyTok))
  | .rd k _ _ => some (keyEnc ((occKeys leg i j [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))).map keyTok))
  | .corner => some [keyEmptyTok]
  | .empty => some [keyEmptyTok]
  | .swap => some [keyJoinTok, keyJoinTok]
  | _ => some []

variable (h1 : ∀ j o a, plusVarCount (leg i j o a) ≤ 1)
include h1

mutual
/-- **The events of a detached tree put the tokens of its keys on the stack as one segment.** -/
theorem treeKeys_asm : ∀ (t : RTree) (j : ℕ) (σ : List (List CToken)),
    ∃ seg, asmEvsG (keyEvToks Cat leg i s) j σ (treeEvs t) = some (seg :: σ, (treeKeys Cat leg i s t j).2) ∧
      keyFilter seg = (treeKeys Cat leg i s t j).1.map keyTok
  | .equality cs, j, σ => by
      rw [treeEvs, treeKeys]
      exact forestKeys_asm cs j σ
  | .crossing _ p inv c, j, σ => by
      obtain ⟨seg, h2, h3⟩ := treeKeys_asm c j σ
      refine ⟨seg, ?_, ?_⟩
      · rw [treeEvs, List.cons_append, asmEvsG]
        simp only [keyEvToks, Option.bind_some, evCost, Nat.add_zero, evAsm, Ev.isSwap, List.foldl_nil,
          Bool.false_eq_true, ↓reduceIte]
        rw [asmEvsG_append, h2]
        simp [asmEvsG, keyEvToks, evCost, evAsm, Ev.isSwap, treeKeys]
      · rw [h3, treeKeys]
  | .readout _ k p d, j, σ => by
      obtain ⟨seg, h2, h3⟩ := keyEnc_asm σ _ (occKeys_push leg i j [Cat.colourLetter s false]
        (Cat.wl (Cat.readoutWire s k)) (h1 j))
      refine ⟨seg, ?_, ?_⟩
      · simp [treeEvs, asmEvsG, keyEvToks, evAsm, Ev.isSwap, h2, evCost, treeKeys, Nat.add_assoc]
      · rw [h3, treeKeys]
  | .corner _, j, σ => by
      refine ⟨[keyEmptyTok], ?_, ?_⟩
      · simp [treeEvs, asmEvsG, keyEvToks, evAsm, Ev.isSwap, asmTok, keyEmptyTok, evCost, treeKeys]
      · simp [keyFilter, keyKeep, keyEmptyTok, treeKeys]

/-- **The events of the further legs of an equality tensor put the tokens of their keys on the stack as one
segment.** -/
theorem forestKeys_asm : ∀ (cs : RForest) (j : ℕ) (σ : List (List CToken)),
    ∃ seg, asmEvsG (keyEvToks Cat leg i s) j σ (forestEvs cs) = some (seg :: σ, (forestKeys Cat leg i s cs j).2) ∧
      keyFilter seg = (forestKeys Cat leg i s cs j).1.map keyTok
  | .nil, j, σ => by
      refine ⟨[keyEmptyTok], ?_, ?_⟩
      · simp [forestEvs, asmEvsG, keyEvToks, evAsm, Ev.isSwap, asmTok, keyEmptyTok, evCost, forestKeys]
      · simp [keyFilter, keyKeep, keyEmptyTok, forestKeys]
  | .cons t .nil, j, σ => by
      rw [forestEvs, forestKeys]
      exact treeKeys_asm t j σ
  | .cons t (.cons u rest), j, σ => by
      obtain ⟨sD, hD1, hD2⟩ := keyEnc_asm σ _ (occKeys_push leg i j [Cat.colourLetter s false]
        [Cat.colourLetter s false, Cat.colourLetter s false] (h1 j))
      obtain ⟨sT, hT1, hT2⟩ := treeKeys_asm t (j + 1) (sD :: σ)
      obtain ⟨sF, hF1, hF2⟩ := forestKeys_asm (.cons u rest) (treeKeys Cat leg i s t (j + 1)).2 (sT :: sD :: σ)
      refine ⟨sD ++ (sF ++ sT ++ [keyJoinTok]) ++ [keyJoinTok], ?_, ?_⟩
      · rw [forestEvs, List.cons_append, List.cons_append, asmEvsG]
        simp only [keyEvToks, Option.bind_some, evCost, evAsm, Ev.isSwap, Bool.false_eq_true, ↓reduceIte, hD1]
        rw [List.append_assoc, asmEvsG_append, hT1, Option.bind_some, asmEvsG_append, hF1, Option.bind_some]
        simp [asmEvsG, keyEvToks, evAsm, Ev.isSwap, swapTop, asmTok, keyJoinTok, evCost, forestKeys]
      · rw [forestKeys]
        simp only [List.map_append, keyFilter, List.filter_append] at hD2 hT2 hF2 ⊢
        rw [hD2, hT2, hF2]
        simp [keyKeep, keyJoinTok]
        all_goals (try (intro h; cases h))
end

end SymPlGH.Paper.Section14Record
