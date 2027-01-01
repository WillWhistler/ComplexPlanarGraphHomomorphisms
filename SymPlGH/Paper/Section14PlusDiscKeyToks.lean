module

public import SymPlGH.Paper.Section14PlusHidKeyTok
public import SymPlGH.Paper.Section14PlusRotKeys
public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeSpec

/-!
# The tokens of the keys of the local tensors, with legs of at most one variable (Lemma 14.36)

Where the piece on every leg has at most one variable (a selection of one letter, a reader, or an identity), the keys
of a word of legs are read off a test of the legs (`VarLegs`): the key of the leg `o` is present exactly where the test
holds. So the tokens of the keys of a local tensor with its legs (`occKeyToks`, `occKeys_toks`) and of a local tensor of
the map of a rotated form (`rotOccKeyToks`) are lists computed from the words and the test, and every such token has a
first entry below `5` (`KeysLow`).

The keys of a detached tree (`treeKeys`) list the equality tensor of three legs of a forest, then the keys of its further
subtrees, then those of its first subtree. They are assembled on a stack of segments from the events of the tree
(`asmEvsG`): an event pushes the keys of its local tensor as one segment (the keys joined by the token `8` of a join,
`joinToks`), an empty subtree pushes a segment of the token `10`, and the join of an equality tensor exchanges the two
segments on top and joins the three segments on top (`treeEvToks`). Dropping the tokens with a first entry of at least
`5` leaves the tokens of the keys (`asmEvsG_treeKeys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Paper.Section14Composite

/-! ## Legs of at most one variable -/

section Legs

variable {P : PlusData} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (has : ℕ → ℕ → ℕ → Letter → Bool)

/-- **The pieces on the legs have at most one variable, present where the test `has` holds.** -/
def VarLegs : Prop := ∀ i j o a, plusVarCount (leg i j o a) = if has i j o a then 1 else 0

/-- The tokens of the keys of the legs of a word of the local tensor `j` of the node `i`, from the leg `offset` on. -/
def legKeyToks (i j : ℕ) : ℕ → Word → List CToken
  | _, [] => []
  | offset, a :: rest => (if has i j offset a then [keyTok (.leg i j offset 0)] else []) ++ legKeyToks i j (offset + 1) rest

/-- The tokens of the keys of a local tensor with its legs. -/
def occKeyToks (i j : ℕ) (u v : Word) : List CToken :=
  legKeyToks has i j 0 u ++ [keyTok (.occ i j)] ++ legKeyToks has i j u.length v

/-- The tokens of the keys of the legs of a word of a local tensor of the map of a rotated form. -/
def rotLegKeyToks (i j : ℕ) : ℕ → Word → List CToken
  | _, [] => []
  | offset, a :: rest =>
      (if has i j offset a then [keyTok (.rot i j (some (offset, 0)))] else []) ++ rotLegKeyToks i j (offset + 1) rest

/-- The tokens of the keys of a local tensor of the map of a rotated form with its legs. -/
def rotOccKeyToks (i j : ℕ) (u v : Word) : List CToken :=
  rotLegKeyToks has i j 0 u ++ [keyTok (.rot i j none)] ++ rotLegKeyToks has i j u.length v

variable {leg has}

theorem range_of_varLegs (h : VarLegs leg has) (i j o : ℕ) (a : Letter) :
    List.range (plusVarCount (leg i j o a)) = if has i j o a then [0] else [] := by
  rw [h]; split_ifs <;> rfl

theorem legKeysAt_toks (h : VarLegs leg has) (i j : ℕ) : ∀ (offset : ℕ) (w : Word),
    (legKeysAt leg i j offset w).map keyTok = legKeyToks has i j offset w
  | _, [] => rfl
  | offset, a :: rest => by
      rw [legKeysAt, legKeyToks, List.map_append, legKeysAt_toks h i j (offset + 1) rest, range_of_varLegs h]
      split_ifs <;> rfl

/-- **The tokens of the keys of a local tensor with its legs.** -/
theorem occKeys_toks (h : VarLegs leg has) (i j : ℕ) (u v : Word) :
    (occKeys leg i j u v).map keyTok = occKeyToks has i j u v := by
  simp only [occKeys, occKeyToks, List.map_append, legKeysAt_toks h]
  rfl

theorem rotLegKeysAt_toks (h : VarLegs leg has) (i j : ℕ) : ∀ (offset : ℕ) (w : Word),
    (rotLegKeysAt leg i j offset w).map keyTok = rotLegKeyToks has i j offset w
  | _, [] => rfl
  | offset, a :: rest => by
      rw [rotLegKeysAt, rotLegKeyToks, List.map_append, rotLegKeysAt_toks h i j (offset + 1) rest,
        range_of_varLegs h]
      split_ifs <;> rfl

/-- **The tokens of the keys of a local tensor of the map of a rotated form with its legs.** -/
theorem rotOccKeys_toks (h : VarLegs leg has) (i j : ℕ) (u v : Word) :
    (rotOccKeys leg i j u v).map keyTok = rotOccKeyToks has i j u v := by
  simp only [rotOccKeys, rotOccKeyToks, List.map_append, rotLegKeysAt_toks h]
  rfl

end Legs

/-! ## Tokens with a first entry below `5` -/

/-- **Every token has a first entry below `5`** (the tokens of keys with no second variable on a leg). -/
def KeysLow (l : List CToken) : Prop := ∀ x ∈ l, x.1 < 5

theorem keysLow_append {l l' : List CToken} (h : KeysLow l) (h' : KeysLow l') : KeysLow (l ++ l') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem keysLow_nil : KeysLow [] := fun _ hx => by cases hx

theorem keysLow_keyTok_leg (i j o : ℕ) : (keyTok (.leg i j o 0)).1 < 5 := by simp [keyTok]

section Low

variable (has : ℕ → ℕ → ℕ → Letter → Bool)

theorem keysLow_legKeyToks (i j : ℕ) : ∀ (offset : ℕ) (w : Word), KeysLow (legKeyToks has i j offset w)
  | _, [] => keysLow_nil
  | offset, a :: rest => by
      rw [legKeyToks]
      refine keysLow_append ?_ (keysLow_legKeyToks i j (offset + 1) rest)
      split_ifs
      · intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp [keyTok]
      · exact keysLow_nil

theorem keysLow_occKeyToks (i j : ℕ) (u v : Word) : KeysLow (occKeyToks has i j u v) := by
  refine keysLow_append (keysLow_append (keysLow_legKeyToks has i j 0 u) ?_) (keysLow_legKeyToks has i j _ v)
  intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp [keyTok]

end Low

/-! ## The assembly of segments -/

/-- The token of a join of the two segments on top (the first entry `8`). -/
def joinTok : CToken := (8, 0, (0, false), (0, false))

/-- The token of an empty segment (the first entry `10`). -/
def emptyTok : CToken := (10, 0, (0, false), (0, false))

/-- **The tokens of one segment**: its first token pushed, every further token pushed and joined; a segment of the
token `10` where there is none. -/
def joinToks : List CToken → List CToken
  | [] => [emptyTok]
  | x :: rest => x :: rest.flatMap fun y => [y, joinTok]

/-- The tokens with a first entry below `5`. -/
def lowToks (l : List CToken) : List CToken := l.filter fun x => decide (x.1 < 5)

theorem lowToks_append (l l' : List CToken) : lowToks (l ++ l') = lowToks l ++ lowToks l' := List.filter_append ..

theorem lowToks_of_low {l : List CToken} (h : KeysLow l) : lowToks l = l := by
  unfold lowToks
  rw [List.filter_eq_self]
  intro x hx
  simpa using h x hx

theorem asmTok_low (σ : List (List CToken)) {x : CToken} (hx : x.1 < 5) : asmTok σ x = [x] :: σ := by
  unfold asmTok
  rw [if_neg (by omega), if_neg (by omega)]

theorem asmTok_join (a b : List CToken) (σ : List (List CToken)) :
    asmTok (b :: a :: σ) joinTok = (a ++ b ++ [joinTok]) :: σ := by
  simp [asmTok, joinTok]

theorem foldl_joinToks_rest (σ : List (List CToken)) : ∀ (seg rest : List CToken), KeysLow rest →
    (rest.flatMap fun y => [y, joinTok]).foldl asmTok (seg :: σ) = (seg ++ rest.flatMap fun y => [y, joinTok]) :: σ
  | seg, [], _ => by simp
  | seg, y :: rest, h => by
      have hy : y.1 < 5 := h y (by simp)
      rw [List.flatMap_cons, List.foldl_append]
      have e : [y, joinTok].foldl asmTok (seg :: σ) = (seg ++ [y, joinTok]) :: σ := by
        simp only [List.foldl_cons, List.foldl_nil]
        rw [asmTok_low _ hy, asmTok_join]
        simp
      rw [e, foldl_joinToks_rest σ _ rest (fun x hx => h x (by simp [hx]))]
      simp

theorem lowToks_flatMap_join : ∀ rest : List CToken, KeysLow rest →
    lowToks (rest.flatMap fun y => [y, joinTok]) = rest
  | [], _ => rfl
  | y :: rest, h => by
      have hy : y.1 < 5 := h y (by simp)
      rw [List.flatMap_cons, lowToks_append, lowToks_flatMap_join rest (fun z hz => h z (by simp [hz]))]
      simp [lowToks, hy, joinTok]

/-- **The tokens of one segment push one segment**, whose tokens below `5` are the given ones. -/
theorem foldl_joinToks (σ : List (List CToken)) (l : List CToken) (h : KeysLow l) :
    ∃ seg, (joinToks l).foldl asmTok σ = seg :: σ ∧ lowToks seg = l := by
  cases l with
  | nil => exact ⟨[emptyTok], by simp [joinToks, asmTok, emptyTok], by simp [lowToks, emptyTok]⟩
  | cons x rest =>
      have hx : x.1 < 5 := h x (by simp)
      have hr : KeysLow rest := fun y hy => h y (by simp [hy])
      refine ⟨x :: rest.flatMap fun y => [y, joinTok], ?_, ?_⟩
      · rw [joinToks, List.foldl_cons, asmTok_low _ hx, foldl_joinToks_rest σ [x] rest hr]
        rfl
      · have e : (x :: rest.flatMap fun y => [y, joinTok]) = [x] ++ rest.flatMap fun y => [y, joinTok] := rfl
        rw [e, lowToks_append, lowToks_flatMap_join rest hr]
        simp [lowToks, hx]

/-! ## The keys of a detached tree -/

section Tree

variable {P : PlusData} (Cat : PlusCatalogue P) (has : ℕ → ℕ → ℕ → Letter → Bool)

/-- **The tokens of an event of a detached tree** of the side `s` at the node `i`, at the counter `j`. -/
def treeEvToks (i : ℕ) (s : Bool) (j : ℕ) : Ev → List CToken
  | .dup => joinToks (occKeyToks has i j [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false])
  | .rd k _ _ => joinToks (occKeyToks has i j [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
  | .corner => [emptyTok]
  | .empty => [emptyTok]
  | .swap => [joinTok, joinTok]
  | _ => []

variable {Cat has} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

theorem asmEvsG_cons_of (F : ℕ → Ev → Option (List CToken)) (j : ℕ) (σ : List (List CToken)) (e : Ev)
    (es : List Ev) {t : List CToken} (h : F j e = some t) :
    asmEvsG F j σ (e :: es) = asmEvsG F (j + evCost e) (evAsm e t σ) es := by
  rw [asmEvsG, h, Option.bind_some]

theorem evAsm_nonswap (e : Ev) (t : List CToken) (σ : List (List CToken)) (he : e.isSwap = false) :
    evAsm e t σ = t.foldl asmTok σ := by
  simp [evAsm, he]

mutual
/-- **The events of a detached tree push one segment**, whose tokens below `5` are the tokens of its keys. -/
theorem asmEvsG_treeKeys (hv : VarLegs leg has) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (σ : List (List CToken)), ∃ seg,
      asmEvsG (fun c e => some (treeEvToks Cat has i s c e)) j σ (treeEvs t) =
          some (seg :: σ, (treeKeys Cat leg i s t j).2) ∧
        lowToks seg = (treeKeys Cat leg i s t j).1.map keyTok
  | .equality cs, j, σ => by
      rw [treeEvs, treeKeys]
      exact asmEvsG_forestKeys hv i s cs j σ
  | .crossing _ p inv c, j, σ => by
      obtain ⟨seg, h1, h2⟩ := asmEvsG_treeKeys hv i s c j σ
      refine ⟨seg, ?_, h2⟩
      rw [treeEvs, List.cons_append, asmEvsG_cons_of _ _ _ _ _ (t := []) rfl]
      have e0 : evAsm (Ev.xpre p inv) [] σ = σ := rfl
      have e1 : j + evCost (Ev.xpre p inv) = j := rfl
      rw [e0, e1, asmEvsG_append, h1, Option.bind_some, asmEvsG_cons_of _ _ _ _ _ (t := []) rfl]
      rfl
  | .readout _ k p d, j, σ => by
      obtain ⟨seg, h1, h2⟩ := foldl_joinToks σ _ (keysLow_occKeyToks has i j [Cat.colourLetter s false]
        (Cat.wl (Cat.readoutWire s k)))
      refine ⟨seg, ?_, ?_⟩
      · simp only [treeEvs, asmEvsG, Option.bind_some, treeEvToks, evCost]
        rw [evAsm_nonswap _ _ _ rfl, h1]
        simp [treeKeys, Nat.add_assoc]
      · rw [h2, treeKeys, occKeys_toks hv]
  | .corner _, j, σ => by
      refine ⟨[emptyTok], ?_, ?_⟩
      · simp [treeEvs, asmEvsG, treeEvToks, evCost, evAsm, Ev.isSwap, asmTok, emptyTok, treeKeys]
      · simp [lowToks, emptyTok, treeKeys]

theorem asmEvsG_forestKeys (hv : VarLegs leg has) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (σ : List (List CToken)), ∃ seg,
      asmEvsG (fun c e => some (treeEvToks Cat has i s c e)) j σ (forestEvs cs) =
          some (seg :: σ, (forestKeys Cat leg i s cs j).2) ∧
        lowToks seg = (forestKeys Cat leg i s cs j).1.map keyTok
  | .nil, j, σ => by
      refine ⟨[emptyTok], ?_, ?_⟩
      · simp [forestEvs, asmEvsG, treeEvToks, evCost, evAsm, Ev.isSwap, asmTok, emptyTok, forestKeys]
      · simp [lowToks, emptyTok, forestKeys]
  | .cons t .nil, j, σ => by
      rw [forestEvs, forestKeys]
      exact asmEvsG_treeKeys hv i s t j σ
  | .cons t (.cons u rest), j, σ => by
      obtain ⟨E, hE1, hE2⟩ := foldl_joinToks σ _ (keysLow_occKeyToks has i j [Cat.colourLetter s false]
        [Cat.colourLetter s false, Cat.colourLetter s false])
      obtain ⟨T, hT1, hT2⟩ := asmEvsG_treeKeys hv i s t (j + 1) (E :: σ)
      obtain ⟨R, hR1, hR2⟩ := asmEvsG_forestKeys hv i s (.cons u rest) (treeKeys Cat leg i s t (j + 1)).2 (T :: E :: σ)
      refine ⟨E ++ (R ++ T ++ [joinTok]) ++ [joinTok], ?_, ?_⟩
      · have hcons := asmEvsG_cons_of (fun c e => some (treeEvToks Cat has i s c e)) j σ Ev.dup
          (treeEvs t ++ forestEvs (.cons u rest) ++ [.swap]) (t := treeEvToks Cat has i s j .dup) rfl
        rw [show forestEvs (.cons t (.cons u rest)) = Ev.dup :: (treeEvs t ++ forestEvs (.cons u rest) ++ [.swap])
          from rfl, hcons, evAsm_nonswap _ _ _ rfl,
          show treeEvToks Cat has i s j .dup = joinToks (occKeyToks has i j [Cat.colourLetter s false]
            [Cat.colourLetter s false, Cat.colourLetter s false]) from rfl, hE1,
          List.append_assoc, asmEvsG_append]
        have e1 : j + evCost Ev.dup = j + 1 := rfl
        rw [e1, hT1, Option.bind_some, asmEvsG_append, hR1, Option.bind_some,
          asmEvsG_cons_of (fun c e => some (treeEvToks Cat has i s c e)) _ _ Ev.swap _ rfl]
        have e2 : evAsm Ev.swap (treeEvToks Cat has i s (forestKeys Cat leg i s (.cons u rest)
            (treeKeys Cat leg i s t (j + 1)).2).2 Ev.swap) (R :: T :: E :: σ) =
            (E ++ (R ++ T ++ [joinTok]) ++ [joinTok]) :: σ := by
          simp only [evAsm, treeEvToks, Ev.isSwap, ite_true, swapTop, List.foldl_cons, List.foldl_nil,
            List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, asmTok_join]
        rw [e2]
        rfl
      · have hj : lowToks [joinTok] = [] := by simp [lowToks, joinTok]
        rw [lowToks_append, lowToks_append, lowToks_append, lowToks_append, hj, hE2, hR2, hT2]
        simp only [forestKeys, List.map_append, occKeys_toks hv, List.append_nil, List.append_assoc]
end

end Tree

end SymPlGH.Paper.Section14Record
