module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleNorm
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxCups

/-!
# The cups of the removed crossings on the pairing of the box (Lemma 14.40, Lemma 14.22)

A cup placed among the places of a state after the first `A` of them (`cupPart`) commutes with the two ways the
pairing of a tree map is built: two consecutive blocks of places (`blockPart`) and a crossing around an inner map
(`crossPart`). A script of cups, each at a letter of a word, builds a word with a pairing of its places from another
(`CupBuild`); scripts concatenate, and a script on a block or under a crossing is a script on the whole. The cups of
the removed crossings of a tree, peeled off from the outside (`stubScript`), build the word and the pairing of the
map of the tree from those of the tree with these crossings removed (`stubBuild_tree`); they are the cups given back on
the box of a closed tree (`slStubCups_build`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Cups, blocks and crossings -/

section Blocks

/-- **Two consecutive blocks of places**: the first `m` paired by `P`, the others by `Q`, shifted by `m`. -/
def blockPart (m : ℕ) (P Q : ℕ → Option ℕ) (i : ℕ) : Option ℕ :=
  if i < m then P i else (Q (i - m)).map (· + m)

/-- A pairing of `n` places whose partners lie among them. -/
def PartGood (n : ℕ) (P : ℕ → Option ℕ) : Prop := ∀ i, i < n → ∀ j, P i = some j → j < n

theorem option_map_congr_of {x : Option ℕ} {f g : ℕ → ℕ} (h : ∀ j, x = some j → f j = g j) :
    x.map f = x.map g := by
  cases x with
  | none => rfl
  | some j => simp [h j rfl]

/-- **A cup in the first block** is a cup in the first block of the larger pairing. -/
theorem cupPart_blockLeft (A L m : ℕ) (P Q : ℕ → Option ℕ) (hA : A ≤ m) (i : ℕ) :
    cupPart A L (blockPart m P Q) i = blockPart (m + 2 * L) (cupPart A L P) Q i := by
  unfold cupPart blockPart
  by_cases h1 : i < A
  · simp only [h1, ↓reduceIte, show i < m by omega, show i < m + 2 * L by omega]
  · by_cases h2 : i < A + 2 * L
    · simp only [h1, h2, ↓reduceIte, show i < m + 2 * L by omega]
    · by_cases h3 : i - 2 * L < m
      · simp only [h1, h2, h3, ↓reduceIte, show i < m + 2 * L by omega]
      · simp only [h1, h2, h3, ↓reduceIte, show ¬ i < m + 2 * L by omega, Option.map_map]
        rw [show i - 2 * L - m = i - (m + 2 * L) by omega]
        refine option_map_congr_of fun j _ => ?_
        simp only [Function.comp_apply, cupShift]
        split <;> omega

/-- **A cup in the second block** is a cup in the second block, when the first block pairs its places among
themselves. -/
theorem cupPart_blockRight (n A L : ℕ) (Q P : ℕ → Option ℕ) (hQ : PartGood n Q) (i : ℕ) :
    cupPart (n + A) L (blockPart n Q P) i = blockPart n Q (cupPart A L P) i := by
  unfold cupPart blockPart
  by_cases h0 : i < n
  · simp only [h0, ↓reduceIte, show i < n + A by omega]
    have e : (Q i).map (cupShift (n + A) L) = (Q i).map id :=
      option_map_congr_of fun j hj => by
        have := hQ i h0 j hj
        simp only [cupShift, id]; split <;> omega
    rw [e, Option.map_id, id]
  · by_cases h1 : i < n + A
    · simp only [h0, h1, ↓reduceIte, show i - n < A by omega, Option.map_map]
      refine option_map_congr_of fun j _ => ?_
      simp only [Function.comp_apply, cupShift]
      split <;> split <;> omega
    · by_cases h2 : i < n + A + 2 * L
      · simp only [h0, h1, h2, ↓reduceIte, show ¬ i - n < A by omega, show i - n < A + 2 * L by omega,
          Option.map_some]
        congr 1; omega
      · simp only [h0, h1, h2, ↓reduceIte, show ¬ i - 2 * L < n by omega, show ¬ i - n < A by omega,
          show ¬ i - n < A + 2 * L by omega, Option.map_map]
        rw [show i - 2 * L - n = i - n - 2 * L by omega]
        refine option_map_congr_of fun j _ => ?_
        simp only [Function.comp_apply, cupShift]
        split <;> split <;> omega

/-- **A cup under a crossing** is a cup in the inner pairing. -/
theorem cupPart_cross (D A L m : ℕ) (P : ℕ → Option ℕ) (hA : A ≤ m) (i : ℕ) (hi : i < 2 * D + m + 2 * L) :
    cupPart (D + A) L (crossPart D m P) i = crossPart D (m + 2 * L) (cupPart A L P) i := by
  unfold cupPart crossPart
  by_cases h0 : i < D
  · simp only [h0, ↓reduceIte, show i < D + A by omega, Option.map_some, cupShift,
      show ¬ 2 * D + m - 1 - i < D + A by omega]
    congr 1; omega
  · by_cases h1 : i < D + A
    · simp only [h0, h1, ↓reduceIte, show i < D + m by omega, show i < D + (m + 2 * L) by omega,
        show i - D < A by omega, Option.map_map]
      refine option_map_congr_of fun j _ => ?_
      simp only [Function.comp_apply, cupShift]
      split <;> split <;> omega
    · by_cases h2 : i < D + A + 2 * L
      · simp only [h0, h1, h2, ↓reduceIte, show i < D + (m + 2 * L) by omega, show ¬ i - D < A by omega,
          show i - D < A + 2 * L by omega, Option.map_some]
        congr 1; omega
      · by_cases h3 : i < D + m + 2 * L
        · simp only [h0, h1, h2, ↓reduceIte, show ¬ i - 2 * L < D by omega, show i - 2 * L < D + m by omega,
            show i < D + (m + 2 * L) by omega, show ¬ i - D < A by omega, show ¬ i - D < A + 2 * L by omega,
            Option.map_map]
          rw [show i - 2 * L - D = i - D - 2 * L by omega]
          refine option_map_congr_of fun j _ => ?_
          simp only [Function.comp_apply, cupShift]
          split <;> split <;> omega
        · simp only [h0, h1, h2, ↓reduceIte, show ¬ i - 2 * L < D by omega, show ¬ i - 2 * L < D + m by omega,
            show ¬ i < D + (m + 2 * L) by omega, Option.map_some, cupShift,
            show 2 * D + m - 1 - (i - 2 * L) < D + A by omega]
          congr 1; omega

theorem cupPart_congr (A L n : ℕ) {P P' : ℕ → Option ℕ} (hA : A ≤ n) (h : ∀ i, i < n → P i = P' i) (i : ℕ)
    (hi : i < n + 2 * L) : cupPart A L P i = cupPart A L P' i := by
  unfold cupPart
  split
  · next h1 => rw [h i (by omega)]
  · split
    · rfl
    · next h1 h2 => rw [h (i - 2 * L) (by omega)]

theorem blockPart_congr (m n : ℕ) {P P' Q Q' : ℕ → Option ℕ} (hP : ∀ i, i < m → P i = P' i)
    (hQ : ∀ i, i < n → Q i = Q' i) (i : ℕ) (hi : i < m + n) : blockPart m P Q i = blockPart m P' Q' i := by
  unfold blockPart
  split
  · next h => exact hP i h
  · next h => rw [hQ (i - m) (by omega)]

theorem partGood_block {m n : ℕ} {P Q : ℕ → Option ℕ} (hP : PartGood m P) (hQ : PartGood n Q) :
    PartGood (m + n) (blockPart m P Q) := by
  intro i hi j hj
  unfold blockPart at hj
  split at hj
  · next h => have := hP i h j hj; omega
  · next h =>
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj
    have := hQ (i - m) (by omega) j' hj'
    omega

theorem partGood_cross {L n : ℕ} {P : ℕ → Option ℕ} (hP : PartGood n P) :
    PartGood (L + n + L) (crossPart L n P) := by
  intro i hi j hj
  unfold crossPart at hj
  split at hj
  · cases hj; omega
  · split at hj
    · next h1 h2 =>
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj
      have := hP (i - L) (by omega) j' hj'
      omega
    · cases hj; omega

end Blocks

/-! ## Scripts of cups -/

section Script

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The number of letters of the datum of a word. -/
def lamW (w : Word) : ℕ := (w.flatMap Cat.wl).length

/-- The raw letters shifted by `n` in a script of cups. -/
def shiftS (n : ℕ) (s : List (ℕ × ℕ × Bool)) : List (ℕ × ℕ × Bool) := s.map fun y => (n + y.1, y.2)

/-- **A script of cups builds a word with a pairing of its places from another**: each cup `(k, q, inv)` puts the
string of the near side of the crossing by the node `q` and its far side (`slCupWord`) after the first `k` letters,
and the pairing is that with the cup placed after the places of these letters; the pairings are compared on the
places of the word. -/
inductive CupBuild : Word → (ℕ → Option ℕ) → List (ℕ × ℕ × Bool) → Word → (ℕ → Option ℕ) → Prop
  | nil {w : Word} {p p' : ℕ → Option ℕ} (h : ∀ i, i < lamW Cat w → p i = p' i) : CupBuild w p [] w p'
  | cons {w w' : Word} {p p' : ℕ → Option ℕ} {k q : ℕ} {inv : Bool} {s : List (ℕ × ℕ × Bool)} (hk : k ≤ w.length)
      (h : CupBuild (w.take k ++ slCupWord ws q inv ++ w.drop k)
        (cupPart (lamW Cat (w.take k)) (lamW Cat (WordNode.dualWord (crossWord ws q inv))) p) s w' p') :
      CupBuild w p ((k, q, inv) :: s) w' p'

variable {Cat ws}

theorem lamW_append (a b : Word) : lamW Cat (a ++ b) = lamW Cat a + lamW Cat b := by
  simp [lamW, List.flatMap_append]

theorem lamW_dual (w : Word) : lamW Cat (WordNode.dualWord w) = lamW Cat w := flat_length_dualWord Cat w

theorem lamW_take_le (w : Word) (k : ℕ) : lamW Cat (w.take k) ≤ lamW Cat w := by
  conv_rhs => rw [← List.take_append_drop k w]
  rw [lamW_append]; omega

theorem lamW_slCupWord (q : ℕ) (inv : Bool) :
    lamW Cat (slCupWord ws q inv) = 2 * lamW Cat (WordNode.dualWord (crossWord ws q inv)) := by
  rw [slCupWord, lamW_append, lamW_dual]; omega

theorem lamW_cupped (w : Word) (k q : ℕ) (inv : Bool) :
    lamW Cat (w.take k ++ slCupWord ws q inv ++ w.drop k) =
      lamW Cat w + 2 * lamW Cat (WordNode.dualWord (crossWord ws q inv)) := by
  rw [lamW_append, lamW_append, lamW_slCupWord]
  conv_rhs => rw [← List.take_append_drop k w]
  rw [lamW_append]; omega

theorem shiftS_append (n : ℕ) (s t : List (ℕ × ℕ × Bool)) : shiftS n (s ++ t) = shiftS n s ++ shiftS n t := by
  simp [shiftS]

theorem shiftS_shiftS (a b : ℕ) (s : List (ℕ × ℕ × Bool)) : shiftS a (shiftS b s) = shiftS (a + b) s := by
  simp only [shiftS, List.map_map]
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]; omega

theorem shiftS_zero (s : List (ℕ × ℕ × Bool)) : shiftS 0 s = s := by
  simp [shiftS]

/-- A script of cups from a pairing equal on the places of the word to another. -/
theorem CupBuild.congr_in {w w' : Word} {p p' : ℕ → Option ℕ} {s : List (ℕ × ℕ × Bool)}
    (h : CupBuild Cat ws w p s w' p') {q : ℕ → Option ℕ} (hq : ∀ i, i < lamW Cat w → q i = p i) :
    CupBuild Cat ws w q s w' p' := by
  induction h generalizing q with
  | nil h => exact .nil fun i hi => (hq i hi).trans (h i hi)
  | @cons w w' p p' k qq inv s hk _ ih =>
    refine .cons hk (ih fun i hi => ?_)
    rw [lamW_cupped] at hi
    exact cupPart_congr _ _ _ (lamW_take_le w k) hq i hi

/-- **Scripts of cups concatenate.** -/
theorem CupBuild.append {w w₁ w₂ : Word} {p p₁ p₂ : ℕ → Option ℕ} {s₁ s₂ : List (ℕ × ℕ × Bool)}
    (h₁ : CupBuild Cat ws w p s₁ w₁ p₁) (h₂ : CupBuild Cat ws w₁ p₁ s₂ w₂ p₂) :
    CupBuild Cat ws w p (s₁ ++ s₂) w₂ p₂ := by
  induction h₁ with
  | nil h => exact h₂.congr_in h
  | cons hk _ ih => exact .cons hk (ih h₂)

/-- **A script of cups on the first of two blocks.** -/
theorem CupBuild.frameLeft (v : Word) (Q : ℕ → Option ℕ) {w w' : Word} {p p' : ℕ → Option ℕ}
    {s : List (ℕ × ℕ × Bool)} (h : CupBuild Cat ws w p s w' p') :
    CupBuild Cat ws (w ++ v) (blockPart (lamW Cat w) p Q) s (w' ++ v) (blockPart (lamW Cat w') p' Q) := by
  induction h with
  | @nil w p p' h =>
    refine .nil fun i hi => ?_
    rw [lamW_append] at hi
    exact blockPart_congr _ _ h (fun _ _ => rfl) i hi
  | @cons w w' p p' k q inv s hk _ ih =>
    refine .cons (by simp; omega) ?_
    rw [List.take_append_of_le_length hk, List.drop_append_of_le_length hk]
    have e : w.take k ++ slCupWord ws q inv ++ (w.drop k ++ v) = (w.take k ++ slCupWord ws q inv ++ w.drop k) ++ v := by
      simp [List.append_assoc]
    rw [e]
    refine ih.congr_in fun i _ => ?_
    rw [lamW_cupped]
    exact cupPart_blockLeft _ _ _ _ _ (lamW_take_le w k) i

/-- **A script of cups on the second of two blocks**, its letters shifted by the first, when the first block pairs
its places among themselves. -/
theorem CupBuild.frameRight (v : Word) (Q : ℕ → Option ℕ) (hQ : PartGood (lamW Cat v) Q) {w w' : Word}
    {p p' : ℕ → Option ℕ} {s : List (ℕ × ℕ × Bool)} (h : CupBuild Cat ws w p s w' p') :
    CupBuild Cat ws (v ++ w) (blockPart (lamW Cat v) Q p) (shiftS v.length s) (v ++ w')
      (blockPart (lamW Cat v) Q p') := by
  induction h with
  | @nil w p p' h =>
    refine .nil fun i hi => ?_
    rw [lamW_append] at hi
    exact blockPart_congr _ _ (fun _ _ => rfl) h i hi
  | @cons w w' p p' k q inv s hk _ ih =>
    show CupBuild Cat ws (v ++ w) _ ((v.length + k, q, inv) :: shiftS v.length s) _ _
    refine .cons (by simp; omega) ?_
    have ht : (v ++ w).take (v.length + k) = v ++ w.take k := by
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    have hd : (v ++ w).drop (v.length + k) = w.drop k := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left,
        List.nil_append]
    rw [ht, hd]
    have e : v ++ w.take k ++ slCupWord ws q inv ++ w.drop k = v ++ (w.take k ++ slCupWord ws q inv ++ w.drop k) := by
      simp [List.append_assoc]
    rw [e]
    refine ih.congr_in fun i _ => ?_
    rw [lamW_append]
    exact cupPart_blockRight _ _ _ _ _ hQ i

/-- **A script of cups under a crossing**, its letters shifted by the first side. -/
theorem CupBuild.frameCross (a b : Word) (hab : lamW Cat b = lamW Cat a) {w w' : Word} {p p' : ℕ → Option ℕ}
    {s : List (ℕ × ℕ × Bool)} (h : CupBuild Cat ws w p s w' p') :
    CupBuild Cat ws (a ++ w ++ b) (crossPart (lamW Cat a) (lamW Cat w) p) (shiftS a.length s) (a ++ w' ++ b)
      (crossPart (lamW Cat a) (lamW Cat w') p') := by
  induction h with
  | @nil w p p' h => exact .nil fun i _ => crossPart_congr _ _ h i
  | @cons w w' p p' k q inv s hk _ ih =>
    show CupBuild Cat ws (a ++ w ++ b) _ ((a.length + k, q, inv) :: shiftS a.length s) _ _
    refine .cons (by simp; omega) ?_
    have ht : (a ++ w ++ b).take (a.length + k) = a ++ w.take k := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left, List.take_append_of_le_length hk]
    have hd : (a ++ w ++ b).drop (a.length + k) = w.drop k ++ b := by
      rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
        Nat.add_sub_cancel_left, List.nil_append, List.drop_append_of_le_length hk]
    rw [ht, hd]
    have e : a ++ w.take k ++ slCupWord ws q inv ++ (w.drop k ++ b) =
        a ++ (w.take k ++ slCupWord ws q inv ++ w.drop k) ++ b := by
      simp [List.append_assoc]
    rw [e]
    refine ih.congr_in fun i hi => ?_
    rw [lamW_append, lamW_append, lamW_cupped, hab] at hi
    rw [lamW_cupped, lamW_append]
    exact cupPart_cross _ _ _ _ _ (lamW_take_le w k) i (by omega)

end Script

/-! ## The cups of the removed crossings of a tree -/

section Tree

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

mutual
/-- **The word of the map of a tree**, in the order of its places: the dual of the string of its contour. -/
def mapTreeWord : RTree → Word
  | .equality cs => mapForestWord cs
  | .crossing _ p inv c => WordNode.dualWord (crossWord ws p inv) ++ mapTreeWord c ++ crossWord ws p inv
  | .readout _ _ p _ => WordNode.dualWord (ws.word p)
  | .corner _ => []

/-- The word of the map of a forest: the later legs first. -/
def mapForestWord : RForest → Word
  | .nil => []
  | .cons t rest => mapForestWord rest ++ mapTreeWord t
end

mutual
/-- **The cups of the removed crossings of a tree**, as a script on the word of its map with these crossings
removed: a removed crossing places its cup first, then the cups of its subtree inside it; a forest places the cups of
its later legs first. -/
def stubScript : RTree → List (ℕ × ℕ × Bool)
  | .equality cs => stubScriptF cs
  | .crossing _ p inv c =>
    (if c.leaves = 0 then [(0, p, inv)] else []) ++ shiftS (crossWord ws p inv).length (stubScript c)
  | .readout _ _ _ _ => []
  | .corner _ => []

/-- The cups of the removed crossings of a forest. -/
def stubScriptF : RForest → List (ℕ × ℕ × Bool)
  | .nil => []
  | .cons t rest => stubScriptF rest ++ shiftS (mapForestWord ws rest).length (stubScript t)
end

mutual
/-- **The crossings of a tree lie on the program, and its listed readouts have the letters of their nodes.** -/
def WidthOK : RTree → Prop
  | .equality cs => WidthOKF cs
  | .crossing _ p _ c => p < ws.length ∧ WidthOK c
  | .readout _ _ p d => p < ws.length ∧ readoutLen Cat ws d p = Cat.bLam ws p
  | .corner _ => True

/-- The trees of a forest have the widths of their words. -/
def WidthOKF : RForest → Prop
  | .nil => True
  | .cons t rest => WidthOK t ∧ WidthOKF rest
end

variable {Cat ws}

mutual
theorem mapTreeWord_eq : ∀ t : RTree, mapTreeWord ws t = WordNode.dualWord (itemsString ws t.contour)
  | .equality cs => mapForestWord_eq cs
  | .crossing _ p inv c => by
    simp only [mapTreeWord, RTree.contour, itemsString, List.flatMap_cons, List.flatMap_append,
      List.flatMap_nil, List.append_nil, dualWord_append_sl] at *
    rw [mapTreeWord_eq c, itemsString, dualWord_crossWord_not, List.append_assoc]
  | .readout _ _ p _ => by
    simp [mapTreeWord, RTree.contour, itemsString, crossWord]
  | .corner _ => rfl

theorem mapForestWord_eq : ∀ cs : RForest, mapForestWord ws cs = WordNode.dualWord (itemsString ws cs.contour)
  | .nil => rfl
  | .cons t rest => by
    simp only [mapForestWord, RForest.contour, itemsString, List.flatMap_append, dualWord_append_sl] at *
    rw [mapForestWord_eq rest, mapTreeWord_eq t, itemsString, itemsString]
end

theorem length_mapForestWord (cs : RForest) :
    (mapForestWord ws cs).length = (itemsString ws cs.contour).length := by
  rw [mapForestWord_eq, length_dualWord']

theorem lamW_crossWord {p : ℕ} (hp : p < ws.length) (inv : Bool) : lamW Cat (crossWord ws p inv) = Cat.bLam ws p := by
  rw [bLam_eq_flat Cat hp]
  unfold crossWord
  split
  · exact lamW_dual _
  · rfl

mutual
theorem lamW_mapTreeWord : ∀ t : RTree, WidthOK Cat ws t → lamW Cat (mapTreeWord ws t) = mapTreeLen Cat ws t
  | .equality cs, h => lamW_mapForestWord cs h
  | .crossing _ p inv c, h => by
    simp only [mapTreeWord, mapTreeLen, lamW_append, lamW_dual, lamW_crossWord h.1, lamW_mapTreeWord c h.2]
  | .readout _ _ p d, h => by
    simp only [mapTreeWord, mapTreeLen, lamW_dual, h.2]
    exact (bLam_eq_flat Cat h.1).symm
  | .corner _, _ => rfl

theorem lamW_mapForestWord : ∀ cs : RForest, WidthOKF Cat ws cs → lamW Cat (mapForestWord ws cs) = mapForestLen Cat ws cs
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [mapForestWord, mapForestLen, lamW_append, lamW_mapTreeWord t h.1, lamW_mapForestWord rest h.2]
end

theorem partGood_readout : ∀ (d p : ℕ), PartGood (readoutLen Cat ws d p) (readoutPart Cat ws d p)
  | 0, _ => fun i _ j hj => by simp [readoutPart] at hj
  | d + 1, p => by
    intro i hi j hj
    cases hxz : readoutSplit ws p with
    | none => simp [readoutPart, hxz] at hj
    | some xz =>
      obtain ⟨x, z⟩ := xz
      have hl : readoutLen Cat ws (d + 1) p = Cat.bLam ws x + readoutLen Cat ws d z + Cat.bLam ws x := by
        simp only [readoutLen, hxz]
      rw [hl] at hi ⊢
      simp only [readoutPart, hxz] at hj
      split at hj
      · cases hj; omega
      · split at hj
        · next h1 h2 =>
          obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj
          have := partGood_readout d z (i - Cat.bLam ws x) (by omega) j' hj'
          omega
        · cases hj; omega

mutual
theorem partGood_mapTree : ∀ t : RTree, PartGood (mapTreeLen Cat ws t) (mapTreePart Cat ws t)
  | .equality cs => partGood_mapForest cs
  | .crossing _ p _ c => partGood_cross (partGood_mapTree c)
  | .readout _ _ p d => partGood_readout d p
  | .corner _ => fun _ h _ _ => absurd h (by simp [mapTreeLen])

theorem partGood_mapForest : ∀ cs : RForest, PartGood (mapForestLen Cat ws cs) (mapForestPart Cat ws cs)
  | .nil => fun _ h _ _ => absurd h (by simp [mapForestLen])
  | .cons t rest => by
    have := partGood_block (partGood_mapForest rest) (partGood_mapTree t)
    intro i hi j hj
    exact this i (by simp only [mapForestLen] at hi; exact hi) j hj
end

mutual
theorem widthOK_clearStubs : ∀ t : RTree, WidthOK Cat ws t → WidthOK Cat ws t.clearStubs
  | .equality cs, h => widthOKF_clearStubs cs h
  | .crossing _ p _ c, h => by
    simp only [RTree.clearStubs]
    split
    · exact trivial
    · exact ⟨h.1, widthOK_clearStubs c h.2⟩
  | .readout _ _ _ _, h => h
  | .corner _, h => h

theorem widthOKF_clearStubs : ∀ cs : RForest, WidthOKF Cat ws cs → WidthOKF Cat ws cs.clearStubs
  | .nil, h => h
  | .cons t rest, h => ⟨widthOK_clearStubs t h.1, widthOKF_clearStubs rest h.2⟩
end

mutual
theorem mapTreeWord_clearStubs_leafless : ∀ t : RTree, t.leaves = 0 → mapTreeWord ws t.clearStubs = []
  | .equality cs, h => mapForestWord_clearStubs_leafless cs h
  | .crossing _ _ _ c, h => by
    have hc : c.leaves = 0 := h
    simp [RTree.clearStubs, hc, mapTreeWord, mapForestWord]
  | .readout _ _ _ _, h => absurd h (by simp [RTree.leaves])
  | .corner _, h => absurd h (by simp [RTree.leaves])

theorem mapForestWord_clearStubs_leafless : ∀ cs : RForest, cs.leaves = 0 → mapForestWord ws cs.clearStubs = []
  | .nil, _ => rfl
  | .cons t rest, h => by
    obtain ⟨h₁, h₂⟩ := RForest.leaves_cons_eq_zero h
    simp [RForest.clearStubs, mapForestWord, mapTreeWord_clearStubs_leafless t h₁,
      mapForestWord_clearStubs_leafless rest h₂]
end

theorem mapForestPart_cons (t : RTree) (rest : RForest) :
    mapForestPart Cat ws (.cons t rest) = blockPart (mapForestLen Cat ws rest) (mapForestPart Cat ws rest)
      (mapTreePart Cat ws t) := by
  funext k; rfl

theorem cupPart_zero_eq_cross (L : ℕ) (P : ℕ → Option ℕ) (i : ℕ) (hi : i < L + 0 + L) :
    cupPart 0 L (fun _ => none) i = crossPart L 0 P i := by
  unfold cupPart crossPart
  simp only [Nat.not_lt_zero, ↓reduceIte, show i < 0 + 2 * L by omega, Nat.add_zero]
  by_cases h : i < L
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

mutual
/-- **The cups of the removed crossings of a tree build the word and the pairing of its map** from those of the tree
with these crossings removed. -/
theorem stubBuild_tree : ∀ t : RTree, WidthOK Cat ws t →
    CupBuild Cat ws (mapTreeWord ws t.clearStubs) (mapTreePart Cat ws t.clearStubs) (stubScript ws t)
      (mapTreeWord ws t) (mapTreePart Cat ws t)
  | .equality cs, h => stubBuild_forest cs h
  | .crossing key p inv c, h => by
    have ih := stubBuild_tree c h.2
    have hf := ih.frameCross (WordNode.dualWord (crossWord ws p inv)) (crossWord ws p inv) (lamW_dual _).symm
    rw [lamW_dual, lamW_crossWord h.1, length_dualWord', lamW_mapTreeWord c h.2,
      lamW_mapTreeWord _ (widthOK_clearStubs c h.2)] at hf
    by_cases hl : c.leaves = 0
    · simp only [RTree.clearStubs, hl, ↓reduceIte, stubScript, List.singleton_append]
      rw [mapTreeWord_clearStubs_leafless c hl] at hf
      refine .cons (by simp) ?_
      simp only [mapTreeWord, mapForestWord, List.take_nil, List.drop_nil, List.nil_append, List.append_nil]
      simp only [List.append_nil, slCupWord] at hf ⊢
      refine hf.congr_in fun i hi => ?_
      rw [lamW_append, lamW_dual, lamW_crossWord h.1] at hi
      have e0 : lamW Cat ([] : Word) = 0 := rfl
      rw [e0, lamW_dual, lamW_crossWord h.1]
      have hz : mapTreeLen Cat ws c.clearStubs = 0 := by
        rw [← lamW_mapTreeWord _ (widthOK_clearStubs c h.2), mapTreeWord_clearStubs_leafless c hl]; rfl
      rw [hz]
      exact cupPart_zero_eq_cross _ _ i (by omega)
    · simp only [RTree.clearStubs, hl, ↓reduceIte, stubScript, List.nil_append, mapTreeWord, mapTreePart]
      exact hf
  | .readout _ _ _ _, _ => .nil fun _ _ => rfl
  | .corner _, _ => .nil fun _ _ => rfl

theorem stubBuild_forest : ∀ cs : RForest, WidthOKF Cat ws cs →
    CupBuild Cat ws (mapForestWord ws cs.clearStubs) (mapForestPart Cat ws cs.clearStubs) (stubScriptF ws cs)
      (mapForestWord ws cs) (mapForestPart Cat ws cs)
  | .nil, _ => .nil fun _ _ => rfl
  | .cons t rest, h => by
    have ihT := stubBuild_tree t h.1
    have ihR := stubBuild_forest rest h.2
    have h₁ := ihR.frameLeft (mapTreeWord ws t.clearStubs) (mapTreePart Cat ws t.clearStubs)
    have hg : PartGood (lamW Cat (mapForestWord ws rest)) (mapForestPart Cat ws rest) := by
      rw [lamW_mapForestWord rest h.2]; exact partGood_mapForest rest
    have h₂ := ihT.frameRight (mapForestWord ws rest) (mapForestPart Cat ws rest) hg
    have h₃ := h₁.append h₂
    rw [lamW_mapForestWord _ (widthOKF_clearStubs rest h.2), lamW_mapForestWord rest h.2] at h₃
    simp only [RForest.clearStubs, mapForestWord, stubScriptF, mapForestPart_cons]
    exact h₃
end

end Tree

/-! ## The cups given back on the box -/

section Peel

variable {ws : WordProgram}

theorem length_legs_far (nm : Naming) (key p : ℕ) :
    (RItem.legs ws nm ⟨key, some true, p⟩).length = (ws.word p).length := by
  simp [RItem.legs, length_names]

mutual
/-- **The removed crossings peeled off a tree, read as a script of cups**: the cups of `stubScript`, their letters
shifted by the legs of the suffix. -/
theorem peelCups_deadPeel_tree (nm : Naming) : ∀ (t : RTree) (S : List (RItem × (ℕ × Bool))),
    (peelCups (t.deadPeel ws nm S)).map Prod.snd =
      shiftS (readingLegs ws nm (S.map Prod.fst)).length (stubScript ws t)
  | .equality cs, S => peelCups_deadPeel_forest nm cs S
  | .crossing key p inv c, S => by
    have ih := peelCups_deadPeel_tree nm c ((⟨key, some true, p⟩, (p, inv)) :: S)
    have hl : (readingLegs ws nm (((⟨key, some true, p⟩, (p, inv)) :: S).map Prod.fst)).length =
        (crossWord ws p inv).length + (readingLegs ws nm (S.map Prod.fst)).length := by
      simp only [List.map_cons, readingLegs, List.flatMap_cons, List.length_append]
      rw [show (List.flatMap (RItem.legs ws nm) (S.map Prod.fst)) = readingLegs ws nm (S.map Prod.fst) from rfl,
        length_legs_far, length_crossWord_dead]
    rw [hl] at ih
    simp only [RTree.deadPeel, stubScript, peelCups, List.reverse_append, List.map_append, shiftS_append]
    simp only [peelCups] at ih
    rw [ih, shiftS_shiftS]
    split
    · simp [shiftS, Nat.add_comm]
    · simp [shiftS, Nat.add_comm]
  | .readout _ _ _ _, S => by simp [RTree.deadPeel, stubScript, peelCups, shiftS]
  | .corner _, S => by simp [RTree.deadPeel, stubScript, peelCups, shiftS]

theorem peelCups_deadPeel_forest (nm : Naming) : ∀ (cs : RForest) (S : List (RItem × (ℕ × Bool))),
    (peelCups (cs.deadPeel ws nm S)).map Prod.snd =
      shiftS (readingLegs ws nm (S.map Prod.fst)).length (stubScriptF ws cs)
  | .nil, S => by simp [RForest.deadPeel, stubScriptF, peelCups, shiftS]
  | .cons t rest, S => by
    have iht := peelCups_deadPeel_tree nm t (rest.zitems ++ S)
    have ihr := peelCups_deadPeel_forest nm rest S
    have hl : (readingLegs ws nm ((rest.zitems ++ S).map Prod.fst)).length =
        (readingLegs ws nm (S.map Prod.fst)).length + (mapForestWord ws rest).length := by
      rw [List.map_append, readingLegs_append_sl, List.length_append,
        length_readingLegs_aligned ws nm _ (RForest.zitems_aligned rest), RForest.zitems_snd,
        length_mapForestWord]
      omega
    rw [hl] at iht
    simp only [RForest.deadPeel, stubScriptF, peelCups, List.reverse_append, List.map_append, shiftS_append]
    simp only [peelCups] at iht ihr
    rw [iht, ihr, shiftS_shiftS]
end

end Peel

/-- **The cups given back on the box of a closed tree build the word and the pairing of the map of the tree** from
those of the tree with its crossings on legs that end nowhere removed, when the crossings of the steps on the keys of
the tree are its removed crossings. -/
theorem slStubCups_build {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (nm : Naming) (t₀ : RTree)
    (stubs : List (ℕ × ℕ × Bool)) (hk : t₀.keys.Nodup)
    (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross) (hw : WidthOK Cat ws t₀) :
    CupBuild Cat ws (mapTreeWord ws t₀.clearStubs) (mapTreePart Cat ws t₀.clearStubs)
      ((slStubCups ws t₀ stubs).map Prod.snd) (mapTreeWord ws t₀) (mapTreePart Cat ws t₀) := by
  rw [slStubCups_snd ws nm t₀ stubs hk hmine, peelCups_deadPeel_tree nm t₀ []]
  simp only [List.map_nil, readingLegs, List.flatMap_nil, List.length_nil, shiftS_zero]
  exact stubBuild_tree t₀ hw

end SymPlGH.Paper.Section14Record
