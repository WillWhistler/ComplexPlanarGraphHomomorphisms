module

public import SymPlGH.Even.Direct.TD.TDOracleMerge
public import SymPlGH.Even.Direct.RecordTextDomain

/-!
# The merged values with their members as group words

Lemmas 14.34, 14.36 and 14.37, at the typed datum of Lemmas 14.24 and 14.37. The
members of the compact values are addresses of the shared group words, whose values at the leaves are the members in
`G ⋊ H`. Reading a stretch of a node along one path multiplies the decorations passed into the member; with addresses
as members, every decoration passed appends the product of the member and the decoration as a new group word, whose
address becomes the member (`refTakeW`, `refDropW`, `refSliceW`). The decorations and the members of the compact values
are guarded addresses of the shared words (`guardAddr`), so that read at the values of any extension of the words the
term is the stretch of the node under the value of the member, the decorations read at the shared words
(`refSliceW_val`), as soon as the first shared word is the unit.

The pieces of a key are read the same way, the words threaded through (`pieceTermW`, `pieceTermsW`), and so is the
value of a key with its rails put back (`mergeKeyW`, `mergeKeyW_val`) and the table of all keys (`mergeTurnsW`): at the
keys of the compact values and of the pieces (`mergeKeys`) its values, read at the values of the extended words, are
the merged values of the oracle at every key (`lookup_mergeTurnsW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Extensions of lists of group words -/

section Extend

/-- A list of group words extends another: it is the other followed by more words. -/
def ExtendsW (ws W : List GroupWordNode) : Prop := ∃ t, W = ws ++ t

/-- Every group word program extends itself. -/
theorem extendsW_refl (ws : List GroupWordNode) : ExtendsW ws ws := ⟨[], by simp⟩

/-- Extension of group word programs is transitive. -/
theorem ExtendsW.trans {a b c : List GroupWordNode} (h₁ : ExtendsW a b) (h₂ : ExtendsW b c) : ExtendsW a c := by
  obtain ⟨t, rfl⟩ := h₁
  obtain ⟨u, rfl⟩ := h₂
  exact ⟨t ++ u, by simp⟩

/-- An extension is at least as long. -/
theorem ExtendsW.length_le {a b : List GroupWordNode} (h : ExtendsW a b) : a.length ≤ b.length := by
  obtain ⟨t, rfl⟩ := h
  simp

/-- Appending a node extends the program. -/
theorem extendsW_push (ws : List GroupWordNode) (n : GroupWordNode) : ExtendsW ws (ws ++ [n]) := ⟨[n], rfl⟩

/-- The value of an address of a list at any extension is its value in the list. -/
theorem groupWordValue_of_extendsW {G : Type} [Group G] (leaf : ℕ → G) {ws W : List GroupWordNode}
    (h : ExtendsW ws W) {k : ℕ} (hk : k < ws.length) : groupWordValue W leaf k = groupWordValue ws leaf k := by
  obtain ⟨t, rfl⟩ := h
  exact groupWordValue_append leaf ws t hk

/-- **The value of an appended product of two earlier words**, at any extension. -/
theorem groupWordValue_mul_of_extendsW {G : Type} [Group G] (leaf : ℕ → G) {ws W : List GroupWordNode} {x h : ℕ}
    (hx : x < ws.length) (hh : h < ws.length) (hW : ExtendsW (ws ++ [.mul x h]) W) :
    groupWordValue W leaf ws.length = groupWordValue W leaf x * groupWordValue W leaf h := by
  have hW' : ExtendsW ws W := (extendsW_push ws _).trans hW
  rw [groupWordValue_of_extendsW leaf hW (by simp), groupWordValue_of_extendsW leaf hW' hx,
    groupWordValue_of_extendsW leaf hW' hh, groupWordValue_push]
  rfl

/-- **A guarded address reads, at any extension, the value of the address in the words it guards**, the first word
being the unit. -/
theorem groupWordValue_guardAddr_of_extendsW {G : Type} [Group G] (leaf : ℕ → G) {ws₀ W : List GroupWordNode}
    (h0 : ws₀[0]? = some .one) (hW : ExtendsW ws₀ W) (h : ℕ) :
    groupWordValue W leaf (guardAddr ws₀ h) = groupWordValue ws₀ leaf h := by
  rw [groupWordValue_of_extendsW leaf hW (guardAddr_lt h0 h), groupWordValue_guardAddr h0 leaf h]

/-- **The first word, the unit, reads `1`** at any extension. -/
theorem groupWordValue_zero_of_extendsW {G : Type} [Group G] (leaf : ℕ → G) {ws₀ W : List GroupWordNode}
    (h0 : ws₀[0]? = some .one) (hW : ExtendsW ws₀ W) : groupWordValue W leaf 0 = 1 := by
  obtain ⟨rest, rfl⟩ : ∃ rest, ws₀ = .one :: rest := by
    cases ws₀ with
    | nil => simp at h0
    | cons w rest =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        exact ⟨rest, by rw [h0]⟩
  obtain ⟨t, rfl⟩ := hW
  have e1 : groupWordValue ((GroupWordNode.one :: rest) ++ t) leaf 0 = groupWordValue [GroupWordNode.one] leaf 0 := by
    rw [show (GroupWordNode.one :: rest) ++ t = [GroupWordNode.one] ++ (rest ++ t) by simp]
    exact groupWordValue_append leaf [.one] (rest ++ t) (by simp)
  have e2 := groupWordValue_push leaf [] GroupWordNode.one
  simp only [List.nil_append, List.length_nil] at e2
  rw [e1, e2]
  rfl

end Extend

/-! ## Stretches with group-word members -/

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram) (ws₀ : List GroupWordNode)

/-- **The first `n` letters of a node along one path, the member an address of a group word**: every decoration passed
appends the product of the member and the guarded decoration as a new group word, whose address becomes the member. -/
def refTakeW (i x : ℕ) (b : Bool) (n : ℕ) (ws : List GroupWordNode) : DecoSel R ℕ × List GroupWordNode :=
  if P.len i ≤ n then (.ref i x b, ws) else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if n ≤ P.len l then refTakeW l x true n ws
            else (.cat (.ref l x true) (refTakeW r x true (n - P.len l) ws).1, (refTakeW r x true (n - P.len l) ws).2)
          else
            if n ≤ P.len r then refTakeW r x false n ws
            else (.cat (.ref r x false) (refTakeW l x false (n - P.len r) ws).1,
              (refTakeW l x false (n - P.len r) ws).2)
        else refTakeW l x b n ws
      else if _hr : r < i then refTakeW r x b n ws else (.lit [], ws)
  | .dual j => if _hj : j < i then refTakeW j x (!b) n ws else (.lit [], ws)
  | .deco h j => if _hj : j < i then refTakeW j ws.length b n (ws ++ [.mul x (guardAddr ws₀ h)]) else (.lit [], ws)
  | _ => (.lit [], ws)
termination_by i
decreasing_by all_goals assumption

/-- **All but the first `n` letters of a node along one path, the member an address of a group word.** -/
def refDropW (i x : ℕ) (b : Bool) (n : ℕ) (ws : List GroupWordNode) : DecoSel R ℕ × List GroupWordNode :=
  if n = 0 then (.ref i x b, ws) else
  if P.len i ≤ n then (.lit [], ws) else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if P.len l ≤ n then refDropW r x true (n - P.len l) ws
            else (.cat (refDropW l x true n ws).1 (.ref r x true), (refDropW l x true n ws).2)
          else
            if P.len r ≤ n then refDropW l x false (n - P.len r) ws
            else (.cat (refDropW r x false n ws).1 (.ref l x false), (refDropW r x false n ws).2)
        else refDropW l x b n ws
      else if _hr : r < i then refDropW r x b n ws else (.lit [], ws)
  | .dual j => if _hj : j < i then refDropW j x (!b) n ws else (.lit [], ws)
  | .deco h j => if _hj : j < i then refDropW j ws.length b n (ws ++ [.mul x (guardAddr ws₀ h)]) else (.lit [], ws)
  | _ => (.lit [], ws)
termination_by i
decreasing_by all_goals assumption

/-- **The letters of a node between the places `s` and `e` along one path, the member an address of a group word.** -/
def refSliceW (i x : ℕ) (b : Bool) (s e : ℕ) (ws : List GroupWordNode) : DecoSel R ℕ × List GroupWordNode :=
  if s = 0 then refTakeW P ws₀ i x b e ws else
  if P.len i ≤ e then refDropW P ws₀ i x b s ws else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if e ≤ P.len l then refSliceW l x true s e ws
            else if P.len l ≤ s then refSliceW r x true (s - P.len l) (e - P.len l) ws
            else (.cat (refDropW P ws₀ l x true s ws).1
                (refTakeW P ws₀ r x true (e - P.len l) (refDropW (R := R) P ws₀ l x true s ws).2).1,
              (refTakeW (R := R) P ws₀ r x true (e - P.len l) (refDropW (R := R) P ws₀ l x true s ws).2).2)
          else
            if e ≤ P.len r then refSliceW r x false s e ws
            else if P.len r ≤ s then refSliceW l x false (s - P.len r) (e - P.len r) ws
            else (.cat (refDropW P ws₀ r x false s ws).1
                (refTakeW P ws₀ l x false (e - P.len r) (refDropW (R := R) P ws₀ r x false s ws).2).1,
              (refTakeW (R := R) P ws₀ l x false (e - P.len r) (refDropW (R := R) P ws₀ r x false s ws).2).2)
        else refSliceW l x b s e ws
      else if _hr : r < i then refSliceW r x b s e ws else (.lit [], ws)
  | .dual j => if _hj : j < i then refSliceW j x (!b) s e ws else (.lit [], ws)
  | .deco h j => if _hj : j < i then refSliceW j ws.length b s e (ws ++ [.mul x (guardAddr ws₀ h)]) else (.lit [], ws)
  | _ => (.lit [], ws)
termination_by i
decreasing_by all_goals assumption

/-- **The first letters of a node with group-word members extend the words.** -/
theorem refTakeW_ext : ∀ (i x : ℕ) (b : Bool) (n : ℕ) (ws : List GroupWordNode),
    ExtendsW ws (refTakeW (R := R) P ws₀ i x b n ws).2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n ws
  rw [refTakeW]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    exact extendsW_refl ws
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hnr : n ≤ P.len r
            · simp only [hnr, ↓reduceIte]
              exact ih r hr x false n ws
            · simp only [hnr, ↓reduceIte]
              exact ih l hl x false _ ws
          · simp only [↓reduceIte]
            by_cases hnl : n ≤ P.len l
            · simp only [hnl, ↓reduceIte]
              exact ih l hl x true n ws
            · simp only [hnl, ↓reduceIte]
              exact ih r hr x true _ ws
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl x b n ws
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr x b n ws
        · simp only [hl, hr, ↓reduceDIte]
          exact extendsW_refl ws
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj x (!b) n ws
      · simp only [hj, ↓reduceDIte]
        exact extendsW_refl ws
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact (extendsW_push ws _).trans (ih j hj _ b n _)
      · simp only [hj, ↓reduceDIte]
        exact extendsW_refl ws
  | _ => exact extendsW_refl ws

/-- **All but the first letters of a node with group-word members extend the words.** -/
theorem refDropW_ext : ∀ (i x : ℕ) (b : Bool) (n : ℕ) (ws : List GroupWordNode),
    ExtendsW ws (refDropW (R := R) P ws₀ i x b n ws).2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n ws
  rw [refDropW]
  by_cases h0 : n = 0
  · simp only [h0, ↓reduceIte]
    exact extendsW_refl ws
  simp only [h0, ↓reduceIte]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    exact extendsW_refl ws
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hnr : P.len r ≤ n
            · simp only [hnr, ↓reduceIte]
              exact ih l hl x false _ ws
            · simp only [hnr, ↓reduceIte]
              exact ih r hr x false n ws
          · simp only [↓reduceIte]
            by_cases hnl : P.len l ≤ n
            · simp only [hnl, ↓reduceIte]
              exact ih r hr x true _ ws
            · simp only [hnl, ↓reduceIte]
              exact ih l hl x true n ws
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl x b n ws
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr x b n ws
        · simp only [hl, hr, ↓reduceDIte]
          exact extendsW_refl ws
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj x (!b) n ws
      · simp only [hj, ↓reduceDIte]
        exact extendsW_refl ws
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact (extendsW_push ws _).trans (ih j hj _ b n _)
      · simp only [hj, ↓reduceDIte]
        exact extendsW_refl ws
  | _ => exact extendsW_refl ws

/-- **The letters of a node between two places with group-word members extend the words.** -/
theorem refSliceW_ext : ∀ (i x : ℕ) (b : Bool) (s e : ℕ) (ws : List GroupWordNode),
    ExtendsW ws (refSliceW (R := R) P ws₀ i x b s e ws).2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b s e ws
  rw [refSliceW]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    exact refTakeW_ext P ws₀ i x b e ws
  simp only [hs, ↓reduceIte]
  by_cases hle : P.len i ≤ e
  · simp only [hle, ↓reduceIte]
    exact refDropW_ext P ws₀ i x b s ws
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases her : e ≤ P.len r
            · simp only [her, ↓reduceIte]
              exact ih r hr x false s e ws
            · simp only [her, ↓reduceIte]
              by_cases hsr : P.len r ≤ s
              · simp only [hsr, ↓reduceIte]
                exact ih l hl x false _ _ ws
              · simp only [hsr, ↓reduceIte]
                exact (refDropW_ext P ws₀ r x false s ws).trans (refTakeW_ext P ws₀ l x false _ _)
          · simp only [↓reduceIte]
            by_cases hel : e ≤ P.len l
            · simp only [hel, ↓reduceIte]
              exact ih l hl x true s e ws
            · simp only [hel, ↓reduceIte]
              by_cases hsl : P.len l ≤ s
              · simp only [hsl, ↓reduceIte]
                exact ih r hr x true _ _ ws
              · simp only [hsl, ↓reduceIte]
                exact (refDropW_ext P ws₀ l x true s ws).trans (refTakeW_ext P ws₀ r x true _ _)
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl x b s e ws
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr x b s e ws
        · simp only [hl, hr, ↓reduceDIte]
          exact extendsW_refl ws
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj x (!b) s e ws
      · simp only [hj, ↓reduceDIte]
        exact extendsW_refl ws
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact (extendsW_push ws _).trans (ih j hj _ b s e _)
      · simp only [hj, ↓reduceDIte]
        exact extendsW_refl ws
  | _ => exact extendsW_refl ws

/-- **The first letters of a node with group-word members read the first letters of the node** at the values of any
extension of the words, the decorations read at the shared words. -/
theorem refTakeW_val {G : Type} [Group G] (leaf : ℕ → G) (h0 : ws₀[0]? = some .one) :
    ∀ (i x : ℕ) (b : Bool) (n : ℕ) (ws : List GroupWordNode), x < ws.length → ExtendsW ws₀ ws →
      ∀ W, ExtendsW (refTakeW (R := R) P ws₀ i x b n ws).2 W →
        (refTakeW (R := R) P ws₀ i x b n ws).1.map (groupWordValue W leaf) =
          refTakeM P (groupWordValue ws₀ leaf) i (groupWordValue W leaf x) b n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n ws hx hws W hW
  rw [refTakeW] at hW ⊢
  rw [refTakeM]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    rfl
  simp only [hle, ↓reduceIte] at hW ⊢
  generalize hn : P.node i = nd at hW ⊢
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte] at hW ⊢
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hW ⊢
            by_cases hnr : n ≤ P.len r
            · simp only [hnr, ↓reduceIte] at hW ⊢
              exact ih r hr x false n ws hx hws W hW
            · simp only [hnr, ↓reduceIte] at hW ⊢
              simp only [DecoSel.map, ih l hl x false (n - P.len r) ws hx hws W hW]
          · simp only [↓reduceIte] at hW ⊢
            by_cases hnl : n ≤ P.len l
            · simp only [hnl, ↓reduceIte] at hW ⊢
              exact ih l hl x true n ws hx hws W hW
            · simp only [hnl, ↓reduceIte] at hW ⊢
              simp only [DecoSel.map, ih r hr x true (n - P.len l) ws hx hws W hW]
        · simp only [hl, hr, ↓reduceDIte] at hW ⊢
          exact ih l hl x b n ws hx hws W hW
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte] at hW ⊢
          exact ih r hr x b n ws hx hws W hW
        · simp only [hl, hr, ↓reduceDIte]
          rfl
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at hW ⊢
        exact ih j hj x (!b) n ws hx hws W hW
      · simp only [hj, ↓reduceDIte]
        rfl
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at hW ⊢
        have hws' : ExtendsW ws₀ (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]) := hws.trans (extendsW_push ws _)
        have hh : guardAddr ws₀ h < ws.length := lt_of_lt_of_le (guardAddr_lt h0 h) hws.length_le
        have hW' : ExtendsW (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]) W := (refTakeW_ext P ws₀ j _ b n _).trans hW
        rw [ih j hj ws.length b n (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]) (by simp) hws' W hW,
          groupWordValue_mul_of_extendsW leaf hx hh hW',
          groupWordValue_guardAddr_of_extendsW leaf h0 (hws'.trans hW') h]
      · simp only [hj, ↓reduceDIte]
        rfl
  | _ => rfl

/-- **All but the first letters of a node with group-word members read all but the first letters of the node** at
the values of any extension of the words, the decorations read at the shared words. -/
theorem refDropW_val {G : Type} [Group G] (leaf : ℕ → G) (h0 : ws₀[0]? = some .one) :
    ∀ (i x : ℕ) (b : Bool) (n : ℕ) (ws : List GroupWordNode), x < ws.length → ExtendsW ws₀ ws →
      ∀ W, ExtendsW (refDropW (R := R) P ws₀ i x b n ws).2 W →
        (refDropW (R := R) P ws₀ i x b n ws).1.map (groupWordValue W leaf) =
          refDropM P (groupWordValue ws₀ leaf) i (groupWordValue W leaf x) b n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n ws hx hws W hW
  rw [refDropW] at hW ⊢
  rw [refDropM]
  by_cases hn0 : n = 0
  · simp only [hn0, ↓reduceIte]
    rfl
  simp only [hn0, ↓reduceIte] at hW ⊢
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    rfl
  simp only [hle, ↓reduceIte] at hW ⊢
  generalize hn : P.node i = nd at hW ⊢
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte] at hW ⊢
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hW ⊢
            by_cases hnr : P.len r ≤ n
            · simp only [hnr, ↓reduceIte] at hW ⊢
              exact ih l hl x false (n - P.len r) ws hx hws W hW
            · simp only [hnr, ↓reduceIte] at hW ⊢
              simp only [DecoSel.map, ih r hr x false n ws hx hws W hW]
          · simp only [↓reduceIte] at hW ⊢
            by_cases hnl : P.len l ≤ n
            · simp only [hnl, ↓reduceIte] at hW ⊢
              exact ih r hr x true (n - P.len l) ws hx hws W hW
            · simp only [hnl, ↓reduceIte] at hW ⊢
              simp only [DecoSel.map, ih l hl x true n ws hx hws W hW]
        · simp only [hl, hr, ↓reduceDIte] at hW ⊢
          exact ih l hl x b n ws hx hws W hW
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte] at hW ⊢
          exact ih r hr x b n ws hx hws W hW
        · simp only [hl, hr, ↓reduceDIte]
          rfl
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at hW ⊢
        exact ih j hj x (!b) n ws hx hws W hW
      · simp only [hj, ↓reduceDIte]
        rfl
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at hW ⊢
        have hws' : ExtendsW ws₀ (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]) := hws.trans (extendsW_push ws _)
        have hh : guardAddr ws₀ h < ws.length := lt_of_lt_of_le (guardAddr_lt h0 h) hws.length_le
        have hW' : ExtendsW (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]) W := (refDropW_ext P ws₀ j _ b n _).trans hW
        rw [ih j hj ws.length b n (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]) (by simp) hws' W hW,
          groupWordValue_mul_of_extendsW leaf hx hh hW',
          groupWordValue_guardAddr_of_extendsW leaf h0 (hws'.trans hW') h]
      · simp only [hj, ↓reduceDIte]
        rfl
  | _ => rfl

/-- **The letters of a node between two places with group-word members read the letters of the node between them**
at the values of any extension of the words, the decorations read at the shared words. -/
theorem refSliceW_val {G : Type} [Group G] (leaf : ℕ → G) (h0 : ws₀[0]? = some .one) :
    ∀ (i x : ℕ) (b : Bool) (s e : ℕ) (ws : List GroupWordNode), x < ws.length → ExtendsW ws₀ ws →
      ∀ W, ExtendsW (refSliceW (R := R) P ws₀ i x b s e ws).2 W →
        (refSliceW (R := R) P ws₀ i x b s e ws).1.map (groupWordValue W leaf) =
          refSliceM P (groupWordValue ws₀ leaf) i (groupWordValue W leaf x) b s e := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b s e ws hx hws W hW
  rw [refSliceW] at hW ⊢
  rw [refSliceM]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte] at hW ⊢
    exact refTakeW_val P ws₀ leaf h0 i x b e ws hx hws W hW
  simp only [hs, ↓reduceIte] at hW ⊢
  by_cases hle : P.len i ≤ e
  · simp only [hle, ↓reduceIte] at hW ⊢
    exact refDropW_val P ws₀ leaf h0 i x b s ws hx hws W hW
  simp only [hle, ↓reduceIte] at hW ⊢
  generalize hn : P.node i = nd at hW ⊢
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte] at hW ⊢
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hW ⊢
            by_cases her : e ≤ P.len r
            · simp only [her, ↓reduceIte] at hW ⊢
              exact ih r hr x false s e ws hx hws W hW
            · simp only [her, ↓reduceIte] at hW ⊢
              by_cases hsr : P.len r ≤ s
              · simp only [hsr, ↓reduceIte] at hW ⊢
                exact ih l hl x false (s - P.len r) (e - P.len r) ws hx hws W hW
              · simp only [hsr, ↓reduceIte] at hW ⊢
                have he₁ := refDropW_ext (R := R) P ws₀ r x false s ws
                simp only [DecoSel.map,
                  refDropW_val P ws₀ leaf h0 r x false s ws hx hws W ((refTakeW_ext P ws₀ l x false _ _).trans hW),
                  refTakeW_val P ws₀ leaf h0 l x false (e - P.len r) _ (lt_of_lt_of_le hx he₁.length_le)
                    (hws.trans he₁) W hW]
          · simp only [↓reduceIte] at hW ⊢
            by_cases hel : e ≤ P.len l
            · simp only [hel, ↓reduceIte] at hW ⊢
              exact ih l hl x true s e ws hx hws W hW
            · simp only [hel, ↓reduceIte] at hW ⊢
              by_cases hsl : P.len l ≤ s
              · simp only [hsl, ↓reduceIte] at hW ⊢
                exact ih r hr x true (s - P.len l) (e - P.len l) ws hx hws W hW
              · simp only [hsl, ↓reduceIte] at hW ⊢
                have he₁ := refDropW_ext (R := R) P ws₀ l x true s ws
                simp only [DecoSel.map,
                  refDropW_val P ws₀ leaf h0 l x true s ws hx hws W ((refTakeW_ext P ws₀ r x true _ _).trans hW),
                  refTakeW_val P ws₀ leaf h0 r x true (e - P.len l) _ (lt_of_lt_of_le hx he₁.length_le)
                    (hws.trans he₁) W hW]
        · simp only [hl, hr, ↓reduceDIte] at hW ⊢
          exact ih l hl x b s e ws hx hws W hW
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte] at hW ⊢
          exact ih r hr x b s e ws hx hws W hW
        · simp only [hl, hr, ↓reduceDIte]
          rfl
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at hW ⊢
        exact ih j hj x (!b) s e ws hx hws W hW
      · simp only [hj, ↓reduceDIte]
        rfl
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at hW ⊢
        have hws' : ExtendsW ws₀ (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]) := hws.trans (extendsW_push ws _)
        have hh : guardAddr ws₀ h < ws.length := lt_of_lt_of_le (guardAddr_lt h0 h) hws.length_le
        have hW' : ExtendsW (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]) W :=
          (refSliceW_ext P ws₀ j _ b s e _).trans hW
        rw [ih j hj ws.length b s e (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]) (by simp) hws' W hW,
          groupWordValue_mul_of_extendsW leaf hx hh hW',
          groupWordValue_guardAddr_of_extendsW leaf h0 (hws'.trans hW') h]
      · simp only [hj, ↓reduceDIte]
        rfl
  | _ => rfl

end Words

/-! ## The appended words alone -/

section Appended

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram) (ws₀ : List GroupWordNode)

/-- **The first `n` letters of a node with group-word members after `N` words**: the term and the words it appends,
the first of them at the address `N`. -/
def refTakeV (i x : ℕ) (b : Bool) (n N : ℕ) : DecoSel R ℕ × List GroupWordNode :=
  if P.len i ≤ n then (.ref i x b, []) else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if n ≤ P.len l then refTakeV l x true n N
            else (.cat (.ref l x true) (refTakeV r x true (n - P.len l) N).1, (refTakeV r x true (n - P.len l) N).2)
          else
            if n ≤ P.len r then refTakeV r x false n N
            else (.cat (.ref r x false) (refTakeV l x false (n - P.len r) N).1,
              (refTakeV l x false (n - P.len r) N).2)
        else refTakeV l x b n N
      else if _hr : r < i then refTakeV r x b n N else (.lit [], [])
  | .dual j => if _hj : j < i then refTakeV j x (!b) n N else (.lit [], [])
  | .deco h j =>
      if _hj : j < i then ((refTakeV j N b n (N + 1)).1, .mul x (guardAddr ws₀ h) :: (refTakeV j N b n (N + 1)).2)
      else (.lit [], [])
  | _ => (.lit [], [])
termination_by i
decreasing_by all_goals assumption

/-- **All but the first `n` letters of a node with group-word members after `N` words.** -/
def refDropV (i x : ℕ) (b : Bool) (n N : ℕ) : DecoSel R ℕ × List GroupWordNode :=
  if n = 0 then (.ref i x b, []) else
  if P.len i ≤ n then (.lit [], []) else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if P.len l ≤ n then refDropV r x true (n - P.len l) N
            else (.cat (refDropV l x true n N).1 (.ref r x true), (refDropV l x true n N).2)
          else
            if P.len r ≤ n then refDropV l x false (n - P.len r) N
            else (.cat (refDropV r x false n N).1 (.ref l x false), (refDropV r x false n N).2)
        else refDropV l x b n N
      else if _hr : r < i then refDropV r x b n N else (.lit [], [])
  | .dual j => if _hj : j < i then refDropV j x (!b) n N else (.lit [], [])
  | .deco h j =>
      if _hj : j < i then ((refDropV j N b n (N + 1)).1, .mul x (guardAddr ws₀ h) :: (refDropV j N b n (N + 1)).2)
      else (.lit [], [])
  | _ => (.lit [], [])
termination_by i
decreasing_by all_goals assumption

/-- **The letters of a node between two places with group-word members after `N` words.** -/
def refSliceV (i x : ℕ) (b : Bool) (s e N : ℕ) : DecoSel R ℕ × List GroupWordNode :=
  if s = 0 then refTakeV P ws₀ i x b e N else
  if P.len i ≤ e then refDropV P ws₀ i x b s N else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if e ≤ P.len l then refSliceV l x true s e N
            else if P.len l ≤ s then refSliceV r x true (s - P.len l) (e - P.len l) N
            else (.cat (refDropV P ws₀ l x true s N).1
                (refTakeV P ws₀ r x true (e - P.len l) (N + (refDropV (R := R) P ws₀ l x true s N).2.length)).1,
              (refDropV (R := R) P ws₀ l x true s N).2 ++
                (refTakeV (R := R) P ws₀ r x true (e - P.len l)
                  (N + (refDropV (R := R) P ws₀ l x true s N).2.length)).2)
          else
            if e ≤ P.len r then refSliceV r x false s e N
            else if P.len r ≤ s then refSliceV l x false (s - P.len r) (e - P.len r) N
            else (.cat (refDropV P ws₀ r x false s N).1
                (refTakeV P ws₀ l x false (e - P.len r) (N + (refDropV (R := R) P ws₀ r x false s N).2.length)).1,
              (refDropV (R := R) P ws₀ r x false s N).2 ++
                (refTakeV (R := R) P ws₀ l x false (e - P.len r)
                  (N + (refDropV (R := R) P ws₀ r x false s N).2.length)).2)
        else refSliceV l x b s e N
      else if _hr : r < i then refSliceV r x b s e N else (.lit [], [])
  | .dual j => if _hj : j < i then refSliceV j x (!b) s e N else (.lit [], [])
  | .deco h j =>
      if _hj : j < i then
        ((refSliceV j N b s e (N + 1)).1, .mul x (guardAddr ws₀ h) :: (refSliceV j N b s e (N + 1)).2)
      else (.lit [], [])
  | _ => (.lit [], [])
termination_by i
decreasing_by all_goals assumption

/-- **The first letters of a node with group-word members append their words after the words they are given.** -/
theorem refTakeW_eq : ∀ (i x : ℕ) (b : Bool) (n : ℕ) (ws : List GroupWordNode),
    refTakeW (R := R) P ws₀ i x b n ws =
      ((refTakeV (R := R) P ws₀ i x b n ws.length).1, ws ++ (refTakeV (R := R) P ws₀ i x b n ws.length).2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n ws
  rw [refTakeW, refTakeV]
  by_cases hle : P.len i ≤ n
  · simp [hle]
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hnr : n ≤ P.len r
            · simp only [hnr, ↓reduceIte]
              exact ih r hr x false n ws
            · simp only [hnr, ↓reduceIte, ih l hl x false (n - P.len r) ws]
          · simp only [↓reduceIte]
            by_cases hnl : n ≤ P.len l
            · simp only [hnl, ↓reduceIte]
              exact ih l hl x true n ws
            · simp only [hnl, ↓reduceIte, ih r hr x true (n - P.len l) ws]
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl x b n ws
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr x b n ws
        · simp [hl, hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj x (!b) n ws
      · simp [hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte, ih j hj ws.length b n (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]),
          List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
      · simp [hj]
  | _ => simp

/-- **All but the first letters of a node with group-word members append their words after the words they are
given.** -/
theorem refDropW_eq : ∀ (i x : ℕ) (b : Bool) (n : ℕ) (ws : List GroupWordNode),
    refDropW (R := R) P ws₀ i x b n ws =
      ((refDropV (R := R) P ws₀ i x b n ws.length).1, ws ++ (refDropV (R := R) P ws₀ i x b n ws.length).2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n ws
  rw [refDropW, refDropV]
  by_cases hn0 : n = 0
  · simp [hn0]
  simp only [hn0, ↓reduceIte]
  by_cases hle : P.len i ≤ n
  · simp [hle]
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hnr : P.len r ≤ n
            · simp only [hnr, ↓reduceIte]
              exact ih l hl x false _ ws
            · simp only [hnr, ↓reduceIte, ih r hr x false n ws]
          · simp only [↓reduceIte]
            by_cases hnl : P.len l ≤ n
            · simp only [hnl, ↓reduceIte]
              exact ih r hr x true _ ws
            · simp only [hnl, ↓reduceIte, ih l hl x true n ws]
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl x b n ws
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr x b n ws
        · simp [hl, hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj x (!b) n ws
      · simp [hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte, ih j hj ws.length b n (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]),
          List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
      · simp [hj]
  | _ => simp

/-- **The letters of a node between two places with group-word members append their words after the words they are
given.** -/
theorem refSliceW_eq : ∀ (i x : ℕ) (b : Bool) (s e : ℕ) (ws : List GroupWordNode),
    refSliceW (R := R) P ws₀ i x b s e ws =
      ((refSliceV (R := R) P ws₀ i x b s e ws.length).1, ws ++ (refSliceV (R := R) P ws₀ i x b s e ws.length).2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b s e ws
  rw [refSliceW, refSliceV]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    exact refTakeW_eq P ws₀ i x b e ws
  simp only [hs, ↓reduceIte]
  by_cases hle : P.len i ≤ e
  · simp only [hle, ↓reduceIte]
    exact refDropW_eq P ws₀ i x b s ws
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases her : e ≤ P.len r
            · simp only [her, ↓reduceIte]
              exact ih r hr x false s e ws
            · simp only [her, ↓reduceIte]
              by_cases hsr : P.len r ≤ s
              · simp only [hsr, ↓reduceIte]
                exact ih l hl x false _ _ ws
              · simp only [hsr, ↓reduceIte, refDropW_eq P ws₀ r x false s ws, refTakeW_eq P ws₀ l x false _ _,
                  List.length_append, List.append_assoc]
          · simp only [↓reduceIte]
            by_cases hel : e ≤ P.len l
            · simp only [hel, ↓reduceIte]
              exact ih l hl x true s e ws
            · simp only [hel, ↓reduceIte]
              by_cases hsl : P.len l ≤ s
              · simp only [hsl, ↓reduceIte]
                exact ih r hr x true _ _ ws
              · simp only [hsl, ↓reduceIte, refDropW_eq P ws₀ l x true s ws, refTakeW_eq P ws₀ r x true _ _,
                  List.length_append, List.append_assoc]
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl x b s e ws
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr x b s e ws
        · simp [hl, hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj x (!b) s e ws
      · simp [hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte, ih j hj ws.length b s e (ws ++ [GroupWordNode.mul x (guardAddr ws₀ h)]),
          List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
      · simp [hj]
  | _ => simp

/-- **The number of words appended by the first letters of a node** depends on neither the member nor the words
before. -/
theorem length_refTakeV : ∀ (i x : ℕ) (b : Bool) (n N x' N' : ℕ),
    (refTakeV (R := R) P ws₀ i x b n N).2.length = (refTakeV (R := R) P ws₀ i x' b n N').2.length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n N x' N'
  conv_lhs => rw [refTakeV]
  conv_rhs => rw [refTakeV]
  by_cases hle : P.len i ≤ n
  · simp [hle]
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hnr : n ≤ P.len r
            · simp only [hnr, ↓reduceIte]
              exact ih r hr x false n N x' N'
            · simp only [hnr, ↓reduceIte]
              exact ih l hl x false _ N x' N'
          · simp only [↓reduceIte]
            by_cases hnl : n ≤ P.len l
            · simp only [hnl, ↓reduceIte]
              exact ih l hl x true n N x' N'
            · simp only [hnl, ↓reduceIte]
              exact ih r hr x true _ N x' N'
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl x b n N x' N'
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr x b n N x' N'
        · simp [hl, hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj x (!b) n N x' N'
      · simp [hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte, List.length_cons]
        rw [ih j hj N b n (N + 1) N' (N' + 1)]
      · simp [hj]
  | _ => simp

/-- **The number of words appended by all but the first letters of a node** depends on neither the member nor the
words before. -/
theorem length_refDropV : ∀ (i x : ℕ) (b : Bool) (n N x' N' : ℕ),
    (refDropV (R := R) P ws₀ i x b n N).2.length = (refDropV (R := R) P ws₀ i x' b n N').2.length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n N x' N'
  conv_lhs => rw [refDropV]
  conv_rhs => rw [refDropV]
  by_cases hn0 : n = 0
  · simp [hn0]
  simp only [hn0, ↓reduceIte]
  by_cases hle : P.len i ≤ n
  · simp [hle]
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hnr : P.len r ≤ n
            · simp only [hnr, ↓reduceIte]
              exact ih l hl x false _ N x' N'
            · simp only [hnr, ↓reduceIte]
              exact ih r hr x false n N x' N'
          · simp only [↓reduceIte]
            by_cases hnl : P.len l ≤ n
            · simp only [hnl, ↓reduceIte]
              exact ih r hr x true _ N x' N'
            · simp only [hnl, ↓reduceIte]
              exact ih l hl x true n N x' N'
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl x b n N x' N'
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr x b n N x' N'
        · simp [hl, hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj x (!b) n N x' N'
      · simp [hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte, List.length_cons]
        rw [ih j hj N b n (N + 1) N' (N' + 1)]
      · simp [hj]
  | _ => simp

/-- **The number of words appended by the letters of a node between two places** depends on neither the member nor
the words before. -/
theorem length_refSliceV : ∀ (i x : ℕ) (b : Bool) (s e N x' N' : ℕ),
    (refSliceV (R := R) P ws₀ i x b s e N).2.length = (refSliceV (R := R) P ws₀ i x' b s e N').2.length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b s e N x' N'
  conv_lhs => rw [refSliceV]
  conv_rhs => rw [refSliceV]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    exact length_refTakeV P ws₀ i x b e N x' N'
  simp only [hs, ↓reduceIte]
  by_cases hle : P.len i ≤ e
  · simp only [hle, ↓reduceIte]
    exact length_refDropV P ws₀ i x b s N x' N'
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases her : e ≤ P.len r
            · simp only [her, ↓reduceIte]
              exact ih r hr x false s e N x' N'
            · simp only [her, ↓reduceIte]
              by_cases hsr : P.len r ≤ s
              · simp only [hsr, ↓reduceIte]
                exact ih l hl x false _ _ N x' N'
              · simp only [hsr, ↓reduceIte, List.length_append]
                congr 1
                · exact length_refDropV P ws₀ r x false s N x' N'
                · exact length_refTakeV P ws₀ l x false _ _ x' _
          · simp only [↓reduceIte]
            by_cases hel : e ≤ P.len l
            · simp only [hel, ↓reduceIte]
              exact ih l hl x true s e N x' N'
            · simp only [hel, ↓reduceIte]
              by_cases hsl : P.len l ≤ s
              · simp only [hsl, ↓reduceIte]
                exact ih r hr x true _ _ N x' N'
              · simp only [hsl, ↓reduceIte, List.length_append]
                congr 1
                · exact length_refDropV P ws₀ l x true s N x' N'
                · exact length_refTakeV P ws₀ r x true _ _ x' _
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl x b s e N x' N'
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr x b s e N x' N'
        · simp [hl, hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj x (!b) s e N x' N'
      · simp [hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte, List.length_cons]
        rw [ih j hj N b s e (N + 1) N' (N' + 1)]
      · simp [hj]
  | _ => simp

end Appended

/-! ## The merged values with group-word members -/

section Merge

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- The members of a concatenation of terms read through a map are those of the terms. -/
theorem map_catTerms {M M' : Type} (f : M → M') : ∀ ts : List (DecoSel R₀ M),
    (catTerms ts).map f = catTerms (ts.map (DecoSel.map f))
  | [] => rfl
  | t :: ts => by simp only [catTerms, List.map_cons, DecoSel.map, map_catTerms f ts]

variable (P : DecoProgram) (ws₀ : List GroupWordNode)

/-- **The node, member address, orientation and places of a block** of the stretch piece `(w, b, ·, ·, p)`: a block
on the rails at the node of the piece under the first word (the unit); a block off the rails at the node of the
reference of its part, at its places among the letters off the rails, under the guarded member of the part. -/
def blockArgsW (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) : Bool × ℕ × ℕ × ℕ → ℕ × ℕ × Bool × ℕ × ℕ
  | (true, x, n, _) => (w, 0, b, x, x + n)
  | (false, x, n, k) =>
      match p.bind (leafRef τ) with
      | some (j, m, b') => (j, guardAddr ws₀ m, b', k, k + n)
      | none => (w, 0, b, x, x + n)

/-- The block arguments lie inside the base program. -/
theorem blockArgsW_lt (h0 : ws₀[0]? = some .one) (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ)
    (blk : Bool × ℕ × ℕ × ℕ) : (blockArgsW ws₀ τ w b p blk).2.1 < ws₀.length := by
  have h0l : 0 < ws₀.length := (List.getElem?_eq_some_iff.mp h0).1
  obtain ⟨f, x, n, k⟩ := blk
  cases f with
  | true => exact h0l
  | false =>
      simp only [blockArgsW]
      rcases p.bind (leafRef τ) with _ | ⟨j, m, b'⟩
      · exact h0l
      · exact guardAddr_lt h0 m

/-- **A block read through its arguments is the term of the block**, the member read at any extension of the
shared words. -/
theorem blockTerm_eq_args {G : Type} [Group G] (leaf : ℕ → G) (h0 : ws₀[0]? = some .one) {W : List GroupWordNode}
    (hW : ExtendsW ws₀ W) (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) (blk : Bool × ℕ × ℕ × ℕ) :
    refSliceM P (groupWordValue ws₀ leaf) (blockArgsW ws₀ τ w b p blk).1
        (groupWordValue W leaf (blockArgsW ws₀ τ w b p blk).2.1) (blockArgsW ws₀ τ w b p blk).2.2.1
        (blockArgsW ws₀ τ w b p blk).2.2.2.1 (blockArgsW ws₀ τ w b p blk).2.2.2.2 =
      blockTerm (R₀ := R₀) P (groupWordValue ws₀ leaf) τ w b p blk := by
  obtain ⟨f, x, n, k⟩ := blk
  cases f with
  | true => simp only [blockArgsW, blockTerm, groupWordValue_zero_of_extendsW leaf h0 hW]
  | false =>
      simp only [blockArgsW, blockTerm]
      rcases p.bind (leafRef τ) with _ | ⟨j, m, b'⟩
      · simp only [groupWordValue_zero_of_extendsW leaf h0 hW]
      · simp only [groupWordValue_guardAddr_of_extendsW leaf h0 hW]

/-- **The term of a block with its member an address**, with the words it appends. -/
def blockTermW (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) (blk : Bool × ℕ × ℕ × ℕ)
    (ws : List GroupWordNode) : DecoSel R₀ ℕ × List GroupWordNode :=
  refSliceW P ws₀ (blockArgsW ws₀ τ w b p blk).1 (blockArgsW ws₀ τ w b p blk).2.1 (blockArgsW ws₀ τ w b p blk).2.2.1
    (blockArgsW ws₀ τ w b p blk).2.2.2.1 (blockArgsW ws₀ τ w b p blk).2.2.2.2 ws

/-- **The terms of the blocks in order**, the words threaded through. -/
def blocksW (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) :
    List (Bool × ℕ × ℕ × ℕ) → List GroupWordNode → List (DecoSel R₀ ℕ) × List GroupWordNode
  | [], ws => ([], ws)
  | blk :: blks, ws =>
      ((blockTermW P ws₀ τ w b p blk ws).1 :: (blocksW τ w b p blks (blockTermW P ws₀ τ w b p blk ws).2).1,
        (blocksW τ w b p blks (blockTermW P ws₀ τ w b p blk ws).2).2)

/-- The block terms extend the program. -/
theorem blocksW_ext (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) :
    ∀ (blks : List (Bool × ℕ × ℕ × ℕ)) (ws : List GroupWordNode), ExtendsW ws (blocksW P ws₀ τ w b p blks ws).2
  | [], ws => extendsW_refl ws
  | _ :: blks, ws => (refSliceW_ext P ws₀ _ _ _ _ _ ws).trans (blocksW_ext τ w b p blks _)

/-- The block terms extend the program and keep the values. -/
theorem blocksW_val {G : Type} [Group G] (leaf : ℕ → G) (h0 : ws₀[0]? = some .one) (τ : DecoSel R₀ ℕ) (w : ℕ)
    (b : Bool) (p : Option ℕ) : ∀ (blks : List (Bool × ℕ × ℕ × ℕ)) (ws : List GroupWordNode), ExtendsW ws₀ ws →
      ∀ W, ExtendsW (blocksW P ws₀ τ w b p blks ws).2 W →
        (blocksW P ws₀ τ w b p blks ws).1.map (DecoSel.map (groupWordValue W leaf)) =
          blks.map (blockTerm (R₀ := R₀) P (groupWordValue ws₀ leaf) τ w b p)
  | [], _, _, _, _ => rfl
  | blk :: blks, ws, hws, W, hW => by
      have hq : ExtendsW ws (blockTermW P ws₀ τ w b p blk ws).2 := refSliceW_ext (R := R₀) P ws₀ _ _ _ _ _ ws
      have hr := blocksW_ext P ws₀ τ w b p blks (blockTermW P ws₀ τ w b p blk ws).2
      simp only [blocksW, List.map_cons] at hW ⊢
      have hW₀ : ExtendsW ws₀ W := hws.trans (hq.trans (hr.trans hW))
      rw [blocksW_val leaf h0 τ w b p blks (blockTermW P ws₀ τ w b p blk ws).2 (hws.trans hq) W hW]
      congr 1
      unfold blockTermW
      rw [refSliceW_val P ws₀ leaf h0 _ _ _ _ _ ws
        (lt_of_lt_of_le (blockArgsW_lt ws₀ h0 τ w b p blk) hws.length_le) hws W (hr.trans hW),
        blockTerm_eq_args P ws₀ leaf h0 hW₀]

/-- **The term of a piece with its member an address**, with the words it appends: an explicit word as itself, a
stretch block by block. -/
def pieceTermW (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (q : KeyPiece R₀) (ws : List GroupWordNode) :
    DecoSel R₀ ℕ × List GroupWordNode :=
  match q with
  | .inl s => (.lit s, ws)
  | .inr (w, b, s, e, p) =>
      (catTerms (blocksW P ws₀ τ w b p (railBlocks rail (decoWordAt P w b) s e) ws).1,
        (blocksW P ws₀ τ w b p (railBlocks rail (decoWordAt P w b) s e) ws).2)

/-- A piece term extends the program. -/
theorem pieceTermW_ext (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (q : KeyPiece R₀) (ws : List GroupWordNode) :
    ExtendsW ws (pieceTermW P ws₀ rail τ q ws).2 := by
  rcases q with s | ⟨w, b, s, e, p⟩
  · exact extendsW_refl ws
  · exact blocksW_ext P ws₀ τ w b p _ ws

/-- **The term of a piece with its member an address reads the term of the piece** at the values of any extension of
the words. -/
theorem pieceTermW_val {G : Type} [Group G] (leaf : ℕ → G) (h0 : ws₀[0]? = some .one) (rail : Letter → Bool)
    (τ : DecoSel R₀ ℕ) (q : KeyPiece R₀) {ws : List GroupWordNode} (hws : ExtendsW ws₀ ws) {W : List GroupWordNode}
    (hW : ExtendsW (pieceTermW P ws₀ rail τ q ws).2 W) :
    (pieceTermW P ws₀ rail τ q ws).1.map (groupWordValue W leaf) =
      pieceTerm P (groupWordValue ws₀ leaf) rail τ q := by
  rcases q with s | ⟨w, b, s, e, p⟩
  · rfl
  · simp only [pieceTermW, pieceTerm] at hW ⊢
    rw [map_catTerms, blocksW_val P ws₀ leaf h0 τ w b p _ ws hws W hW]

/-- **The terms of the pieces in order**, the words threaded through. -/
def pieceTermsW (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) : List (KeyPiece R₀) → List GroupWordNode →
    List (DecoSel R₀ ℕ) × List GroupWordNode
  | [], ws => ([], ws)
  | q :: qs, ws =>
      ((pieceTermW P ws₀ rail τ q ws).1 :: (pieceTermsW rail τ qs (pieceTermW P ws₀ rail τ q ws).2).1,
        (pieceTermsW rail τ qs (pieceTermW P ws₀ rail τ q ws).2).2)

/-- The piece terms extend the program. -/
theorem pieceTermsW_ext (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) :
    ∀ (qs : List (KeyPiece R₀)) (ws : List GroupWordNode), ExtendsW ws (pieceTermsW P ws₀ rail τ qs ws).2
  | [], ws => extendsW_refl ws
  | q :: qs, ws => (pieceTermW_ext P ws₀ rail τ q ws).trans (pieceTermsW_ext rail τ qs _)

/-- The piece terms extend the program and keep the values. -/
theorem pieceTermsW_val {G : Type} [Group G] (leaf : ℕ → G) (h0 : ws₀[0]? = some .one) (rail : Letter → Bool)
    (τ : DecoSel R₀ ℕ) : ∀ (qs : List (KeyPiece R₀)) (ws : List GroupWordNode), ExtendsW ws₀ ws →
      ∀ W, ExtendsW (pieceTermsW P ws₀ rail τ qs ws).2 W →
        (pieceTermsW P ws₀ rail τ qs ws).1.map (DecoSel.map (groupWordValue W leaf)) =
          qs.map (pieceTerm P (groupWordValue ws₀ leaf) rail τ)
  | [], _, _, _, _ => rfl
  | q :: qs, ws, hws, W, hW => by
      have hq := pieceTermW_ext P ws₀ rail τ q ws
      have hr := pieceTermsW_ext P ws₀ rail τ qs (pieceTermW P ws₀ rail τ q ws).2
      simp only [pieceTermsW, List.map_cons] at hW ⊢
      rw [pieceTermW_val P ws₀ leaf h0 rail τ q hws (hr.trans hW),
        pieceTermsW_val leaf h0 rail τ qs _ (hws.trans hq) W hW]

/-- **The value of a key with its rails put back, the members addresses of group words**: the compact value with its
members guarded where no piece carries a rail, the terms of the pieces otherwise. -/
def mergeKeyW (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀)) (ws : List GroupWordNode) :
    DecoSel R₀ ℕ × List GroupWordNode :=
  if pieces.any (pieceHasRail P rail) then
    (catTerms (pieceTermsW P ws₀ rail τ pieces ws).1, (pieceTermsW P ws₀ rail τ pieces ws).2)
  else (τ.map (guardAddr ws₀), ws)

/-- Merging a key extends the program. -/
theorem mergeKeyW_ext (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀))
    (ws : List GroupWordNode) : ExtendsW ws (mergeKeyW P ws₀ rail τ pieces ws).2 := by
  unfold mergeKeyW
  split_ifs
  · exact pieceTermsW_ext P ws₀ rail τ pieces ws
  · exact extendsW_refl ws

/-- **The value of a key with group-word members reads the value of the key with its rails put back** at the values
of any extension of the words. -/
theorem mergeKeyW_val {G : Type} [Group G] (leaf : ℕ → G) (h0 : ws₀[0]? = some .one) (rail : Letter → Bool)
    (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀)) {ws : List GroupWordNode} (hws : ExtendsW ws₀ ws)
    {W : List GroupWordNode} (hW : ExtendsW (mergeKeyW P ws₀ rail τ pieces ws).2 W) :
    (mergeKeyW P ws₀ rail τ pieces ws).1.map (groupWordValue W leaf) =
      mergeKey P (groupWordValue ws₀ leaf) rail τ pieces := by
  unfold mergeKeyW at hW ⊢
  unfold mergeKey
  split_ifs at hW ⊢
  · dsimp only at hW ⊢
    rw [map_catTerms, pieceTermsW_val P ws₀ leaf h0 rail τ pieces ws hws W hW]
  · dsimp only at hW ⊢
    rw [decoSel_map_map]
    congr 1
    funext m
    exact groupWordValue_guardAddr_of_extendsW leaf h0 (hws.trans hW) m

/-- **The merged values of the keys in order**, the members addresses of group words, the words threaded through. -/
def mergeTurnsW (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀))) :
    List ℕ → List GroupWordNode → List (ℕ × DecoSel R₀ ℕ) × List GroupWordNode
  | [], ws => ([], ws)
  | off :: offs, ws =>
      ((off, (mergeKeyW P ws₀ rail ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD []) ws).1) ::
          (mergeTurnsW rail turns origs offs
            (mergeKeyW P ws₀ rail ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD []) ws).2).1,
        (mergeTurnsW rail turns origs offs
          (mergeKeyW P ws₀ rail ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD []) ws).2).2)

/-- Merging the turns extends the program. -/
theorem mergeTurnsW_ext (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ))
    (origs : List (ℕ × List (KeyPiece R₀))) :
    ∀ (offs : List ℕ) (ws : List GroupWordNode), ExtendsW ws (mergeTurnsW P ws₀ rail turns origs offs ws).2
  | [], ws => extendsW_refl ws
  | _ :: offs, ws => (mergeKeyW_ext P ws₀ rail _ _ ws).trans (mergeTurnsW_ext rail turns origs offs _)

/-- **The merged values of the keys with group-word members read the values of the keys with their rails put back**
at the values of any extension of the words. -/
theorem mergeTurnsW_val {G : Type} [Group G] (leaf : ℕ → G) (h0 : ws₀[0]? = some .one) (rail : Letter → Bool)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀))) :
    ∀ (offs : List ℕ) (ws : List GroupWordNode), ExtendsW ws₀ ws →
      ∀ W, ExtendsW (mergeTurnsW P ws₀ rail turns origs offs ws).2 W →
        (mergeTurnsW P ws₀ rail turns origs offs ws).1.map (fun t => (t.1, t.2.map (groupWordValue W leaf))) =
          offs.map fun off => (off, mergeKey P (groupWordValue ws₀ leaf) rail ((turns.lookup off).getD (.lit []))
            ((origs.lookup off).getD []))
  | [], _, _, _, _ => rfl
  | off :: offs, ws, hws, W, hW => by
      have hk := mergeKeyW_ext P ws₀ rail ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD []) ws
      have hr := mergeTurnsW_ext P ws₀ rail turns origs offs
        (mergeKeyW P ws₀ rail ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD []) ws).2
      simp only [mergeTurnsW, List.map_cons] at hW ⊢
      rw [mergeKeyW_val P ws₀ leaf h0 rail _ _ hws (hr.trans hW),
        mergeTurnsW_val leaf h0 rail turns origs offs _ (hws.trans hk) W hW]

/-- **The keys of the merged table**: the keys of the compact values, then those of the pieces. -/
def mergeKeys (turns : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀))) : List ℕ :=
  turns.map Prod.fst ++ origs.map Prod.fst

/-- A value at a key of a list built key by key. -/
theorem lookup_map_keyed {β : Type} (F : ℕ → β) : ∀ (offs : List ℕ) (off : ℕ),
    (offs.map fun o => (o, F o)).lookup off = if off ∈ offs then some (F off) else none
  | [], _ => by simp
  | o :: offs, off => by
      by_cases h : off = o
      · subst h
        simp
      · have hb : (off == o) = false := by simpa using h
        simp only [List.map_cons, List.lookup, hb, lookup_map_keyed F offs off, List.mem_cons, h, false_or]

/-- **The merged table reads the merged oracle at every key**: at the keys of the compact values and of the pieces,
the values with group-word members read at the values of any extension of the words are the values of the keys with
their rails put back; at every other key both are the empty word. -/
theorem lookup_mergeTurnsW {G : Type} [Group G] (leaf : ℕ → G) (h0 : ws₀[0]? = some .one) (rail : Letter → Bool)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀))) {ws : List GroupWordNode}
    (hws : ExtendsW ws₀ ws) {W : List GroupWordNode}
    (hW : ExtendsW (mergeTurnsW P ws₀ rail turns origs (mergeKeys turns origs) ws).2 W) (off : ℕ) :
    ((((mergeTurnsW P ws₀ rail turns origs (mergeKeys turns origs) ws).1.map
        fun t => (t.1, t.2.map (groupWordValue W leaf))).lookup off).getD (.lit [])) =
      mergedOracle P (groupWordValue ws₀ leaf) rail turns (fun o => (origs.lookup o).getD []) off := by
  rw [mergeTurnsW_val P ws₀ leaf h0 rail turns origs _ ws hws W hW, lookup_map_keyed]
  split_ifs with hmem
  · rfl
  · rw [mergeKeys, List.mem_append, not_or] at hmem
    simp only [Option.getD_none, mergedOracle, lookup_eq_none_of_not_mem turns off hmem.1,
      lookup_eq_none_of_not_mem origs off hmem.2, mergeKey, List.any_nil, Bool.false_eq_true, ↓reduceIte,
      DecoSel.map]

/-! ### The appended words alone, piece by piece and key by key -/

/-- **The term of a piece and the words it appends after `N` words.** -/
def blockTermV (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) (blk : Bool × ℕ × ℕ × ℕ) (N : ℕ) :
    DecoSel R₀ ℕ × List GroupWordNode :=
  refSliceV P ws₀ (blockArgsW ws₀ τ w b p blk).1 (blockArgsW ws₀ τ w b p blk).2.1 (blockArgsW ws₀ τ w b p blk).2.2.1
    (blockArgsW ws₀ τ w b p blk).2.2.2.1 (blockArgsW ws₀ τ w b p blk).2.2.2.2 N

/-- **The number of words a block appends.** -/
def blockCount (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) (blk : Bool × ℕ × ℕ × ℕ) : ℕ :=
  (blockTermV P ws₀ τ w b p blk 0).2.length

/-- The value form of a block term adds its block count of nodes. -/
theorem length_blockTermV (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) (blk : Bool × ℕ × ℕ × ℕ) (N : ℕ) :
    (blockTermV P ws₀ τ w b p blk N).2.length = blockCount P ws₀ τ w b p blk :=
  length_refSliceV P ws₀ _ _ _ _ _ N _ 0

/-- **The terms of the blocks and the words they append after `N` words**, the blocks in order. -/
def blocksV (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) :
    List (Bool × ℕ × ℕ × ℕ) → ℕ → List (DecoSel R₀ ℕ) × List GroupWordNode
  | [], _ => ([], [])
  | blk :: blks, N =>
      ((blockTermV P ws₀ τ w b p blk N).1 :: (blocksV τ w b p blks (N + blockCount P ws₀ τ w b p blk)).1,
        (blockTermV P ws₀ τ w b p blk N).2 ++ (blocksV τ w b p blks (N + blockCount P ws₀ τ w b p blk)).2)

/-- The block terms are their value form appended to the program. -/
theorem blocksW_eq (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) :
    ∀ (blks : List (Bool × ℕ × ℕ × ℕ)) (ws : List GroupWordNode),
      blocksW P ws₀ τ w b p blks ws =
        ((blocksV P ws₀ τ w b p blks ws.length).1, ws ++ (blocksV P ws₀ τ w b p blks ws.length).2)
  | [], ws => by simp [blocksW, blocksV]
  | blk :: blks, ws => by
      have e : blockTermW P ws₀ τ w b p blk ws =
          ((blockTermV P ws₀ τ w b p blk ws.length).1, ws ++ (blockTermV P ws₀ τ w b p blk ws.length).2) :=
        refSliceW_eq (R := R₀) P ws₀ _ _ _ _ _ ws
      simp only [blocksW, blocksV, e, blocksW_eq τ w b p blks, List.length_append, length_blockTermV,
        List.append_assoc]

/-- The value form of the blocks adds the summed block counts of nodes. -/
theorem length_blocksV (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) :
    ∀ (blks : List (Bool × ℕ × ℕ × ℕ)) (N : ℕ),
      (blocksV P ws₀ τ w b p blks N).2.length = (blks.map (blockCount P ws₀ τ w b p)).sum
  | [], _ => rfl
  | blk :: blks, N => by
      simp only [blocksV, List.length_append, length_blockTermV, length_blocksV τ w b p blks, List.map_cons,
        List.sum_cons]

/-- The value form of a piece term at offset `N`: its selection and its new nodes. -/
def pieceTermV (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (q : KeyPiece R₀) (N : ℕ) :
    DecoSel R₀ ℕ × List GroupWordNode :=
  match q with
  | .inl s => (.lit s, [])
  | .inr (w, b, s, e, p) =>
      (catTerms (blocksV P ws₀ τ w b p (railBlocks rail (decoWordAt P w b) s e) N).1,
        (blocksV P ws₀ τ w b p (railBlocks rail (decoWordAt P w b) s e) N).2)

/-- A piece term is its value form appended to the program. -/
theorem pieceTermW_eq (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (q : KeyPiece R₀) (ws : List GroupWordNode) :
    pieceTermW P ws₀ rail τ q ws =
      ((pieceTermV P ws₀ rail τ q ws.length).1, ws ++ (pieceTermV P ws₀ rail τ q ws.length).2) := by
  rcases q with s | ⟨w, b, s, e, p⟩
  · simp [pieceTermW, pieceTermV]
  · simp only [pieceTermW, pieceTermV, blocksW_eq]

/-- **The number of words a piece appends.** -/
def pieceCount (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (q : KeyPiece R₀) : ℕ :=
  (pieceTermV P ws₀ rail τ q 0).2.length

/-- The value form of a piece term adds its piece count of nodes. -/
theorem length_pieceTermV (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (q : KeyPiece R₀) (N : ℕ) :
    (pieceTermV P ws₀ rail τ q N).2.length = pieceCount P ws₀ rail τ q := by
  rcases q with s | ⟨w, b, s, e, p⟩
  · rfl
  · simp only [pieceTermV, pieceCount, length_blocksV]

/-- **The terms of the pieces and the words they append after `N` words**, the pieces in order. -/
def piecesV (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) : List (KeyPiece R₀) → ℕ →
    List (DecoSel R₀ ℕ) × List GroupWordNode
  | [], _ => ([], [])
  | q :: qs, N =>
      ((pieceTermV P ws₀ rail τ q N).1 :: (piecesV rail τ qs (N + pieceCount P ws₀ rail τ q)).1,
        (pieceTermV P ws₀ rail τ q N).2 ++ (piecesV rail τ qs (N + pieceCount P ws₀ rail τ q)).2)

/-- The piece terms are their value form appended to the program. -/
theorem pieceTermsW_eq (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) :
    ∀ (qs : List (KeyPiece R₀)) (ws : List GroupWordNode),
      pieceTermsW P ws₀ rail τ qs ws =
        ((piecesV P ws₀ rail τ qs ws.length).1, ws ++ (piecesV P ws₀ rail τ qs ws.length).2)
  | [], ws => by simp [pieceTermsW, piecesV]
  | q :: qs, ws => by
      simp only [pieceTermsW, piecesV, pieceTermW_eq P ws₀ rail τ q ws, pieceTermsW_eq rail τ qs, List.length_append,
        length_pieceTermV, List.append_assoc]

/-- The value form of the pieces adds the summed piece counts of nodes. -/
theorem length_piecesV (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) : ∀ (qs : List (KeyPiece R₀)) (N : ℕ),
    (piecesV P ws₀ rail τ qs N).2.length = (qs.map (pieceCount P ws₀ rail τ)).sum
  | [], _ => rfl
  | q :: qs, N => by
      simp only [piecesV, List.length_append, length_pieceTermV, length_piecesV rail τ qs, List.map_cons,
        List.sum_cons]

/-- **The terms of the pieces read each at its own place**: the place of a piece is `N` plus the numbers of words
appended by the pieces before it. -/
theorem piecesV_eq (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) : ∀ (qs : List (KeyPiece R₀)) (N : ℕ),
    piecesV P ws₀ rail τ qs N =
      (qs.mapIdx fun j q => (pieceTermV P ws₀ rail τ q (N + ((qs.take j).map (pieceCount P ws₀ rail τ)).sum)).1,
        (qs.mapIdx fun j q =>
          (pieceTermV P ws₀ rail τ q (N + ((qs.take j).map (pieceCount P ws₀ rail τ)).sum)).2).flatten)
  | [], _ => rfl
  | q :: qs, N => by
      rw [piecesV, piecesV_eq rail τ qs (N + pieceCount P ws₀ rail τ q)]
      simp only [List.mapIdx_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons,
        List.map_cons, List.sum_cons, Nat.add_assoc, List.flatten_cons]

/-- **The value of a key with its rails put back and the words it appends after `N` words.** -/
def mergeKeyV (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀)) (N : ℕ) :
    DecoSel R₀ ℕ × List GroupWordNode :=
  if pieces.any (pieceHasRail P rail) then
    (catTerms (piecesV P ws₀ rail τ pieces N).1, (piecesV P ws₀ rail τ pieces N).2)
  else (τ.map (guardAddr ws₀), [])

/-- Merging a key is its value form appended to the program. -/
theorem mergeKeyW_eq (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀))
    (ws : List GroupWordNode) :
    mergeKeyW P ws₀ rail τ pieces ws =
      ((mergeKeyV P ws₀ rail τ pieces ws.length).1, ws ++ (mergeKeyV P ws₀ rail τ pieces ws.length).2) := by
  unfold mergeKeyW mergeKeyV
  split_ifs
  · simp only [pieceTermsW_eq]
  · simp

/-- **The number of words a key appends**: those of its pieces where a piece carries a rail, none otherwise. -/
def keyCount (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀)) : ℕ :=
  if pieces.any (pieceHasRail P rail) then (pieces.map (pieceCount P ws₀ rail τ)).sum else 0

/-- The value form of a merged key adds its key count of nodes. -/
theorem length_mergeKeyV (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀)) (N : ℕ) :
    (mergeKeyV P ws₀ rail τ pieces N).2.length = keyCount P ws₀ rail τ pieces := by
  unfold mergeKeyV keyCount
  split_ifs
  · exact length_piecesV P ws₀ rail τ pieces N
  · rfl

/-- The number of words appended at a key of a table and its pieces. -/
def keyCountAt (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀)))
    (off : ℕ) : ℕ :=
  keyCount P ws₀ rail ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD [])

/-- **The merged values of the keys in order and the words they append after `N` words.** -/
def turnsV (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀))) :
    List ℕ → ℕ → List (ℕ × DecoSel R₀ ℕ) × List GroupWordNode
  | [], _ => ([], [])
  | off :: offs, N =>
      ((off, (mergeKeyV P ws₀ rail ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD []) N).1) ::
          (turnsV rail turns origs offs (N + keyCountAt P ws₀ rail turns origs off)).1,
        (mergeKeyV P ws₀ rail ((turns.lookup off).getD (.lit [])) ((origs.lookup off).getD []) N).2 ++
          (turnsV rail turns origs offs (N + keyCountAt P ws₀ rail turns origs off)).2)

/-- Merging the turns is the value form appended to the program. -/
theorem mergeTurnsW_eq (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ))
    (origs : List (ℕ × List (KeyPiece R₀))) : ∀ (offs : List ℕ) (ws : List GroupWordNode),
      mergeTurnsW P ws₀ rail turns origs offs ws =
        ((turnsV P ws₀ rail turns origs offs ws.length).1, ws ++ (turnsV P ws₀ rail turns origs offs ws.length).2)
  | [], ws => by simp [mergeTurnsW, turnsV]
  | off :: offs, ws => by
      simp only [mergeTurnsW, turnsV, mergeKeyW_eq, mergeTurnsW_eq rail turns origs offs, List.length_append,
        length_mergeKeyV, keyCountAt, List.append_assoc]

/-- **The merged values of the keys read each at its own place**: the place of a key is `N` plus the numbers of words
appended at the keys before it. -/
theorem turnsV_eq (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀))) :
    ∀ (offs : List ℕ) (N : ℕ), turnsV P ws₀ rail turns origs offs N =
      (offs.mapIdx fun k off => (off, (mergeKeyV P ws₀ rail ((turns.lookup off).getD (.lit []))
          ((origs.lookup off).getD []) (N + ((offs.take k).map (keyCountAt P ws₀ rail turns origs)).sum)).1),
        (offs.mapIdx fun k off => (mergeKeyV P ws₀ rail ((turns.lookup off).getD (.lit []))
          ((origs.lookup off).getD []) (N + ((offs.take k).map (keyCountAt P ws₀ rail turns origs)).sum)).2).flatten)
  | [], _ => rfl
  | off :: offs, N => by
      rw [turnsV, turnsV_eq rail turns origs offs (N + keyCountAt P ws₀ rail turns origs off)]
      simp only [List.mapIdx_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons,
        List.map_cons, List.sum_cons, Nat.add_assoc, List.flatten_cons]

end Merge

end SymPlGH.Record.Direct
