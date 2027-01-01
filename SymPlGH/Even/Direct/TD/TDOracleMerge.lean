module

public import SymPlGH.Even.Direct.TD.TDMemberReadingTD
public import SymPlGH.Even.Direct.Elim.ElimTurnsLetters
public import SymPlGH.Even.Direct.Typed.TypedValueLifts
public import SymPlGH.Even.Direct.Route.RouteTDKappa
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted

/-!
# The typed oracle with its rails put back

Lemmas 14.34, 14.36 and 14.37 (the rails are summed letters and are never selected at a block; the
values read only the letters off them, and a reader puts the rail letters back at their places by retained index,
selection by retained index descending one path of the word program), read at the typed datum of
Lemmas 14.24, 14.34 and 14.37.

A stretch of the word of a node is read along one path of the program: the first letters of a node (`refTakeM`), all
but the first letters (`refDropM`) and the letters between two places (`refSliceM`), the decorations passed on the path
multiplied into the member, in any group. The decorated letters of a term with their members (`expandM`), read through
the values of the decorations (`letterValue`), are those of the stretch of the node under the member
(`expandM_refTakeM`, `expandM_refDropM`, `expandM_refSliceM`).

At the typed datum, with members in `G ⋊ H`, the selected letters of a typed term are at the data of its letters
(`selDataM`, `den_typedSelM_slotAtD`: a reference letter at the value of its member times its decorations), when the
term is typed at the lifts of its letters (`TypedSelM`). The data of a stretch read along one path, at lifts running
along it, read the same letters as the data of the whole port between the same places (`fill_segMerge`, off any set of
letters `fill_segMerge_filter`), the data being compared through their letters, labels and values
(`eraseDatum`, `runDataV`). A stretch is typed when its port is (`typedSelM_refSliceM`), the typing of the nodes passing
down the path (`typesPort_cat_first`, `typesPort_cat_second`, `typesPort_dual`, `typesPort_deco`).

The value of a key with its rails put back (`mergeKey`) keeps the compact value at a key whose pieces carry no rail,
and otherwise reads every piece (`KeyPiece`: an explicit word, or a stretch of a node with the part of the compact
value carrying its letters off the rails) from the program, rails included, under the member of its part, `1` at a
stretch of rails (`pieceMember`). At a read cup on a word of rails the value is the two runs of the word under `1`
(`mergeKey_cupPair`), whose reader layer is diagonal (`selTurns_cupPair_reverse`). Two members acting alike at one
letter of a port act alike at all its letters (`forall₂_sameDatum_segData_of_one`). The inputs are placed after the
program as the oracle values are (`compactInputs`) and read at the left lifts of their word nodes (`inLiftsC`); the
merged values of the route are typed at the lifts of their keys (`RouteTypedMerged`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Stretches of a node along one path -/

section Cuts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

/-- **The first `n` letters of a node** under a member, along one path of the program, every decoration passed
multiplied into the member by its value. -/
def refTakeM (i : ℕ) (x : G) (b : Bool) (n : ℕ) : DecoSel R G :=
  if P.len i ≤ n then .ref i x b else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if n ≤ P.len l then refTakeM l x true n else .cat (.ref l x true) (refTakeM r x true (n - P.len l))
          else
            if n ≤ P.len r then refTakeM r x false n else .cat (.ref r x false) (refTakeM l x false (n - P.len r))
        else refTakeM l x b n
      else if _hr : r < i then refTakeM r x b n else .lit []
  | .dual j => if _hj : j < i then refTakeM j x (!b) n else .lit []
  | .deco h j => if _hj : j < i then refTakeM j (x * dv h) b n else .lit []
  | _ => .lit []
termination_by i
decreasing_by all_goals assumption

/-- **All but the first `n` letters of a node** under a member, along one path of the program, every decoration
passed multiplied into the member by its value. -/
def refDropM (i : ℕ) (x : G) (b : Bool) (n : ℕ) : DecoSel R G :=
  if n = 0 then .ref i x b else
  if P.len i ≤ n then .lit [] else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if P.len l ≤ n then refDropM r x true (n - P.len l) else .cat (refDropM l x true n) (.ref r x true)
          else
            if P.len r ≤ n then refDropM l x false (n - P.len r) else .cat (refDropM r x false n) (.ref l x false)
        else refDropM l x b n
      else if _hr : r < i then refDropM r x b n else .lit []
  | .dual j => if _hj : j < i then refDropM j x (!b) n else .lit []
  | .deco h j => if _hj : j < i then refDropM j (x * dv h) b n else .lit []
  | _ => .lit []
termination_by i
decreasing_by all_goals assumption

/-- **The letters of a node between the places `s` and `e`** under a member, along one path of the program until the
stretch splits between two parts, every decoration passed multiplied into the member by its value. -/
def refSliceM (i : ℕ) (x : G) (b : Bool) (s e : ℕ) : DecoSel R G :=
  if s = 0 then refTakeM P dv i x b e else
  if P.len i ≤ e then refDropM P dv i x b s else
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if e ≤ P.len l then refSliceM l x true s e
            else if P.len l ≤ s then refSliceM r x true (s - P.len l) (e - P.len l)
            else .cat (refDropM P dv l x true s) (refTakeM P dv r x true (e - P.len l))
          else
            if e ≤ P.len r then refSliceM r x false s e
            else if P.len r ≤ s then refSliceM l x false (s - P.len r) (e - P.len r)
            else .cat (refDropM P dv r x false s) (refTakeM P dv l x false (e - P.len r))
        else refSliceM l x b s e
      else if _hr : r < i then refSliceM r x b s e else .lit []
  | .dual j => if _hj : j < i then refSliceM j x (!b) s e else .lit []
  | .deco h j => if _hj : j < i then refSliceM j (x * dv h) b s e else .lit []
  | _ => .lit []
termination_by i
decreasing_by all_goals assumption

end Cuts

/-! ## The decorated letters of a term with their members -/

section Expand

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} [Group G] (P : DecoProgram)

/-- **The decorated letters of a term with their members**: the decorated word of every reference in its
orientation, each letter with the member of the reference; none at an explicit word or a repeated reference. -/
def expandM : DecoSel R G → List (DecoLetter × G)
  | .lit _ => []
  | .ref j x b => (decoWordAt P j b).map fun u => (u, x)
  | .cat x y => expandM x ++ expandM y
  | .dupRef _ _ _ _ => []

/-- **The value of a decorated letter under a member**: its letter and label, with the member times the values of its
decorations, outermost first. -/
def letterValue (dv : ℕ → G) (p : DecoLetter × G) : (Letter × (ℕ × ℕ)) × G :=
  (p.1.erase, p.2 * (p.1.2.2.map dv).prod)

/-- **A decoration moves into the member**: a decorated letter under a member has the value of the letter under the
member times the value of the decoration. -/
theorem letterValue_decorate (dv : ℕ → G) (h : ℕ) (u : DecoLetter) (x : G) :
    letterValue dv (DecoLetter.decorate h u, x) = letterValue dv (u, x * dv h) := by
  simp only [letterValue, DecoLetter.decorate, List.map_cons, List.prod_cons, mul_assoc]
  rfl

/-- **The decorated word of a decoration node** is the decorated word of its node under the decoration. -/
theorem decoWordAt_decorate {i h j : ℕ} (hn : P.node i = .deco h j) (hj : j < i) (b : Bool) :
    decoWordAt P i b = (decoWordAt P j b).map (DecoLetter.decorate h) := by
  rw [decoWordAt_of_read hn]
  cases b
  · simp only [DecoNode.read, hj, ↓reduceIte, decoWordAt, Bool.false_eq_true, List.map_reverse, List.map_map]
    rfl
  · simp only [DecoNode.read, hj, ↓reduceIte, decoWordAt]

/-- **The values of the letters of the word of a decoration node** under a member are those of the word of its node
under the member times the value of the decoration. -/
theorem map_letterValue_deco (dv : ℕ → G) {i h j : ℕ} (hn : P.node i = .deco h j) (hj : j < i) (b : Bool) (x : G) :
    ((decoWordAt P i b).map fun u => (u, x)).map (letterValue dv) =
      ((decoWordAt P j b).map fun u => (u, x * dv h)).map (letterValue dv) := by
  rw [decoWordAt_decorate P hn hj]
  simp only [List.map_map]
  exact List.map_congr_left fun u _ => letterValue_decorate dv h u x

/-- The word of a node with its member, read through the values, has the length of the node. -/
theorem length_map_letterValue (dv : ℕ → G) (i : ℕ) (b : Bool) (x : G) :
    (((decoWordAt P i b).map fun u => (u, x)).map (letterValue dv)).length = P.len i := by
  simp only [List.length_map, length_decoWordAt]

/-- Taking at least the first part of a concatenation keeps the first part and takes the rest from
    the second part. -/
theorem take_append_right_of_le {α : Type} {A B : List α} {n : ℕ} (h : A.length ≤ n) :
    (A ++ B).take n = A ++ B.take (n - A.length) := by
  rw [List.take_append, List.take_of_length_le h]

/-- Dropping past the first part of a concatenation drops into the second part. -/
theorem drop_append_right_of_le {α : Type} {A B : List α} {n : ℕ} (h : A.length ≤ n) :
    (A ++ B).drop n = B.drop (n - A.length) := by
  rw [List.drop_append, List.drop_of_length_le h, List.nil_append]

/-- A stretch inside the first part of a concatenation is a stretch of the first part. -/
theorem slice_append_left {α : Type} (A B : List α) {s e : ℕ} (h : e ≤ A.length) :
    ((A ++ B).drop s).take (e - s) = (A.drop s).take (e - s) := by
  rw [List.drop_append, List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- A stretch inside the second part of a concatenation is a stretch of the second part. -/
theorem slice_append_right {α : Type} (A B : List α) {s e : ℕ} (h : A.length ≤ s) :
    ((A ++ B).drop s).take (e - s) = (B.drop (s - A.length)).take (e - A.length - (s - A.length)) := by
  rw [drop_append_right_of_le h, show e - A.length - (s - A.length) = e - s by omega]

/-- A stretch across the two parts of a concatenation is a suffix of the first and a prefix of the second. -/
theorem slice_append_mid {α : Type} (A B : List α) {s e : ℕ} (hs : s ≤ A.length) (he : A.length ≤ e) :
    ((A ++ B).drop s).take (e - s) = A.drop s ++ B.take (e - A.length) := by
  rw [List.drop_append_of_le_length hs, take_append_right_of_le (by rw [List.length_drop]; omega), List.length_drop,
    show e - s - (A.length - s) = e - A.length by omega]

/-- **The first letters of a node along one path are the first letters of the node**, every letter at its value. -/
theorem expandM_refTakeM (dv : ℕ → G) : ∀ (i : ℕ) (x : G) (b : Bool) (n : ℕ),
    (expandM P (refTakeM (R := R) P dv i x b n)).map (letterValue dv) =
      (((decoWordAt P i b).map fun u => (u, x)).map (letterValue dv)).take n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n
  rw [refTakeM]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    rw [List.take_of_length_le (by rw [length_map_letterValue]; exact hle)]
    rfl
  simp only [hle, ↓reduceIte]
  generalize hn : P.node i = nd
  cases nd with
  | empty => simp [expandM, decoWordAt_empty hn]
  | letter p =>
      have h1 := len_letter hn
      have : n = 0 := by omega
      subst this
      simp [expandM]
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have W := decoWordAt_cat hn hl hr b
          cases b with
          | true =>
              simp only [↓reduceIte] at W ⊢
              rw [W, List.map_append, List.map_append]
              by_cases hnl : n ≤ P.len l
              · simp only [hnl, ↓reduceIte]
                rw [ih l hl, List.take_append_of_le_length (by rw [length_map_letterValue]; exact hnl)]
              · simp only [hnl, ↓reduceIte, expandM, List.map_append]
                rw [ih r hr, take_append_right_of_le (by rw [length_map_letterValue]; omega), length_map_letterValue]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at W ⊢
              rw [W, List.map_append, List.map_append]
              by_cases hnr : n ≤ P.len r
              · simp only [hnr, ↓reduceIte]
                rw [ih r hr, List.take_append_of_le_length (by rw [length_map_letterValue]; exact hnr)]
              · simp only [hnr, ↓reduceIte, expandM, List.map_append]
                rw [ih l hl, take_append_right_of_le (by rw [length_map_letterValue]; omega), length_map_letterValue]
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih l hl, decoWordAt_cat_left hn hl hr]
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih r hr, decoWordAt_cat_right hn hl hr]
        · simp only [hl, hr, ↓reduceDIte]
          simp [expandM, decoWordAt_cat_none hn hl hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, decoWordAt_dual hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [expandM, decoWordAt_dual_none hn hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, map_letterValue_deco P dv hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [expandM, decoWordAt_deco_none hn hj]

/-- **All but the first letters of a node along one path are all but the first letters of the node**, every letter at
its value. -/
theorem expandM_refDropM (dv : ℕ → G) : ∀ (i : ℕ) (x : G) (b : Bool) (n : ℕ),
    (expandM P (refDropM (R := R) P dv i x b n)).map (letterValue dv) =
      (((decoWordAt P i b).map fun u => (u, x)).map (letterValue dv)).drop n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n
  rw [refDropM]
  by_cases h0 : n = 0
  · subst h0
    simp only [↓reduceIte, List.drop_zero]
    rfl
  simp only [h0, ↓reduceIte]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    rw [List.drop_of_length_le (by rw [length_map_letterValue]; exact hle)]
    rfl
  simp only [hle, ↓reduceIte]
  generalize hn : P.node i = nd
  cases nd with
  | empty => simp [expandM, decoWordAt_empty hn]
  | letter p =>
      have h1 := len_letter hn
      omega
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have W := decoWordAt_cat hn hl hr b
          cases b with
          | true =>
              simp only [↓reduceIte] at W ⊢
              rw [W, List.map_append, List.map_append]
              by_cases hnl : P.len l ≤ n
              · simp only [hnl, ↓reduceIte]
                rw [ih r hr, drop_append_right_of_le (by rw [length_map_letterValue]; exact hnl),
                  length_map_letterValue]
              · simp only [hnl, ↓reduceIte, expandM, List.map_append]
                rw [ih l hl, List.drop_append_of_le_length (by rw [length_map_letterValue]; omega)]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at W ⊢
              rw [W, List.map_append, List.map_append]
              by_cases hnr : P.len r ≤ n
              · simp only [hnr, ↓reduceIte]
                rw [ih l hl, drop_append_right_of_le (by rw [length_map_letterValue]; exact hnr),
                  length_map_letterValue]
              · simp only [hnr, ↓reduceIte, expandM, List.map_append]
                rw [ih r hr, List.drop_append_of_le_length (by rw [length_map_letterValue]; omega)]
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih l hl, decoWordAt_cat_left hn hl hr]
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih r hr, decoWordAt_cat_right hn hl hr]
        · simp only [hl, hr, ↓reduceDIte]
          simp [expandM, decoWordAt_cat_none hn hl hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, decoWordAt_dual hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [expandM, decoWordAt_dual_none hn hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, map_letterValue_deco P dv hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [expandM, decoWordAt_deco_none hn hj]

/-- **The letters of a node between two places along one path are the letters of the node between them**, every
letter at its value. -/
theorem expandM_refSliceM (dv : ℕ → G) : ∀ (i : ℕ) (x : G) (b : Bool) (s e : ℕ),
    (expandM P (refSliceM (R := R) P dv i x b s e)).map (letterValue dv) =
      ((((decoWordAt P i b).map fun u => (u, x)).map (letterValue dv)).drop s).take (e - s) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b s e
  rw [refSliceM]
  by_cases hs : s = 0
  · subst hs
    simp only [↓reduceIte, List.drop_zero, Nat.sub_zero]
    exact expandM_refTakeM P dv i x b e
  simp only [hs, ↓reduceIte]
  by_cases hle : P.len i ≤ e
  · simp only [hle, ↓reduceIte]
    rw [expandM_refDropM P dv i x b s, List.take_of_length_le]
    rw [List.length_drop, length_map_letterValue]
    omega
  simp only [hle, ↓reduceIte]
  generalize hn : P.node i = nd
  cases nd with
  | empty => simp [expandM, decoWordAt_empty hn]
  | letter p =>
      have h1 := len_letter hn
      have : e = 0 := by omega
      subst this
      simp [expandM]
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have W := decoWordAt_cat hn hl hr b
          cases b with
          | true =>
              simp only [↓reduceIte] at W ⊢
              rw [W, List.map_append, List.map_append]
              by_cases hel : e ≤ P.len l
              · simp only [hel, ↓reduceIte]
                rw [ih l hl, slice_append_left _ _ (by rw [length_map_letterValue]; exact hel)]
              · simp only [hel, ↓reduceIte]
                by_cases hsl : P.len l ≤ s
                · simp only [hsl, ↓reduceIte]
                  rw [ih r hr, slice_append_right _ _ (by rw [length_map_letterValue]; exact hsl),
                    length_map_letterValue]
                · simp only [hsl, ↓reduceIte, expandM, List.map_append]
                  rw [expandM_refDropM P dv l x true s, expandM_refTakeM P dv r x true,
                    slice_append_mid _ _ (by rw [length_map_letterValue]; omega)
                      (by rw [length_map_letterValue]; omega), length_map_letterValue]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at W ⊢
              rw [W, List.map_append, List.map_append]
              by_cases her : e ≤ P.len r
              · simp only [her, ↓reduceIte]
                rw [ih r hr, slice_append_left _ _ (by rw [length_map_letterValue]; exact her)]
              · simp only [her, ↓reduceIte]
                by_cases hsr : P.len r ≤ s
                · simp only [hsr, ↓reduceIte]
                  rw [ih l hl, slice_append_right _ _ (by rw [length_map_letterValue]; exact hsr),
                    length_map_letterValue]
                · simp only [hsr, ↓reduceIte, expandM, List.map_append]
                  rw [expandM_refDropM P dv r x false s, expandM_refTakeM P dv l x false,
                    slice_append_mid _ _ (by rw [length_map_letterValue]; omega)
                      (by rw [length_map_letterValue]; omega), length_map_letterValue]
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih l hl, decoWordAt_cat_left hn hl hr]
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          rw [ih r hr, decoWordAt_cat_right hn hl hr]
        · simp only [hl, hr, ↓reduceDIte]
          simp [expandM, decoWordAt_cat_none hn hl hr]
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, decoWordAt_dual hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [expandM, decoWordAt_dual_none hn hj]
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [ih j hj, map_letterValue_deco P dv hn hj]
      · simp only [hj, ↓reduceDIte]
        simp [expandM, decoWordAt_deco_none hn hj]

end Expand

/-! ## Terms along one path -/

section PathTerms

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

/-- **A term along one path**: references and concatenations, with no explicit letter and no repeated reference. -/
def PathTerm : DecoSel R G → Prop
  | .lit s => s = []
  | .ref _ _ _ => True
  | .cat x y => PathTerm x ∧ PathTerm y
  | .dupRef _ _ _ _ => False

/-- A taken reference is a path term. -/
theorem pathTerm_refTakeM : ∀ (i : ℕ) (x : G) (b : Bool) (n : ℕ), PathTerm (refTakeM (R := R) P dv i x b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n
  rw [refTakeM]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    trivial
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · exact ih r hr _ _ _
            · exact ⟨trivial, ih l hl _ _ _⟩
          · simp only [↓reduceIte]
            split_ifs
            · exact ih l hl _ _ _
            · exact ⟨trivial, ih r hr _ _ _⟩
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl _ _ _
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr _ _ _
        · simp only [hl, hr, ↓reduceDIte]
          exact rfl
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _
      · simp only [hj, ↓reduceDIte]
        exact rfl
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _
      · simp only [hj, ↓reduceDIte]
        exact rfl
  | _ => exact rfl

/-- A dropped reference is a path term. -/
theorem pathTerm_refDropM : ∀ (i : ℕ) (x : G) (b : Bool) (n : ℕ), PathTerm (refDropM (R := R) P dv i x b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b n
  rw [refDropM]
  by_cases h0 : n = 0
  · simp only [h0, ↓reduceIte]
    trivial
  simp only [h0, ↓reduceIte]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte]
    exact rfl
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · exact ih l hl _ _ _
            · exact ⟨ih r hr _ _ _, trivial⟩
          · simp only [↓reduceIte]
            split_ifs
            · exact ih r hr _ _ _
            · exact ⟨ih l hl _ _ _, trivial⟩
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl _ _ _
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr _ _ _
        · simp only [hl, hr, ↓reduceDIte]
          exact rfl
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _
      · simp only [hj, ↓reduceDIte]
        exact rfl
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _
      · simp only [hj, ↓reduceDIte]
        exact rfl
  | _ => exact rfl

/-- A sliced reference is a path term. -/
theorem pathTerm_refSliceM : ∀ (i : ℕ) (x : G) (b : Bool) (s e : ℕ),
    PathTerm (refSliceM (R := R) P dv i x b s e) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b s e
  rw [refSliceM]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    exact pathTerm_refTakeM P dv i x b e
  simp only [hs, ↓reduceIte]
  by_cases hle : P.len i ≤ e
  · simp only [hle, ↓reduceIte]
    exact pathTerm_refDropM P dv i x b s
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · exact ih r hr _ _ _ _
            · exact ih l hl _ _ _ _
            · exact ⟨pathTerm_refDropM P dv r x false s, pathTerm_refTakeM P dv l x false _⟩
          · simp only [↓reduceIte]
            split_ifs
            · exact ih l hl _ _ _ _
            · exact ih r hr _ _ _ _
            · exact ⟨pathTerm_refDropM P dv l x true s, pathTerm_refTakeM P dv r x true _⟩
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl _ _ _ _
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr _ _ _ _
        · simp only [hl, hr, ↓reduceDIte]
          exact rfl
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ _
      · simp only [hj, ↓reduceDIte]
        exact rfl
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ _
      · simp only [hj, ↓reduceDIte]
        exact rfl
  | _ => exact rfl

omit [Group G] in
/-- **The letters of a term along one path are the letters of its decorated letters.** -/
theorem decoSelLetters_eq_expandM (lo : Letter → Fin R.letters) : ∀ σ : DecoSel R G, PathTerm σ →
    decoSelLetters lo P σ = (expandM P σ).map fun p => lo p.1.1
  | .lit s, h => by
      change s = [] at h
      subst h
      rfl
  | .ref j x b, _ => by
      simp only [decoSelLetters, expandM, List.map_map]
      rfl
  | .cat x y, h => by
      simp only [decoSelLetters, expandM, List.map_append, decoSelLetters_eq_expandM lo x h.1,
        decoSelLetters_eq_expandM lo y h.2]
  | .dupRef _ _ _ _, h => h.elim

/-- The letters of decorated letters with members are those of their values. -/
theorem map_letter_letterValue (lo : Letter → Fin R.letters) (E : List (DecoLetter × G)) :
    (E.map (letterValue dv)).map (fun v => lo v.1.1) = E.map fun p => lo p.1.1 := by
  rw [List.map_map]
  rfl

end PathTerms

/-! ## The data of the letters at the lifts -/

section Erase

variable {L : ExactFieldPresentation} {RT : RecordDatum L}

/-- **The erased datum of a letter datum**: a decorated letter by its letter and label with its value; an explicit
letter as itself. -/
def eraseDatum {M : Type} : LetterDatum RT M → ((Letter × (ℕ × ℕ)) × M) ⊕ (Σ a : Fin RT.letters, Fin (RT.readerCount a))
  | .inl d => .inl (d.1.erase, d.2)
  | .inr x => .inr x

end Erase

section Data

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)

omit [Fintype H] in
/-- **Two data with one erased datum read the same letter.** -/
theorem sameDatum_of_eraseDatum {loT : Letter → Fin RT.letters}
    {d d' : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (h : eraseDatum d = eraseDatum d') :
    SameDatum hτ (loT := loT) d d' := by
  cases d with
  | inl d =>
      cases d' with
      | inl d' =>
          simp only [eraseDatum, Sum.inl.injEq, Prod.mk.injEq] at h
          obtain ⟨he, hv⟩ := h
          have h1 := congrArg Prod.fst he
          have h2 := congrArg Prod.snd he
          simp only [SameDatum]
          exact ⟨congrArg loT h1, h2, by rw [hv]⟩
      | inr _ => simp [eraseDatum] at h
  | inr x =>
      cases d' with
      | inl _ => simp [eraseDatum] at h
      | inr x' =>
          simp only [eraseDatum, Sum.inr.injEq] at h
          simp only [SameDatum]
          exact h

omit [Fintype H] in
/-- **Data with the same erased data read the same letters**, one by one. -/
theorem forall₂_sameDatum_of_map_eraseDatum {loT : Letter → Fin RT.letters} :
    ∀ {ds ds' : List (LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H))},
      ds.map eraseDatum = ds'.map eraseDatum → List.Forall₂ (SameDatum hτ (loT := loT)) ds ds'
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      exact .cons (sameDatum_of_eraseDatum hτ h.1) (forall₂_sameDatum_of_map_eraseDatum h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

variable (T) in
/-- **The lifts run along the letters of a word**: the lift at every letter is the first lift moved by the letters
before it. -/
def RunsAlong (ls : List H) (u : List (Fin R₀.letters)) : Prop :=
  ∀ k < u.length, ls.getD k 1 = wordPerm T.σ (u.take k) * ls.headD 1

variable (T) in
/-- **The typed data of letters with values read at their running lifts**: every letter typed at the first lift moved
by the letters before it, with its label and its value. -/
def runDataV {M : Type} : List ((Letter × (ℕ × ℕ)) × M) → H →
    List (((Letter × (ℕ × ℕ)) × M) ⊕ (Σ a : Fin RT.letters, Fin (RT.readerCount a)))
  | [], _ => []
  | v :: E, l => .inl ((tl v.1.1 l, v.1.2), v.2) :: runDataV E (T.σ (lo v.1.1) * l)

omit [Fintype H] in
/-- The run data of a concatenation are those of the parts, the second at the advanced lift. -/
theorem runDataV_append {M : Type} : ∀ (E F : List ((Letter × (ℕ × ℕ)) × M)) (l : H),
    runDataV T lo tl (E ++ F) l =
      runDataV T lo tl E l ++ runDataV T lo tl F (wordPerm T.σ (E.map fun v => lo v.1.1) * l)
  | [], F, l => by simp [runDataV]
  | v :: E, F, l => by
      simp only [List.cons_append, runDataV, List.map_cons, wordPerm_cons, mul_assoc, runDataV_append E F]

omit [Fintype H] in
/-- Dropping run data is dropping the entries with the advanced lift. -/
theorem runDataV_drop {M : Type} : ∀ (E : List ((Letter × (ℕ × ℕ)) × M)) (l : H) (n : ℕ),
    (runDataV T lo tl E l).drop n =
      runDataV T lo tl (E.drop n) (wordPerm T.σ ((E.take n).map fun v => lo v.1.1) * l)
  | [], _, n => by simp [runDataV]
  | _ :: _, l, 0 => by simp
  | v :: E, l, n + 1 => by
      simp only [runDataV, List.drop_succ_cons, List.take_succ_cons, List.map_cons, wordPerm_cons, mul_assoc,
        runDataV_drop E]

omit [Fintype H] in
/-- **A typed decorated word under a member, read through its values, is its data at its running lifts.** -/
theorem runDataV_typedWord (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) : ∀ (w : DecoWord) (l : H),
    (typedDecoWordAt T lo tl w l).map (fun u => (Sum.inl (u.erase, x * decoPairU hτ.act hτ.mul pv u) :
        ((Letter × (ℕ × ℕ)) × (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) ⊕
          (Σ a : Fin RT.letters, Fin (RT.readerCount a)))) =
      runDataV T lo tl ((w.map fun u => (u, x)).map (letterValue pv)) l
  | [], _ => rfl
  | u :: w, l => by
      simp only [typedDecoWordAt_cons, List.map_cons]
      rw [runDataV, runDataV_typedWord x w]
      rfl

omit [Fintype H] in
/-- Reading a suffix at `k` is reading at `m + k`. -/
theorem getD_drop_list {α : Type} (ls : List α) (m k : ℕ) (d : α) : (ls.drop m).getD k d = ls.getD (m + k) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

omit [Fintype H] in
/-- The head with default is the entry at zero with default. -/
theorem headD_eq_getD_zero {α : Type} (ls : List α) (d : α) : ls.headD d = ls.getD 0 d := by
  cases ls <;> rfl

variable (P : DecoProgram)

/-- **The data of the letters of a port under a member** read from a lift: every typed letter of the port at the
member times its decorations. -/
def segData (j : ℕ) (b : Bool) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (l : H) :
    List (LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) :=
  (typedDecoPortWord T lo tl P j b l).map fun t => .inl (t, x * decoPair hτ pv P t)

/-- **The data of the selected letters of a typed term with members at the lifts**, in order (as `selDataL`): at a
reference, read at the lift of its first letter, every typed letter of its port at the value of its member times its
decorations; at an explicit word, its letters typed at their lifts; the parts of a concatenation, the second at the
lifts after the letters of the first; nothing at a repeated reference. -/
def selDataM : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → List H →
    List (LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  | .lit s, ls => (T.selWordL R₀.readerCount hreaders s ls).map Sum.inr
  | .ref j x b, ls => segData hτ pv lo tl P j b x (refLiftL P j b ls)
  | .cat x y, ls => selDataM x ls ++ selDataM y (ls.drop (decoSelLetters lo P x).length)
  | .dupRef _ _ _ _, _ => []

/-- **A term with members at the lifts is typed at the lifts of its letters** (as `TypedSelL`): every reference with
letters has a port typed by the product of the lift of its first letter and the twist of its member, the second part
of a concatenation at the lifts after the letters of the first. -/
def TypedSelM (st : ℕ × ℕ → H × Fin R₀.letters) :
    DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → List H → Prop
  | .lit _, _ => True
  | .ref j x b, ls =>
      (decoWordAt P j b).length ≠ 0 → TypesPort T lo st (fun h => (pv h).right) P (j, b) (ls.headD 1 * x.right)
  | .cat x y, ls => TypedSelM st x ls ∧ TypedSelM st y (ls.drop (decoSelLetters lo P x).length)
  | .dupRef _ _ _ _, _ => True

/-- **The selected letters of a typed term with members at the lifts are at their data** (Lemmas 14.34 and 14.37):
at a term typed at the lifts of its letters, every selected letter of a reference of the typed
term, read at the typed datum, is the letter at the value of its member times its decorations, and every letter of an
explicit word is its typed selected letter, letter by letter along `selDataM`. -/
theorem den_typedSelM_slotAtD [RT.PrincipalReaders] (st : ℕ × ℕ → H × Fin R₀.letters) {loT : Letter → Fin RT.letters}
    (hpos : ∀ a, 0 < R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u →
      TypesNode T lo st (fun h => (pv h).right) P i (κ i)) :
    ∀ (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H), TypedSelM hτ pv lo P st σ ls →
      List.Forall₂ (SlotAtD hτ st D₀ untyped (loT := loT))
        (DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
          (typedSelL T lo hreaders P (σ.map fun x => x.left) ls))
        (selDataM hτ pv lo tl P σ ls)
  | .lit s, ls, _ => by
      simp only [DecoSel.map, typedSelL, selDataM]
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun x _ => rfl
  | .ref j x b, ls, hs => by
      change (decoWordAt P j b).length ≠ 0 →
        TypesPort T lo st (fun h => (pv h).right) P (j, b) (ls.headD 1 * x.right) at hs
      simp only [DecoSel.map, typedSelL, DecoSel.den_ref, decoWordAt_typedDecoProgram, selDataM, segData]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun t ht => ⟨rfl, ?_⟩
      by_cases he : (decoWordAt P j b).length = 0
      · have h₁ : typedDecoPortWord T lo tl P j b (refLiftL P j b ls) = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact he)
        rw [h₁] at ht
        exact absurd ht List.not_mem_nil
      · have hl : refLiftL P j b ls = ls.headD 1 := by
          unfold refLiftL
          exact ite_eq_right he
        rw [hl] at ht
        exact selOf_typesPort_pair hτ st hpos hlo hdual hsd D₀ untyped hcount P pv κ hκ j b (ls.headD 1) x (hs he) t
          ht
  | .cat x y, ls, hs => by
      obtain ⟨hx, hy⟩ := hs
      simp only [DecoSel.map, typedSelL, DecoSel.den_cat, selDataM, decoSelLetters_map]
      exact List.rel_append (den_typedSelM_slotAtD st hpos hlo hdual hsd D₀ untyped hcount κ hκ x ls hx)
        (den_typedSelM_slotAtD st hpos hlo hdual hsd D₀ untyped hcount κ hκ y _ hy)
  | .dupRef _ _ _ _, _, _ => List.Forall₂.nil

/-- **The data of a port under a member, erased, are its decorated letters at their running lifts**, read through
their values. -/
theorem map_eraseDatum_segData (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (j : ℕ) (b : Bool)
    (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (l : H) :
    (segData hτ pv lo tl P j b x l).map eraseDatum =
      runDataV T lo tl (((decoWordAt P j b).map fun u => (u, x)).map (letterValue pv)) l := by
  have hF := map_decoPair_typedDecoPortWord hτ pv hmate hdual P j b l
  have e₁ := congrArg (List.map fun p : (Letter × (ℕ × ℕ)) × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) =>
    (Sum.inl (p.1, x * p.2) : ((Letter × (ℕ × ℕ)) × (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) ⊕
      (Σ a : Fin RT.letters, Fin (RT.readerCount a)))) hF
  simp only [List.map_map, Function.comp_def] at e₁
  rw [← runDataV_typedWord hτ pv lo tl x]
  simp only [segData, List.map_map, Function.comp_def, eraseDatum]
  exact e₁

/-- **The data of a term along one path, erased, are its decorated letters at their running lifts**, read through
their values, when the lifts run along its letters. -/
theorem map_eraseDatum_selDataM_path (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) :
    ∀ (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H), PathTerm σ →
      RunsAlong T ls ((expandM P σ).map fun p => lo p.1.1) →
        (selDataM hτ pv lo tl P σ ls).map eraseDatum =
          runDataV T lo tl ((expandM P σ).map (letterValue pv)) (ls.headD 1)
  | .lit s, ls, h, _ => by
      change s = [] at h
      subst h
      simp [selDataM, expandM, runDataV, LiftedLetters.selWordL]
  | .ref j x b, ls, _, _ => by
      simp only [selDataM, expandM]
      rw [map_eraseDatum_segData hτ pv lo tl P hmate hdual]
      by_cases he : (decoWordAt P j b).length = 0
      · rw [List.eq_nil_of_length_eq_zero he]
        rfl
      · have hl : refLiftL P j b ls = ls.headD 1 := by
          unfold refLiftL
          exact ite_eq_right he
        rw [hl]
  | .cat x y, ls, h, hrun => by
      have hlx : (decoSelLetters lo P x).length = (expandM P x).length := by
        rw [decoSelLetters_eq_expandM P lo x h.1, List.length_map]
      simp only [expandM, List.map_append] at hrun ⊢
      unfold RunsAlong at hrun
      have hm : ((expandM P x).map fun p => lo p.1.1).length = (expandM P x).length := List.length_map _
      have hx : ∀ k < ((expandM P x).map fun p => lo p.1.1).length,
          ls.getD k 1 = wordPerm T.σ (((expandM P x).map fun p => lo p.1.1).take k) * ls.headD 1 := by
        intro k hk
        have := hrun k (by rw [List.length_append]; omega)
        rwa [List.take_append_of_le_length (by omega)] at this
      have hhead : expandM P y ≠ [] → (ls.drop (expandM P x).length).headD 1 =
          wordPerm T.σ ((expandM P x).map fun p => lo p.1.1) * ls.headD 1 := by
        intro hne
        have hly : 0 < ((expandM P y).map fun p => lo p.1.1).length := by
          rw [List.length_map]
          exact List.length_pos_of_ne_nil hne
        have h0 := hrun ((expandM P x).map fun p => lo p.1.1).length (by rw [List.length_append]; omega)
        rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl] at h0
        rw [headD_eq_getD_zero, getD_drop_list, Nat.add_zero, ← hm, h0]
      have hy : ∀ k < ((expandM P y).map fun p => lo p.1.1).length,
          (ls.drop (expandM P x).length).getD k 1 =
            wordPerm T.σ (((expandM P y).map fun p => lo p.1.1).take k) * (ls.drop (expandM P x).length).headD 1 := by
        intro k hk
        have hne : expandM P y ≠ [] := by
          intro he
          simp [he] at hk
        have h1 := hrun (((expandM P x).map fun p => lo p.1.1).length + k) (by rw [List.length_append]; omega)
        rw [take_append_right_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, wordPerm_append, hm] at h1
        rw [hhead hne, getD_drop_list, h1, mul_assoc]
      simp only [selDataM, List.map_append, hlx]
      rw [map_eraseDatum_selDataM_path hmate hdual x ls h.1 hx, map_eraseDatum_selDataM_path hmate hdual y _ h.2 hy,
        runDataV_append, map_letter_letterValue]
      by_cases hne : expandM P y = []
      · rw [hne]
        rfl
      · rw [hhead hne]
  | .dupRef _ _ _ _, _, h, _ => h.elim

end Data

/-! ## The typing of the ports along one path -/

section PortTyping

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

/-- A concatenation node with two earlier children is typed exactly when both are. -/
theorem typesNode_cat_iff {i l r : ℕ} (hn : P.node i = .cat l r) (hl : l < i) (hr : r < i) (u : H) :
    TypesNode T lo st tw P i u ↔
      TypesNode T lo st tw P l u ∧
        TypesNode T lo st tw P r (wordPerm T.σ (((P.word l).map Prod.fst).map lo) * u) := by
  rw [TypesNode]
  simp only [hn, hl, hr, ↓reduceDIte, decoWordBefore, ↓reduceIte]

/-- A concatenation node with only an earlier left child is typed exactly when that child is. -/
theorem typesNode_cat_left_iff {i l r : ℕ} (hn : P.node i = .cat l r) (hl : l < i) (hr : ¬ r < i) (u : H) :
    TypesNode T lo st tw P i u ↔ TypesNode T lo st tw P l u := by
  rw [TypesNode]
  simp only [hn, hl, hr, ↓reduceDIte, and_true]

/-- A concatenation node with only an earlier right child is typed exactly when that child is. -/
theorem typesNode_cat_right_iff {i l r : ℕ} (hn : P.node i = .cat l r) (hl : ¬ l < i) (hr : r < i) (u : H) :
    TypesNode T lo st tw P i u ↔ TypesNode T lo st tw P r u := by
  rw [TypesNode]
  simp only [hn, hl, hr, ↓reduceDIte, decoWordBefore, ↓reduceIte, List.map_nil, wordPerm_nil, one_mul, true_and]

/-- A dual node is typed exactly when its argument is typed at the inverse lift. -/
theorem typesNode_dual_iff {i j : ℕ} (hn : P.node i = .dual j) (hj : j < i) (u : H) :
    TypesNode T lo st tw P i u ↔
      TypesNode T lo st tw P j ((wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ * u) := by
  rw [TypesNode]
  simp only [hn, hj, ↓reduceDIte]

/-- **The permutation of the genuine dual of a node is the inverse.** -/
theorem wordPerm_decoWordAt_false (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (j : ℕ) :
    wordPerm T.σ (((decoWordAt P j false).map Prod.fst).map lo) =
      (wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ := by
  have hw : ((decoWordAt P j false).map Prod.fst).map lo = (WordNode.dualWord ((P.word j).map Prod.fst)).map lo := by
    congr 1
    simp [decoWordAt, WordNode.dualWord, DecoLetter.dual, List.map_reverse, Function.comp_def]
  rw [hw, wordPerm_dualWord hmate]

end PortTyping

/-! ## The values of the keys with their rails put back -/

section Merge

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

variable (R₀) in
/-- **A piece of the selected word of a key**: an explicit selected word, or the letters between the places `s` and
`e` of the word of a node `w` read in the orientation `b`, with the number of the part of the compact value carrying
its letters off the rails, if any. -/
abbrev KeyPiece := SelWord R₀ ⊕ (ℕ × Bool × ℕ × ℕ × Option ℕ)

/-- **The parts of a compact value**: the leaves of its concatenations, left to right. -/
def partsOf {M : Type} : DecoSel R₀ M → List (DecoSel R₀ M)
  | .cat x y => partsOf x ++ partsOf y
  | σ => [σ]

/-- **The member of a part of a compact value**: the member of a reference, none at another leaf. -/
def leafMember (τ : DecoSel R₀ ℕ) (i : ℕ) : Option ℕ :=
  match (partsOf τ)[i]? with
  | some (.ref _ m _) => some m
  | _ => none

/-- **A stretch of a node carries a letter off the rails.** -/
def offIn (rail : Letter → Bool) (w : ℕ) (b : Bool) (s e : ℕ) : Bool :=
  (((decoWordAt P w b).drop s).take (e - s)).any fun t => !rail t.1

/-- **A stretch of a node carries a rail.** -/
def railIn (rail : Letter → Bool) (w : ℕ) (b : Bool) (s e : ℕ) : Bool :=
  (((decoWordAt P w b).drop s).take (e - s)).any fun t => rail t.1

/-- The concatenation of terms in order, closed by the empty word. -/
def catTerms {M : Type} : List (DecoSel R₀ M) → DecoSel R₀ M
  | [] => .lit []
  | σ :: rest => .cat σ (catTerms rest)

/-- **The reference of a part of a compact value**: its node, member and orientation; none at another leaf. -/
def leafRef (τ : DecoSel R₀ ℕ) (i : ℕ) : Option (ℕ × ℕ × Bool) :=
  match (partsOf τ)[i]? with
  | some (.ref j m b) => some (j, m, b)
  | _ => none

/-- The maximal runs of equal flags of a list, each with its flag and its length, in order. -/
def flagRuns : List Bool → List (Bool × ℕ)
  | [] => []
  | f :: l => match flagRuns l with
    | (g, n) :: rest => if f = g then (g, n + 1) :: rest else (f, 1) :: (g, n) :: rest
    | [] => [(f, 1)]

/-- Runs placed from the place `x`, `k` letters off the rails before them: on the rails, first place, length, and
the number of letters off the rails before. -/
def placeRuns : ℕ → ℕ → List (Bool × ℕ) → List (Bool × ℕ × ℕ × ℕ)
  | _, _, [] => []
  | x, k, (f, n) :: rest => (f, x, n, k) :: placeRuns (x + n) (if f then k else k + n) rest

/-- **The blocks of a stretch** of the word `W` between the places `s` and `e`: its maximal stretches of letters all
on the rails or all off them. -/
def railBlocks (rail : Letter → Bool) (W : DecoWord) (s e : ℕ) : List (Bool × ℕ × ℕ × ℕ) :=
  placeRuns s 0 (flagRuns (((W.drop s).take (e - s)).map fun t => rail t.1))

/-- **The term of a block** of the stretch piece `(w, b, ·, ·, p)`: a block on the rails from the node of the piece
under the unit; a block off the rails from the node of the reference of its part, at the places of its letters among
the letters off the rails, under the member of the part (the decorations of that node included); from the node of the
piece under the unit when the part is no reference. -/
def blockTerm (τ : DecoSel R₀ ℕ) (w : ℕ) (b : Bool) (p : Option ℕ) : Bool × ℕ × ℕ × ℕ → DecoSel R₀ G
  | (true, x, n, _) => refSliceM P dv w 1 b x (x + n)
  | (false, x, n, k) =>
      match p.bind (leafRef τ) with
      | some (j, m, b') => refSliceM P dv j (dv m) b' k (k + n)
      | none => refSliceM P dv w 1 b x (x + n)

/-- **The term of a piece**: an explicit word as itself; a stretch block by block. -/
def pieceTerm (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) : KeyPiece R₀ → DecoSel R₀ G
  | .inl s => .lit s
  | .inr (w, b, s, e, p) => catTerms ((railBlocks rail (decoWordAt P w b) s e).map (blockTerm P dv τ w b p))

/-- **A piece carrying a rail**: an explicit word, or a stretch with a rail letter. -/
def pieceHasRail (rail : Letter → Bool) : KeyPiece R₀ → Bool
  | .inl _ => true
  | .inr (w, b, s, e, _) => railIn P rail w b s e

/-- **The value of a key with its rails put back** (Lemmas 14.36 and 14.37): a key none of whose pieces carries a
rail keeps its compact value; otherwise every piece is read from the program, its rails included, under the member of
its part. -/
def mergeKey (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀)) : DecoSel R₀ G :=
  if pieces.any (pieceHasRail P rail) then catTerms (pieces.map (pieceTerm P dv rail τ)) else τ.map dv

/-- **The values of the keys of a table with their rails put back**: at every key, its compact value (the empty word
off the table) merged with its pieces. -/
def mergedOracle (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀))
    (off : ℕ) : DecoSel R₀ G :=
  mergeKey P dv rail ((turns.lookup off).getD (.lit [])) (origins off)

/-- **A key without rails keeps its compact value.** -/
theorem mergeKey_of_railFree (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀))
    (h : ∀ q ∈ pieces, pieceHasRail P rail q = false) : mergeKey P dv rail τ pieces = τ.map dv := by
  have hany : pieces.any (pieceHasRail P rail) = false := by
    rw [List.any_eq_false]
    intro q hq
    rw [h q hq]
    exact Bool.false_ne_true
  simp only [mergeKey, hany, Bool.false_eq_true, ↓reduceIte]

/-- **The whole word of a node along one path is the reference to the node.** -/
theorem refSliceM_whole (i : ℕ) (x : G) (b : Bool) :
    refSliceM (R := R₀) P dv i x b 0 (P.len i) = .ref i x b := by
  rw [refSliceM]
  simp only [↓reduceIte]
  rw [refTakeM]
  simp only [le_refl, ↓reduceIte]

/-- The runs of a list of one flag are one run. -/
theorem flagRuns_const (f : Bool) : ∀ l : List Bool, l ≠ [] → (∀ x ∈ l, x = f) → flagRuns l = [(f, l.length)]
  | [], h, _ => (h rfl).elim
  | [x], _, hx => by simp [flagRuns, hx x (List.mem_singleton_self x)]
  | x :: y :: l, _, hx => by
      have ih := flagRuns_const f (y :: l) (List.cons_ne_nil _ _) fun z hz => hx z (List.mem_cons_of_mem _ hz)
      rw [flagRuns, ih]
      simp [hx x List.mem_cons_self]

end Merge

section PieceLetters

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The datum letters of a piece** over a decorated program: the letters of its explicit word, or the letters of its
stretch read by `lo`. -/
def pieceLetters (lo : Letter → Fin R₀.letters) (P : DecoProgram) : KeyPiece R₀ → List (Fin R₀.letters)
  | .inl s => s.map Sigma.fst
  | .inr (w, b, s, e, _) => ((((decoWordAt P w b).map Prod.fst).map lo).drop s).take (e - s)

end PieceLetters

/-! ## The read cups and the transport inputs with their rails put back -/

section Cups

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (P : DecoProgram)

end Cups

/-! ## The stretches typed by their words -/

section CutTyping

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (st : ℕ × ℕ → H × Fin R₀.letters)

end CutTyping

/-! ## The inputs and the typing at the route -/

section Inputs

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The compact input values placed after `n` nodes**: the node references of every compact input value moved by
`n`. -/
def compactInputs (S : SharedPositions R) (n : ℕ) : List (ℕ × DecoSel R ℕ) :=
  S.inputs.map fun t => (t.1, t.2.shiftRefs n)

/-- Looking up the compact inputs is looking up the shifted inputs. -/
theorem lookup_compactInputs (S : SharedPositions R) (n off : ℕ) :
    (compactInputs S n).lookup off = (S.inputs.lookup off).map (DecoSel.shiftRefs n) :=
  lookup_map_snd _ off S.inputs

end Inputs

section InLifts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  (inProgram outP : CExpr R₀.signature → H)

/-- **The lifts of the inputs of the word nodes of an expression** read at a right lift, word node by word node in the
order of the word nodes: at a word node, the left lift of its input word; a composite passes its right lift to both
arms, a tensor product passes to its first arm the right lift after the output of the second (as `wordLiftsC`). -/
def inLiftsC : H → CExpr R₀.signature → List (List H)
  | ρ, .comp f g => inLiftsC ρ f ++ inLiftsC ρ g
  | ρ, .tensor f g => inLiftsC ((outP g)⁻¹ * ρ) f ++ inLiftsC ρ g
  | ρ, .table l s t => [[permLift (inProgram (.table l s t)) ρ]]
  | ρ, .identity q => [[permLift (inProgram (.identity q)) ρ]]
  | ρ, .cup q => [[permLift (inProgram (.cup q)) ρ]]
  | ρ, .cap q => [[permLift (inProgram (.cap q)) ρ]]
  | _, .occ _ => []
  | _, .read _ => []
  | _, .select _ => []

/-- There is one input lift per word. -/
theorem length_inLiftsC : ∀ (ρ : H) (c : CExpr R₀.signature), (inLiftsC inProgram outP ρ c).length = nWord c
  | ρ, .comp f g => by
      simp only [inLiftsC, List.length_append, length_inLiftsC ρ f, length_inLiftsC ρ g, nWord]
  | ρ, .tensor f g => by
      simp only [inLiftsC, List.length_append, length_inLiftsC _ f, length_inLiftsC ρ g, nWord]
  | _, .table _ _ _ => rfl
  | _, .identity _ => rfl
  | _, .cup _ => rfl
  | _, .cap _ => rfl
  | _, .occ _ => rfl
  | _, .read _ => rfl
  | _, .select _ => rfl

end InLifts

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **The merged values of a table are typed at the lifts of their keys** (Lemma 14.37): at every word node of
the expression, the merged value of its key is typed at the lifts `lifts.getD off []` of the key. -/
def TypedMergedL (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters) (P : DecoProgram)
    (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀))
    (lifts : List (List H)) (c : CExpr R₀.signature) : Prop :=
  ∀ off < nWord c, TypedSelM hτ pv lo P st (mergedOracle P pv rail turns origins off) (lifts.getD off [])

variable (T) in
/-- **The merged values of the route are typed** (Lemma 14.37: every key generated this way is typed by the
propagation rules): the merged oracle values at the lifts of the turn coordinates of their word nodes, and the
merged
input values at the left lifts of the inputs of their word nodes, over the compact program of the output with sharing
`S`, the start readers being those of the start marks `mk`. -/
def RouteTypedMerged (X : CompressedExpansion R₀.signature) (ws : WordProgram) (c : CExpr R₀.signature)
    (mk : StartMarks) (a₀ : ℕ × ℕ → Fin R₀.letters) (S : SharedPositions R₀) (P₀ : DecoProgram)
    (wp : CExpr R₀.signature → List ℕ) (rail : Letter → Bool) (origT origI : ℕ → List (KeyPiece R₀)) : Prop :=
  TypedMergedL hτ pv X.letterOf (routeStart T X ws c mk a₀) (compactProg S P₀) rail (compactTurns S P₀.length) origT
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c ∧
    TypedMergedL hτ pv X.letterOf (routeStart T X ws c mk a₀) (compactProg S P₀) rail (compactInputs S P₀.length)
      origI (inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) 1 c) c

end Route

end SymPlGH.Record.Direct
