module

public import SymPlGH.Even.Direct.CompactBase
public import SymPlGH.Even.Direct.DerivedExprTablesEq
public import SymPlGH.Even.Direct.Cut.CutGraphReadWords

/-!
# The pieces of the recipe words that the expressions read

Lemma 14.23 (the strings are stored by reference: a node reads finitely many stored
words, at their addresses).

Besides the copies of the recipe words, the expressions of the decorated replay read inner nodes of the copies: the copy
of the right child of a concatenation (the leg) and the copies of the pieces of the spine of the word. Each reads an
interval of the word of its copy root (`word_pieces`): the copy of a concatenation reads the copy of its left child and
then the copy of its right child (`word_copyRoot_cat`), and the copy of a spine reads the copies of its pieces in order
(`word_copyRoot_spine`). The intervals (`wordPieces`) are read off the lengths of the words of the drawing: the leg is
the end of the word, and a piece of the spine follows the earlier pieces. A word has at most two pieces more than the
drawing has nodes (`length_wordPieces_le`); the copies of the pieces lie in the decorated replay after the ribbon
program (`pieceAddrs_lt`, `ribbon_le_pieceAddrs`), and they are the legs and the pieces of the spines that the
expressions read (`mem_pieceAddrs_of_leg`, `mem_pieceAddrs_of_spine`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Record.Direct.TrackW (origSpine copySpineT spinePieces_derived isCopyRoot_derivedRa)

/-! ## Lists -/

/-- Dropping the lengths of the first `i` lists from the flattening and taking the length of the
`i`-th list gives that list. -/
theorem drop_take_flatten {α : Type} : ∀ (L : List (List α)) (i : ℕ) (hi : i < L.length),
    (L.flatten.drop ((L.take i).map List.length).sum).take (L[i]'hi).length = L[i]'hi
  | [], i, hi => absurd hi (Nat.not_lt_zero _)
  | l :: L, 0, _ => by
      simp only [List.take_zero, List.map_nil, List.sum_nil, List.drop_zero, List.flatten_cons,
        List.getElem_cons_zero]
      exact List.take_left
  | l :: L, i + 1, hi => by
      simp only [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
      exact drop_take_flatten L i (by simpa using hi)

/-- Pointwise relations of the parts lift to the flat maps. -/
theorem forall₂_flatMap {α β γ : Type} {R : β → γ → Prop} {A : α → List β} {B : α → List γ} :
    ∀ {l : List α}, (∀ e ∈ l, List.Forall₂ R (A e) (B e)) → List.Forall₂ R (l.flatMap A) (l.flatMap B)
  | [], _ => List.Forall₂.nil
  | e :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons]
      exact List.rel_append (h e List.mem_cons_self) (forall₂_flatMap fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- Pointwise relations compose along a chain of three lists. -/
theorem forall₂_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (hRS : ∀ a b c, R a b → S b c → T a c) : ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ},
    List.Forall₂ R l₁ l₂ → List.Forall₂ S l₂ l₃ → List.Forall₂ T l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons (hRS _ _ _ h1 h2) (forall₂_comp hRS t1 t2)

/-- A pointwise relation holds on the pairs of the zip. -/
alias forall₂_zip := SymPlGH.Record.Direct.forall₂_zip_mem

/-- The concatenation spine of an address in range stays in range. -/
theorem catSpine_lt (ws : WordProgram) : ∀ (f a : ℕ), a < ws.length → ∀ x ∈ catSpine ws f a, x < ws.length
  | 0, a, ha, x, hx => by
      simp only [catSpine, List.mem_singleton] at hx
      omega
  | f + 1, a, ha, x, hx => by
      rw [catSpine] at hx
      revert hx
      cases ws.getD a .empty with
      | cat c r =>
          simp only
          split_ifs with hcr
          · intro hx
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact catSpine_lt ws f r (by omega) x hx
          · intro hx
            simp only [List.mem_singleton] at hx
            omega
      | empty => simp
      | letter y d => intro hx; simp only [List.mem_singleton] at hx; omega
      | dual y => intro hx; simp only [List.mem_singleton] at hx; omega

/-! ## The pieces -/

/-- **The leg of a recipe word** as an interval of its word (offset, length): the right child of a concatenation. -/
def legPieces (ws : WordProgram) (t : ℕ) : List (ℕ × ℕ) :=
  match ws.getD t .empty with
  | .cat _ r => if r < t then [((ws.word t).length - (ws.word r).length, (ws.word r).length)] else []
  | _ => []

/-- **The pieces of the spine of a recipe word** as intervals of its word: each after the earlier pieces. -/
def spineOffsets (ws : WordProgram) (t : ℕ) : List (ℕ × ℕ) :=
  (origSpine ws t).mapIdx fun i x => ((((origSpine ws t).take i).map fun y => (ws.word y).length).sum,
    (ws.word x).length)

/-- **The pieces of a recipe word that the expressions read**, as intervals of its word. -/
def wordPieces (ws : WordProgram) (t : ℕ) : List (ℕ × ℕ) := legPieces ws t ++ spineOffsets ws t

/-- The address of the copy of the leg of a recipe word. -/
def legAddrs (dd : MacroState → RecipeDatum) (p : MacroState) (t : ℕ) : List ℕ :=
  match p.1.1.getD t .empty with
  | .cat _ r => if r < t then [derivedRa dd p t - 1] else []
  | _ => []

/-- **The addresses of the copies of the pieces of a recipe word** in the decorated replay. -/
def pieceAddrs (dd : MacroState → RecipeDatum) (p : MacroState) (t : ℕ) : List ℕ :=
  legAddrs dd p t ++ copySpineT dd p t

/-! ## The words of the copies -/

section CopyRoot

variable {ws : WordProgram}

/-- The erased program at `R` is the node at `R` with `R` erased. -/
theorem eraseDecorated_getD {P : DecoProgram} {R : ℕ} (hR : R < P.length) :
    (eraseDecorated P).getD R .empty = (P[R]'hR).eraseAt R := by
  unfold eraseDecorated
  rw [List.getD_eq_getElem _ _ (by simpa using hR), List.getElem_mapIdx]

/-- A concatenation node of the erased program that does not refer to `R` is the original node. -/
theorem node_of_erase_cat {P : DecoProgram} {R x y : ℕ} (hR : R < P.length)
    (h : (eraseDecorated P).getD R .empty = .cat x y) (hy : y ≠ R) : P[R]'hR = .cat x y := by
  rw [eraseDecorated_getD hR] at h
  cases hn : P[R]'hR with
  | empty => rw [hn] at h; simp [DecoNode.eraseAt] at h
  | letter t => rw [hn] at h; simp [DecoNode.eraseAt] at h
  | cat a b =>
      rw [hn] at h
      simp only [DecoNode.eraseAt, WordNode.cat.injEq] at h
      rw [h.1, h.2]
  | dual a => rw [hn] at h; simp [DecoNode.eraseAt] at h
  | deco g a =>
      rw [hn] at h
      simp only [DecoNode.eraseAt, WordNode.cat.injEq] at h
      exact absurd h.2.symm hy

/-- An empty node of the erased program is an empty node of the original. -/
theorem node_of_erase_empty {P : DecoProgram} {R : ℕ} (hR : R < P.length)
    (h : (eraseDecorated P).getD R .empty = .empty) : P[R]'hR = .empty := by
  rw [eraseDecorated_getD hR] at h
  cases hn : P[R]'hR with
  | empty => rfl
  | letter t => rw [hn] at h; simp [DecoNode.eraseAt] at h
  | cat a b => rw [hn] at h; simp [DecoNode.eraseAt] at h
  | dual a => rw [hn] at h; simp [DecoNode.eraseAt] at h
  | deco g a => rw [hn] at h; simp [DecoNode.eraseAt] at h

/-- **The copy of a concatenation reads the copy of its left child, then the copy of its right child.** -/
theorem word_copyRoot_cat {P : DecoProgram} {a R start l r : ℕ} (h : IsCopyRoot ws P a R start)
    (hn : ws.getD a .empty = .cat l r) (hr : r < a) :
    P.word R = (if l < a then P.word (start + treeSize ws l - 1) else []) ++ P.word (R - 1) := by
  obtain ⟨hR1, hRl⟩ := h.root
  have hT := treeSize_cat hn
  have hTr := one_le_treeSize ws r
  have hg := h.getD
  unfold copyRootNode at hg
  rw [hn] at hg
  simp only [hr, ↓reduceIte] at hg hT
  have hnode := node_of_erase_cat hRl hg (by omega)
  rw [DecoProgram.word_eq_read P hRl, hnode]
  simp only [DecoNode.read]
  by_cases hl : l < a
  · simp only [hl, ↓reduceIte] at hT ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show R - 1 - treeSize ws r < R by omega)),
      ite_eq_left_of_eq_true _ _ (eq_true (show R - 1 < R by omega))]
    congr 2
    omega
  · simp only [hl, ↓reduceIte] at hT ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl R)),
      ite_eq_left_of_eq_true _ _ (eq_true (show R - 1 < R by omega))]

/-- The copy of the empty word reads the empty word. -/
theorem word_copyRoot_empty {P : DecoProgram} {a R start : ℕ} (h : IsCopyRoot ws P a R start)
    (hn : ws.getD a .empty = .empty) : P.word R = [] := by
  have hRl := h.root.2
  have hg := h.getD
  unfold copyRootNode at hg
  rw [hn] at hg
  rw [DecoProgram.word_eq_read P hRl, node_of_erase_empty hRl hg]
  rfl

/-- **The copy of a spine reads the copies of its pieces in order**, at the prefix sums of the sizes of their trees from
the first address of the copy. -/
theorem word_copyRoot_spine : ∀ (f : ℕ) {P : DecoProgram} {a R start : ℕ}, IsCopyRoot ws P a R start →
    P.word R = ((catSpine ws f a).mapIdx fun i _ =>
      P.word (start + (((catSpine ws f a).take (i + 1)).map (treeSize ws)).sum - 1)).flatten
  | 0, P, a, R, start, h => by
      have hr := h.root.1
      simp only [catSpine, List.mapIdx_singleton, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
      congr 1
      omega
  | f + 1, P, a, R, start, h => by
      have hr := h.root.1
      rw [catSpine]
      cases hn : ws.getD a .empty with
      | cat c r =>
          simp only
          by_cases hcr : c < a ∧ r < a
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hcr), word_copyRoot_cat h hn hcr.2,
              ite_eq_left_of_eq_true _ _ (eq_true hcr.1), word_copyRoot_spine f (h.cat_right hn hcr.2),
              List.mapIdx_cons, List.flatten_cons]
            simp only [hcr.1, ↓reduceIte, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero]
            congr 1
            congr 1
            apply List.ext_getElem (by simp)
            intro n h1 h2
            simp only [List.getElem_mapIdx]
            congr 1
            omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hcr)]
            simp only [List.mapIdx_singleton, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
            congr 1
            omega
      | empty =>
          simp only [List.mapIdx_nil, List.flatten_nil]
          exact word_copyRoot_empty h hn
      | letter x d =>
          simp only [List.mapIdx_singleton, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
          congr 1
          omega
      | dual x =>
          simp only [List.mapIdx_singleton, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
          congr 1
          omega

/-- The copy of a tree reads a word as long as the word of the tree. -/
theorem length_word_copyRoot {P : DecoProgram} {a R start : ℕ} (h : IsCopyRoot ws P a R start) :
    (P.word R).length = (ws.word a).length := by
  have e := congrArg List.length (word_eraseDecorated P R)
  rw [List.length_map, h.copy_rel.word] at e
  exact e

end CopyRoot

/-! ## The pieces of the recipe words in the decorated replay -/

section Derived

variable (dd : MacroState → RecipeDatum) (p : MacroState)

/-- **Every piece read in a recipe word is an interval of the word of its copy** in the decorated replay
(Lemma 14.34): the leg is the end of the word, and a piece of the spine follows the earlier pieces. -/
theorem word_pieces {t : ℕ} (ht : t ∈ recipeAddrs p) :
    List.Forall₂ (fun a kn => (compressDeco (derivedProg dd) wrapperAddr p).word a =
        (((compressDeco (derivedProg dd) wrapperAddr p).word (derivedRa dd p t)).drop kn.1).take kn.2)
      (pieceAddrs dd p t) (wordPieces p.1.1 t) := by
  obtain ⟨start, hc⟩ := isCopyRoot_derivedRa dd p ht
  unfold pieceAddrs wordPieces
  refine List.rel_append ?_ ?_
  · unfold legAddrs legPieces
    cases hn : p.1.1.getD t .empty with
    | cat c r =>
        simp only
        by_cases hr : r < t
        · simp only [hr, ↓reduceIte]
          refine List.Forall₂.cons ?_ List.Forall₂.nil
          have hw := word_copyRoot_cat hc hn hr
          have hlr := length_word_copyRoot (hc.cat_right hn hr)
          have hwt : p.1.1.word t = (if c < t then p.1.1.word c else []) ++ p.1.1.word r := by
            rw [word_eq_read_getD p.1.1 t, hn]
            simp only [WordNode.read, hr, ↓reduceIte]
          simp only
          rw [hw]
          by_cases hc' : c < t
          · have hlc := length_word_copyRoot (hc.cat_left hn hc')
            simp only [hc', ↓reduceIte] at hwt ⊢
            rw [hwt, List.length_append, Nat.add_sub_cancel, List.drop_left' hlc,
              List.take_of_length_le (le_of_eq hlr)]
          · simp only [hc', ↓reduceIte, List.nil_append] at hwt ⊢
            rw [hwt, Nat.sub_self, List.drop_zero, List.take_of_length_le (le_of_eq hlr)]
        · simp only [hr, ↓reduceIte]
          exact List.Forall₂.nil
    | empty => exact List.Forall₂.nil
    | letter x d => exact List.Forall₂.nil
    | dual x => exact List.Forall₂.nil
  · unfold spineOffsets
    by_cases htl : t < p.1.1.length
    · have hsp : origSpine p.1.1 t = catSpine p.1.1 p.1.1.length t := by
        unfold origSpine spinePieces
        rw [ite_eq_left_of_eq_true _ _ (eq_true htl)]
      have hroot := hc.root
      have hlen : (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p)).length =
          (compressDeco (derivedProg dd) wrapperAddr p).length := by
        rw [eraseDecorated, List.length_mapIdx]
      have hrel := spinePieces_copyRel hc.copy_rel htl (by rw [hlen]; exact hroot.2)
      rw [show spinePieces (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p)) (derivedRa dd p t) =
        copySpineT dd p t from spinePieces_derived dd p ht] at hrel
      have hW := word_copyRoot_spine p.1.1.length hc
      have hcopy : copySpineT dd p t = (catSpine p.1.1 p.1.1.length t).mapIdx fun i _ =>
          start + (((catSpine p.1.1 p.1.1.length t).take (i + 1)).map (treeSize p.1.1)).sum - 1 := by
        unfold copySpineT
        rw [hsp]
        have hs : derivedRa dd p t + 1 - treeSize p.1.1 t = start := by omega
        rw [hs]
      unfold spinePieces at hrel
      have hlw : ∀ j (hj : j < (catSpine p.1.1 p.1.1.length t).length),
          ((compressDeco (derivedProg dd) wrapperAddr p).word ((copySpineT dd p t)[j]'(by
            rw [hcopy, List.length_mapIdx]; exact hj))).length =
            (p.1.1.word ((catSpine p.1.1 p.1.1.length t)[j]'hj)).length := by
        intro j hj
        have hj' : j < (copySpineT dd p t).length := by rw [hcopy, List.length_mapIdx]; exact hj
        have e := (List.forall₂_iff_get.mp hrel).2 j hj hj'
        simp only [List.get_eq_getElem] at e
        have e2 := congrArg List.length (word_eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p)
          ((copySpineT dd p t)[j]'hj'))
        rw [List.length_map, e.word] at e2
        exact e2
      rw [hsp]
      refine CutGraph.forall₂_of_getElem (by rw [hcopy, List.length_mapIdx, List.length_mapIdx]) fun i h1 h2 => ?_
      have hi : i < (catSpine p.1.1 p.1.1.length t).length := by simpa using h2
      simp only [List.getElem_mapIdx]
      set L := (catSpine p.1.1 p.1.1.length t).mapIdx fun i _ =>
        (compressDeco (derivedProg dd) wrapperAddr p).word
          (start + (((catSpine p.1.1 p.1.1.length t).take (i + 1)).map (treeSize p.1.1)).sum - 1) with hL
      have hLi : i < L.length := by rw [hL, List.length_mapIdx]; exact hi
      have hLget : L[i]'hLi = (compressDeco (derivedProg dd) wrapperAddr p).word ((copySpineT dd p t)[i]'h1) := by
        simp only [hL, hcopy, List.getElem_mapIdx]
      have hpre : ((L.take i).map List.length).sum =
          (((catSpine p.1.1 p.1.1.length t).take i).map fun y => (p.1.1.word y).length).sum := by
        congr 1
        apply List.ext_getElem (by simp [hL])
        intro j hj1 hj2
        simp only [List.length_map, List.length_take] at hj1
        have hj : j < (catSpine p.1.1 p.1.1.length t).length := by
          simp only [hL, List.length_mapIdx] at hj1; omega
        simp only [List.getElem_map, List.getElem_take]
        have := hlw j hj
        simp only [hcopy, List.getElem_mapIdx] at this
        simp only [hL, List.getElem_mapIdx]
        exact this
      have hlast : (L[i]'hLi).length = (p.1.1.word ((catSpine p.1.1 p.1.1.length t)[i]'hi)).length := by
        rw [hLget]
        exact hlw i hi
      rw [← hLget, hW, ← hpre, ← hlast]
      exact (drop_take_flatten L i hLi).symm
    · have h0 : origSpine p.1.1 t = [] := by
        unfold origSpine
        rw [ite_eq_right_of_eq_false _ _ (eq_false htl)]
      have h1 : copySpineT dd p t = [] := by
        unfold copySpineT
        rw [h0]
        rfl
      rw [h1, h0]
      exact List.Forall₂.nil

/-- The copies of the pieces lie in the decorated replay. -/
theorem pieceAddrs_lt {t : ℕ} (ht : t ∈ recipeAddrs p) :
    ∀ a ∈ pieceAddrs dd p t, a < (compressDeco (derivedProg dd) wrapperAddr p).length := by
  obtain ⟨start, hc⟩ := isCopyRoot_derivedRa dd p ht
  have hR := hc.root.2
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · unfold legAddrs at ha
    split at ha
    · split_ifs at ha
      · simp only [List.mem_singleton] at ha
        omega
      · simp at ha
    · simp at ha
  · rw [← spinePieces_derived dd p ht] at ha
    have hlen : (TrackW.derivedWords dd p).length = (compressDeco (derivedProg dd) wrapperAddr p).length := by
      rw [TrackW.derivedWords_eq, eraseDecorated, List.length_mapIdx]
    have := catSpine_lt _ _ _ (by rw [hlen]; exact hR) a ha
    rwa [hlen] at this

/-- **The legs that the expressions read are copies of pieces.** -/
theorem mem_pieceAddrs_of_leg {a : ℕ} (ha : a ∈ TrackW.derivedLegAddrs dd p) :
    ∃ t ∈ recipeAddrs p, a ∈ pieceAddrs dd p t := by
  unfold TrackW.derivedLegAddrs at ha
  obtain ⟨t, ht, hta⟩ := List.mem_filterMap.mp ha
  refine ⟨t, ht, List.mem_append_left _ ?_⟩
  unfold legAddrs
  cases hn : p.1.1.getD t .empty with
  | cat c r =>
      simp only [hn] at hta ⊢
      by_cases hr : r < t
      · simp only [hr, ↓reduceIte, Option.some.injEq] at hta ⊢
        simp [hta]
      · simp [hr] at hta
  | empty => simp only [hn, reduceCtorEq] at hta
  | letter x d => simp only [hn, reduceCtorEq] at hta
  | dual x => simp only [hn, reduceCtorEq] at hta

/-- **The pieces of the spines that the expressions read are copies of pieces.** -/
theorem mem_pieceAddrs_of_spine {t a : ℕ} (ht : t ∈ recipeAddrs p)
    (ha : a ∈ spinePieces (TrackW.derivedWords dd p) (derivedRa dd p t)) : a ∈ pieceAddrs dd p t := by
  rw [spinePieces_derived dd p ht] at ha
  exact List.mem_append_right _ ha

end Derived

end KeyRuns

end SymPlGH.Record.Direct
