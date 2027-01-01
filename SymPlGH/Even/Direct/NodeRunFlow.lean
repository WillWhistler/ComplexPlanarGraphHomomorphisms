module

public import SymPlGH.Even.Direct.Replay.ReplayOracleInv
public import SymPlGH.Even.Direct.RecipeSegments
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead

/-!
# The runs of a node of a replay state

See Section 12. Every word at a port of a node is a list of stored segments (`RecipeSegments`), and the positions of the
letters of a segment at the port are those of the decorated word of the segment under one accumulated member, a group
term in the variables of the node and in the frames of the runs that enter it (`AccTerm.frame`).

* `segSel`: the decorated word of a list of segments under one member each, and its letters and lengths;
* `stateOK_of_flow`: a node is in order once its oracle fits and, at every reading of its variables at which its
  carried positions hold, its turn tuple is compatible and its carried positions are the decorated words of its runs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Decorated words of segment lists -/

/-- **The decorated word of a list of segments under one member each**: the reference of every segment, in its
orientation, under its member. -/
def segSel {G : Type} (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G) : DecoSel R G :=
  catSels (List.zipWith (fun s g => .ref s.1 g s.2.1) l ms)

/-- Mapping a segment selection maps its members. -/
theorem segSel_map {G G' : Type} (f : G → G') (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G) :
    (segSel (R := R) l ms).map f = segSel l (ms.map f) := by
  rw [segSel, segSel, map_catSels, List.map_zipWith, List.zipWith_map_right]
  rfl

/-- The decorated word of a segment list reads its segments by address and orientation only. -/
theorem segSel_congr_key {G : Type} {l l' : List (ℕ × Bool × Bool × ℕ)} (h : l.map segKey = l'.map segKey)
    (ms : List G) : segSel (R := R) l ms = segSel l' ms := by
  have e : ∀ L : List (ℕ × Bool × Bool × ℕ),
      List.zipWith (fun s g => (DecoSel.ref s.1 g s.2.1 : DecoSel R G)) L ms =
        List.zipWith (fun k g => DecoSel.ref k.1 g k.2.1) (L.map segKey) ms := by
    intro L
    rw [List.zipWith_map_left]
    rfl
  rw [segSel, segSel, e l, e l', h]

/-- Lists with the same keys have the same length. -/
theorem length_eq_of_key {l l' : List (ℕ × Bool × Bool × ℕ)} (h : l.map segKey = l'.map segKey) :
    l.length = l'.length := by
  have := congrArg List.length h
  simpa using this

variable (P : DecoProgram) (D : DecoReading R)

/-- **The selected word of a segment list**: the words of its segments, each under its member. -/
theorem den_segSel (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (ev : AccTerm → R.Perms) :
    DecoSel.den P D ((segSel l ms).map ev) =
      (List.zipWith (fun s m => (decoWordAt P s.1 s.2.1).map (D.selOf (ev m))) l ms).flatten := by
  rw [segSel, map_catSels, den_catSels, List.map_zipWith, List.map_zipWith]
  rfl

/-- The denotation of a segment selection over concatenations is the concatenation of the
denotations. -/
theorem den_segSel_append (l l' : List (ℕ × Bool × Bool × ℕ)) (ms ms' : List AccTerm) (ev : AccTerm → R.Perms)
    (h : l.length = ms.length) :
    DecoSel.den P D ((segSel (l ++ l') (ms ++ ms')).map ev) =
      DecoSel.den P D ((segSel l ms).map ev) ++ DecoSel.den P D ((segSel l' ms').map ev) := by
  rw [den_segSel, den_segSel, den_segSel, List.zipWith_append h, List.flatten_append]

/-- The segments of a port read as the pairs `(address, orientation)` of the instrumented elimination. -/
def segPairs (l : List (ℕ × Bool × Bool × ℕ)) : List (ℕ × Bool) := l.map fun s => (s.1, s.2.1)

/-- The pairs of dual segments are the reversed flipped pairs. -/
theorem segPairs_dualSegs (l : List (ℕ × Bool × Bool × ℕ)) :
    segPairs (dualSegs l) = ((segPairs l).map fun s => (s.1, !s.2)).reverse := by
  simp [segPairs, dualSegs, List.map_reverse, List.map_map, Function.comp_def]

/-- The ports of a state read by the pair segments of the elimination are the segment lists of the ports. -/
theorem portSegsW_segPairs (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ) (q : ℕ × Bool) :
    portSegsW (fun e => segPairs (segsAt (addr e))) q = segPairs (portSegsAt segsAt addr q) := by
  unfold portSegsW portSegsAt
  split_ifs
  · rw [segPairs_dualSegs]
  · rfl

/-- **The decorated word of a port under the members of its runs is that of its segments.** -/
theorem runSel_eq_segSel {G : Type} (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ) (q : ℕ × Bool)
    (ms : List G) :
    runSel (R := R) (fun e => segPairs (segsAt (addr e))) q ms = segSel (portSegsAt segsAt addr q) ms := by
  rw [runSel, portSegsW_segPairs, segSel, segPairs, List.zipWith_map_left]

/-! ## A node in order from its flow -/

section Flow

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (segs : ℕ → List (ℕ × Bool))
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

/-! ## An occurrence read at its two sides -/

/-- A reader layer reads only as many slots as it has letters. -/
theorem readsLabels_take : ∀ (ls : List (Fin R.letters)) (y : List (Fin d)),
    readsLabels ls y = readsLabels ls (y.take ls.length)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: ls, t :: y => by
      simp only [readsLabels, List.length_cons, List.take_succ_cons]
      rw [← readsLabels_take ls y]

end Flow

/-! ## The decorated letters of a segment list -/

section Letters

/-- **The decorated letters of a segment list under its members**: for every letter, the member of its segment and
the decorated letter (address, index, orientation) it reads. -/
def letterRefs (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) : List (AccTerm × (ℕ × ℕ × Bool)) :=
  (List.zipWith (fun s m => (List.range (P.len s.1)).map fun i => (m, (s.1, i, s.2.1))) l ms).flatten

/-- The selected letter of a decorated letter under a member. -/
def refSel (ev : AccTerm → R.Perms) (e : AccTerm × (ℕ × ℕ × Bool)) :
    Option (Σ a : Fin R.letters, Fin (R.readerCount a)) :=
  ((decoWordAt P e.2.1 e.2.2.2)[e.2.2.1]?).map (D.selOf (ev e.1))

/-- Mapping the optional entries over the range of the length gives the entries as options. -/
theorem range_map_getElem? {α : Type} (w : List α) : (List.range w.length).map (fun i => w[i]?) = w.map some := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [h1]

/-- **The decorated letters of a segment list read its selected word.** -/
theorem letterRefs_sel (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (ev : AccTerm → R.Perms) :
    (letterRefs P l ms).map (refSel P D ev) = (DecoSel.den P D ((segSel l ms).map ev)).map some := by
  rw [den_segSel, letterRefs, List.map_flatten, List.map_flatten, List.map_zipWith, List.map_zipWith]
  congr 1
  congr 1
  funext s m
  rw [List.map_map, List.map_map]
  have e : (refSel P D ev ∘ fun i => (m, (s.1, i, s.2.1))) =
      Option.map (D.selOf (ev m)) ∘ fun i => (decoWordAt P s.1 s.2.1)[i]? := rfl
  rw [e, ← List.map_map, ← length_decoWordAt P s.1 s.2.1, range_map_getElem?, List.map_map]
  rfl

/-- There is one letter reference per letter of the denotation. -/
theorem length_letterRefs (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (ev : AccTerm → R.Perms) :
    (letterRefs P l ms).length = (DecoSel.den P D ((segSel l ms).map ev)).length := by
  have := congrArg List.length (letterRefs_sel P D l ms ev)
  simpa using this

/-- **The carried positions of a reader layer on a segment list**: one entry per letter, its reader variable counted
from `base`. -/
def carriedAt (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) :
    List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  (letterRefs P l ms).mapIdx fun j e => (e.1, e.2, base + j)

/-- There is one carried entry per letter reference. -/
theorem length_carriedAt (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) :
    (carriedAt P base l ms).length = (letterRefs P l ms).length := by
  simp [carriedAt]

/-- A tuple with the slots of a selected word, letter by letter, is the slot tuple of the word. -/
theorem selTurns_of_slots {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (y : List (Fin d)) (S : SelWord R)
    (hl : y.length = S.length) (h : ∀ j (hj : j < S.length), slotVal y j = (S[j]'hj).2.val) :
    y = selTurns hr S := by
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  apply Fin.ext
  have hj : j < S.length := by rwa [← hl]
  have := h j hj
  simp only [slotVal, List.getElem?_eq_getElem h1, Option.map_some, Option.getD_some] at this
  simp [selTurns, this]

end Letters

/-! ## The words of segment lists -/

section SegWords

/-- **The decorated word of a segment list**: the words of its segments in their orientations. -/
def segDecoWord (l : List (ℕ × Bool × Bool × ℕ)) : DecoWord := (l.map fun s => decoWordAt P s.1 s.2.1).flatten

/-- The segment word of a concatenation is the concatenation of the segment words. -/
theorem segDecoWord_append (l l' : List (ℕ × Bool × Bool × ℕ)) :
    segDecoWord P (l ++ l') = segDecoWord P l ++ segDecoWord P l' := by
  simp [segDecoWord]

/-- A zip with a function of the left entry is a map. -/
theorem zipWith_const_left {α β γ : Type} (f : α → γ) : ∀ (l : List α) (l' : List β), l.length = l'.length →
    List.zipWith (fun a _ => f a) l l' = l.map f
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
      simp only [List.zipWith_cons_cons, List.map_cons, zipWith_const_left f l l' (by simpa using h)]

/-- **The letters of the selected word of a segment list** are the datum letters of its decorated word. -/
theorem letters_den_segSel (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (ev : AccTerm → R.Perms)
    (hl : l.length = ms.length) :
    SelWord.letters (DecoSel.den P D ((segSel l ms).map ev)) = (segDecoWord P l).map fun t => D.lo t.1 := by
  rw [den_segSel, SelWord.letters, List.map_flatten, List.map_zipWith, segDecoWord, List.map_flatten, List.map_map]
  congr 1
  have e : (fun s m => List.map Sigma.fst ((decoWordAt P s.1 s.2.1).map (D.selOf (ev m)))) =
      fun (s : ℕ × Bool × Bool × ℕ) (_ : AccTerm) => (decoWordAt P s.1 s.2.1).map fun t => D.lo t.1 := by
    funext s m
    rw [List.map_map]
    rfl
  rw [e, zipWith_const_left _ l ms hl]
  rfl

/-- The decorated word of the dual of a segment list is the dual of its decorated word. -/
theorem segDecoWord_dualSegs : ∀ l : List (ℕ × Bool × Bool × ℕ),
    segDecoWord P (dualSegs l) = ((segDecoWord P l).reverse).map DecoLetter.dual
  | [] => rfl
  | s :: l => by
      rw [show s :: l = [s] ++ l from rfl, dualSegs_append, segDecoWord_append, segDecoWord_append,
        segDecoWord_dualSegs l, List.reverse_append, List.map_append]
      congr 1
      simp [segDecoWord, dualSegs, decoWordAt_not, List.map_reverse]

end SegWords

end SymPlGH.Record.Direct
