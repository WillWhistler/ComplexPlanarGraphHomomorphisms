module

public import SymPlGH.Even.Direct.Program
public import SymPlGH.Even.Direct.WordProgramNodes
public import SymPlGH.Even.Direct.Compile.CompileWordCaps

/-!
# The segments of a ribbon and the words they spell

Lemma 14.23 (the storage of the strings): each segment
references a ribbon interval forward or in reversed dual order, or starts a fresh letter; at a turn the list is
reversed and dualized, and at a passage decorated by its slot action.

A segment is an interval of the word at an address of the word program, read forward or in reversed dual order, with
the direction of the strands of its letters and their rank (`RSeg`). The interval is counted on the forward word of the
address, so the operations on segments do not read the program. A list of segments represents three words at once: its
letters (`segsWord`), its directions (`segsDirs`) and its ranks (`segsRanks`). An interval of a list is cut out by
cutting at most two segments (`takeSegs`, `dropSegs`, `sliceSegs`), the reversed dual of a list reverses it and
dualizes each segment, flipping its direction (`dualSegsR`), and a passage raises the ranks (`RSeg.rankUp`).

* `SegRep`: a representation of words by segments, on the segments satisfying a property kept by the cuts, the dual
  and the passage; `SegRep.takeSegs_spec`, `SegRep.dropSegs_spec`, `SegRep.sliceSegs_spec`, `SegRep.dualSegs_spec`,
  `SegRep.rankUp_spec`: the operations on lists of segments represent those on their words.
* `wordRep`, `dirRep`, `rankRep`: the letters (on the segments that fit the program), the directions and the ranks.
* `RSeg.Fits.append`, `RSeg.word_append`, `SegsFlattenR.append`: an extension of the program keeps every segment that
  fits it, and its letters.
* `seedSegsR`: one segment for every letter of a seed word (`segsWord_seedSegsR`, `fits_seedSegsR`,
  `segsDirs_seedSegsR`, `segsRanks_seedSegsR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The dual of a letter: its label with the other orientation. -/
abbrev Letter.dual := @SymPlGH.Record.Direct.dualLetter

/-- Dualizing a letter twice gives it back. -/
theorem Letter.dual_dual (a : Letter) : Letter.dual (Letter.dual a) = a := by
  simp [Letter.dual, SymPlGH.Record.Direct.dualLetter]

/-- The dual word is the reversed word of dual letters. -/
theorem dualWord_eq_map (w : Word) : WordNode.dualWord w = w.reverse.map Letter.dual := by
  unfold WordNode.dualWord
  exact List.map_congr_left fun x _ => by rcases x with ⟨a, b⟩; rfl

/-- **A segment of a ribbon**: the interval `[first, first + len)` of the word at the address `addr` of the word
program, read forward (`orient = true`) or in reversed dual order, the direction `fwd` of the strands of its letters
and their rank (the number of passages from their starts). -/
structure RSeg where
  addr : ℕ
  orient : Bool
  first : ℕ
  len : ℕ
  fwd : Bool
  rank : ℕ

namespace RSeg

/-- The interval of a segment, read forward. -/
def forward (ws : WordProgram) (s : RSeg) : Word := ((ws.word s.addr).drop s.first).take s.len

/-- The letters of a segment: its interval in its orientation. -/
def word (ws : WordProgram) (s : RSeg) : Word :=
  if s.orient then s.forward ws else WordNode.dualWord (s.forward ws)

/-- The first `k` letters of a segment: the first `k` letters of its interval when it is read forward, the last `k`
when it is read in reversed dual order. -/
def takeAt (s : RSeg) (k : ℕ) : RSeg :=
  if s.orient then { s with len := min k s.len }
  else { s with first := s.first + (s.len - min k s.len), len := min k s.len }

/-- The letters of a segment after the first `k`. -/
def dropAt (s : RSeg) (k : ℕ) : RSeg :=
  if s.orient then { s with first := s.first + k, len := s.len - k } else { s with len := s.len - k }

/-- The reversed dual of a segment: the same interval in the other orientation, the direction flipped. -/
def dual (s : RSeg) : RSeg := { s with orient := !s.orient, fwd := !s.fwd }

/-- The ranks raised by one passage. -/
def rankUp (s : RSeg) : RSeg := { s with rank := s.rank + 1 }

/-- A segment lies in the word of its address. -/
def Fits (ws : WordProgram) (s : RSeg) : Prop := s.first + s.len ≤ (ws.word s.addr).length

/-- The forward word of a fitting segment has its length. -/
theorem length_forward {ws : WordProgram} {s : RSeg} (h : s.Fits ws) : (s.forward ws).length = s.len := by
  unfold forward
  unfold Fits at h
  rw [List.length_take, List.length_drop]
  omega

/-- The word of a fitting segment has its length. -/
theorem length_word {ws : WordProgram} {s : RSeg} (h : s.Fits ws) : (s.word ws).length = s.len := by
  unfold word
  split_ifs
  · exact length_forward h
  · rw [dualWord_eq_map, List.length_map, List.length_reverse]
    exact length_forward h

/-- The word of a prefix of a segment is the prefix of the word. -/
theorem word_takeAt {ws : WordProgram} {s : RSeg} {k : ℕ} (h : s.Fits ws) (hk : k ≤ s.len) :
    (s.takeAt k).word ws = (s.word ws).take k := by
  rcases s with ⟨addr, orient, first, len, fwd, rank⟩
  have hmin : min k len = k := Nat.min_eq_left hk
  have h' : first + len ≤ (ws.word addr).length := h
  cases orient
  · change WordNode.dualWord (((ws.word addr).drop (first + (len - min k len))).take (min k len)) =
      (WordNode.dualWord (((ws.word addr).drop first).take len)).take k
    generalize ws.word addr = w at h' ⊢
    have hl : min len (w.length - first) = len := by omega
    have hk' : len - (len - k) = k := by omega
    rw [hmin, dualWord_eq_map, dualWord_eq_map, ← List.map_take, List.take_reverse, List.length_take,
      List.length_drop, hl, List.drop_take, List.drop_drop, hk']
  · change ((ws.word addr).drop first).take (min k len) = (((ws.word addr).drop first).take len).take k
    rw [List.take_take]

/-- The word of a suffix of a segment is the suffix of the word. -/
theorem word_dropAt {ws : WordProgram} {s : RSeg} {k : ℕ} (h : s.Fits ws) (hk : k ≤ s.len) :
    (s.dropAt k).word ws = (s.word ws).drop k := by
  rcases s with ⟨addr, orient, first, len, fwd, rank⟩
  have h' : first + len ≤ (ws.word addr).length := h
  cases orient
  · change WordNode.dualWord (((ws.word addr).drop first).take (len - k)) =
      (WordNode.dualWord (((ws.word addr).drop first).take len)).drop k
    generalize ws.word addr = w at h' ⊢
    have hl : min len (w.length - first) = len := by omega
    rw [dualWord_eq_map, dualWord_eq_map, ← List.map_drop, List.drop_reverse, List.length_take,
      List.length_drop, hl, List.take_take, Nat.min_eq_left (Nat.sub_le len k)]
  · change ((ws.word addr).drop (first + k)).take (len - k) = (((ws.word addr).drop first).take len).drop k
    rw [List.drop_take, List.drop_drop]

/-- The word of the dual segment is the dual word. -/
theorem word_dual (ws : WordProgram) (s : RSeg) : s.dual.word ws = (s.word ws).reverse.map Letter.dual := by
  rcases s with ⟨addr, orient, first, len, fwd, rank⟩
  cases orient
  · change ((ws.word addr).drop first).take len =
      (WordNode.dualWord (((ws.word addr).drop first).take len)).reverse.map Letter.dual
    rw [dualWord_eq_map, List.map_reverse, List.map_map, List.map_reverse, List.reverse_reverse]
    exact (List.map_id'' (fun a => Letter.dual_dual a) _).symm
  · exact dualWord_eq_map _

/-- Prefixes of fitting segments fit. -/
theorem Fits.takeAt {ws : WordProgram} {s : RSeg} (h : s.Fits ws) (k : ℕ) : (s.takeAt k).Fits ws := by
  unfold Fits at h ⊢
  unfold RSeg.takeAt
  split_ifs <;> dsimp only <;> omega

/-- Suffixes of fitting segments fit. -/
theorem Fits.dropAt {ws : WordProgram} {s : RSeg} (h : s.Fits ws) {k : ℕ} (hk : k ≤ s.len) :
    (s.dropAt k).Fits ws := by
  unfold Fits at h ⊢
  unfold RSeg.dropAt
  split_ifs <;> dsimp only <;> omega

/-- Duals of fitting segments fit. -/
theorem Fits.dual {ws : WordProgram} {s : RSeg} (h : s.Fits ws) : s.dual.Fits ws := h

/-- Raising the rank keeps a segment fitting. -/
theorem Fits.rankUp {ws : WordProgram} {s : RSeg} (h : s.Fits ws) : s.rankUp.Fits ws := h

/-- **An extension of the program keeps a segment that fits**: off the program the word is empty, so a segment that
fits there is empty. -/
theorem Fits.append {ws : WordProgram} {s : RSeg} (h : s.Fits ws) (more : WordProgram) : s.Fits (ws ++ more) := by
  unfold Fits at h ⊢
  by_cases ha : s.addr < ws.length
  · rw [WordProgram.word_append ws more ha]
    exact h
  · rw [WordProgram.word_of_le ws (by omega), List.length_nil] at h
    omega

/-- **An extension of the program keeps the letters of a segment that fits.** -/
theorem word_append {ws : WordProgram} {s : RSeg} (h : s.Fits ws) (more : WordProgram) :
    s.word (ws ++ more) = s.word ws := by
  by_cases ha : s.addr < ws.length
  · unfold word forward
    rw [WordProgram.word_append ws more ha]
  · have h' : s.first + s.len ≤ (ws.word s.addr).length := h
    rw [WordProgram.word_of_le ws (by omega), List.length_nil] at h'
    have hl : s.len = 0 := by omega
    unfold word forward
    rw [hl]
    simp

end RSeg

/-- The letters of a list of segments. -/
def segsWord (ws : WordProgram) (l : List RSeg) : Word := l.flatMap (RSeg.word ws)

/-- The first `k` letters of a list of segments, cutting at most one segment. -/
def takeSegs : ℕ → List RSeg → List RSeg
  | _, [] => []
  | k, s :: l => if k ≤ s.len then [s.takeAt k] else s :: takeSegs (k - s.len) l

/-- The letters of a list of segments after the first `k`, cutting at most one segment. -/
def dropSegs : ℕ → List RSeg → List RSeg
  | _, [] => []
  | k, s :: l => if k < s.len then s.dropAt k :: l else dropSegs (k - s.len) l

/-- The interval `[first, first + len)` of a list of segments. -/
def sliceSegs (l : List RSeg) (first len : ℕ) : List RSeg := takeSegs len (dropSegs first l)

/-- The reversed dual of a list of segments. -/
def dualSegsR (l : List RSeg) : List RSeg := (l.map RSeg.dual).reverse

/-- **The segments represent the words of the ribbons** (SegsFlatten). -/
def SegsFlattenR (ws : WordProgram) (S : ℕ → List RSeg) (W : ℕ → Word) : Prop := ∀ e, segsWord ws (S e) = W e

/-- **An extension of the program keeps the letters of segments that fit.** -/
theorem segsWord_append {ws : WordProgram} {l : List RSeg} (h : ∀ s ∈ l, s.Fits ws) (more : WordProgram) :
    segsWord (ws ++ more) l = segsWord ws l :=
  List.flatMap_congr fun s hs => RSeg.word_append (h s hs) more

/-- Flattening segments is preserved by appending words. -/
theorem SegsFlattenR.append {ws : WordProgram} {S : ℕ → List RSeg} {W : ℕ → Word} (hW : SegsFlattenR ws S W)
    (fits : ∀ e, ∀ s ∈ S e, s.Fits ws) (more : WordProgram) : SegsFlattenR (ws ++ more) S W :=
  fun e => (segsWord_append (fits e) more).trans (hW e)

/-! ## Representations of words by segments -/

/-- **A representation of words by segments** on the segments satisfying `good`: the word of a segment has its
length, the cuts and the dual of a segment and the raised ranks are read on its word, and `good` is kept. -/
structure SegRep (α : Type) where
  good : RSeg → Prop
  rep : RSeg → List α
  dualA : α → α
  passA : α → α
  length_rep : ∀ s, good s → (rep s).length = s.len
  rep_takeAt : ∀ s k, good s → k ≤ s.len → rep (s.takeAt k) = (rep s).take k
  rep_dropAt : ∀ s k, good s → k ≤ s.len → rep (s.dropAt k) = (rep s).drop k
  rep_dual : ∀ s, good s → rep s.dual = (rep s).reverse.map dualA
  rep_rankUp : ∀ s, good s → rep s.rankUp = (rep s).map passA
  good_takeAt : ∀ s k, good s → k ≤ s.len → good (s.takeAt k)
  good_dropAt : ∀ s k, good s → k ≤ s.len → good (s.dropAt k)
  good_dual : ∀ s, good s → good s.dual
  good_rankUp : ∀ s, good s → good s.rankUp

namespace SegRep

variable {α : Type} (Rp : SegRep α)

/-- The word of a list of segments. -/
def segs (l : List RSeg) : List α := l.flatMap Rp.rep

/-- All segments of a list are good. -/
def AllGood (l : List RSeg) : Prop := ∀ s ∈ l, Rp.good s

/-- The empty segment list represents the empty list. -/
theorem segs_nil : Rp.segs [] = [] := rfl

/-- A segment list headed by `s` represents its representative followed by the rest. -/
theorem segs_cons (s : RSeg) (l : List RSeg) : Rp.segs (s :: l) = Rp.rep s ++ Rp.segs l := by
  simp [segs]

/-- The representation of a concatenation is the concatenation of the representations. -/
theorem segs_append (l l' : List RSeg) : Rp.segs (l ++ l') = Rp.segs l ++ Rp.segs l' := by
  simp [segs]

/-- Taking segments represents the prefix and keeps them good. -/
theorem takeSegs_spec : ∀ (k : ℕ) (l : List RSeg), Rp.AllGood l →
    Rp.segs (takeSegs k l) = (Rp.segs l).take k ∧ Rp.AllGood (takeSegs k l)
  | _, [], _ => ⟨by simp [takeSegs, segs], fun _ h => absurd h (by simp [takeSegs])⟩
  | k, s :: l, hg => by
      have hs : Rp.good s := hg s List.mem_cons_self
      have hl : Rp.AllGood l := fun t ht => hg t (List.mem_cons_of_mem _ ht)
      have hlen := Rp.length_rep s hs
      unfold takeSegs
      split_ifs with hk
      · refine ⟨?_, fun t ht => ?_⟩
        · rw [segs_cons, segs_cons, segs_nil, List.append_nil, Rp.rep_takeAt s k hs hk,
            List.take_append_of_le_length (by rw [hlen]; exact hk)]
        · rw [List.mem_singleton.mp ht]
          exact Rp.good_takeAt s k hs hk
      · obtain ⟨e, g⟩ := takeSegs_spec (k - s.len) l hl
        refine ⟨?_, fun t ht => ?_⟩
        · have h1 : (Rp.rep s).take k = Rp.rep s := List.take_of_length_le (by rw [hlen]; omega)
          rw [segs_cons, segs_cons, e, List.take_append, h1, hlen]
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact hs
          · exact g t ht

/-- Dropping segments represents the suffix and keeps them good. -/
theorem dropSegs_spec : ∀ (k : ℕ) (l : List RSeg), Rp.AllGood l →
    Rp.segs (dropSegs k l) = (Rp.segs l).drop k ∧ Rp.AllGood (dropSegs k l)
  | k, [], _ => ⟨by simp [dropSegs, segs], fun _ h => absurd h List.not_mem_nil⟩
  | k, s :: l, hg => by
      have hs : Rp.good s := hg s List.mem_cons_self
      have hl : Rp.AllGood l := fun t ht => hg t (List.mem_cons_of_mem _ ht)
      have hlen := Rp.length_rep s hs
      unfold dropSegs
      split_ifs with hk
      · refine ⟨?_, fun t ht => ?_⟩
        · rw [segs_cons, segs_cons, Rp.rep_dropAt s k hs hk.le,
            List.drop_append_of_le_length (by rw [hlen]; omega)]
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact Rp.good_dropAt s k hs hk.le
          · exact hl t ht
      · obtain ⟨e, g⟩ := dropSegs_spec (k - s.len) l hl
        refine ⟨?_, g⟩
        have h1 : (Rp.rep s).drop k = [] := List.drop_eq_nil_of_le (by rw [hlen]; omega)
        rw [e, segs_cons, List.drop_append, h1, hlen, List.nil_append]

/-- Slicing segments represents the slice and keeps them good. -/
theorem sliceSegs_spec (l : List RSeg) (hg : Rp.AllGood l) (first len : ℕ) :
    Rp.segs (sliceSegs l first len) = ((Rp.segs l).drop first).take len ∧ Rp.AllGood (sliceSegs l first len) := by
  obtain ⟨e1, g1⟩ := Rp.dropSegs_spec first l hg
  obtain ⟨e2, g2⟩ := Rp.takeSegs_spec len _ g1
  exact ⟨by rw [sliceSegs, e2, e1], g2⟩

/-- Dualizing segments represents the reversed dual and keeps them good. -/
theorem dualSegs_spec (l : List RSeg) (hg : Rp.AllGood l) :
    Rp.segs (dualSegsR l) = (Rp.segs l).reverse.map Rp.dualA ∧ Rp.AllGood (dualSegsR l) := by
  induction l with
  | nil => exact ⟨rfl, fun _ h => absurd h (by simp [dualSegsR])⟩
  | cons s l ih =>
      have hs : Rp.good s := hg s List.mem_cons_self
      have hl : Rp.AllGood l := fun t ht => hg t (List.mem_cons_of_mem _ ht)
      obtain ⟨e, g⟩ := ih hl
      have hd : dualSegsR (s :: l) = dualSegsR l ++ [s.dual] := by
        simp [dualSegsR]
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hd, segs_append, e, segs_cons, segs_nil, List.append_nil, Rp.rep_dual s hs, segs_cons,
          List.reverse_append, List.map_append]
      · rw [hd] at ht
        rcases List.mem_append.mp ht with ht | ht
        · exact g t ht
        · rw [List.mem_singleton.mp ht]
          exact Rp.good_dual s hs

/-- Raising the ranks represents the passed values and keeps them good. -/
theorem rankUp_spec (l : List RSeg) (hg : Rp.AllGood l) :
    Rp.segs (l.map RSeg.rankUp) = (Rp.segs l).map Rp.passA ∧ Rp.AllGood (l.map RSeg.rankUp) := by
  induction l with
  | nil => exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons s l ih =>
      have hs : Rp.good s := hg s List.mem_cons_self
      have hl : Rp.AllGood l := fun t ht => hg t (List.mem_cons_of_mem _ ht)
      obtain ⟨e, g⟩ := ih hl
      refine ⟨?_, fun t ht => ?_⟩
      · rw [List.map_cons, segs_cons, segs_cons, e, Rp.rep_rankUp s hs, List.map_append]
      · rw [List.map_cons] at ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Rp.good_rankUp s hs
        · exact g t ht

end SegRep

/-! ## The letters, the directions and the ranks -/

/-- **The letters of the segments**, on the segments that fit the program. -/
def wordRep (ws : WordProgram) : SegRep Letter where
  good := RSeg.Fits ws
  rep := RSeg.word ws
  dualA := Letter.dual
  passA := id
  length_rep _ h := RSeg.length_word h
  rep_takeAt _ _ h hk := RSeg.word_takeAt h hk
  rep_dropAt _ _ h hk := RSeg.word_dropAt h hk
  rep_dual s _ := RSeg.word_dual ws s
  rep_rankUp s _ := (List.map_id (RSeg.word ws s)).symm
  good_takeAt _ k h _ := h.takeAt k
  good_dropAt _ _ h hk := h.dropAt hk
  good_dual _ h := h.dual
  good_rankUp _ h := h.rankUp

/-! ## The seed segments -/

end SymPlGH.Record.Direct
