module

public import SymPlGH.Even.Direct.StrandSearch
public import SymPlGH.Even.Direct.Cut.CutTargetProgram

/-!
# The searches of a strand over blocks of numbers

Lemma 14.34 (the positions are computed from the finished diagram, without
scanning the expanded list). The words of a recipe may be exponentially long, so the searches run over blocks of
numbers, intervals read forward or backward (`blockCoords`), never over the expanded lists:

* the ends of the target with the kind of their missing partner are one block per word of the target
  (`tgtCoordBlocks`, `blockCoords_tgtCoordBlocks`), and the place of a number among them is read off the blocks
  (`blockIdx`, `blockIdx_eq`);
* the first letter of a strand is the first of the two searches over the states of the first ends of the letters
  followed to their partners of each kind (`optMin`, `strandRep_eq_blocks`);
* the marked numbers of a system are the blocks of its marked bands in the order of the source line
  (`System.markedBlocks`), read backward by the blocks in the other order (`revBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Blocks -/

/-- **Blocks read in the other order**: the blocks reversed, each read the other way. -/
def revBlocks (bs : List (ℕ × ℕ × Bool)) : List (ℕ × ℕ × Bool) := bs.reverse.map fun b => (b.1, b.2.1, !b.2.2)

/-- The coordinates of reversed blocks are reversed. -/
theorem blockCoords_revBlocks (bs : List (ℕ × ℕ × Bool)) : blockCoords (revBlocks bs) = (blockCoords bs).reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      unfold revBlocks at ih ⊢
      unfold blockCoords at ih ⊢
      rw [List.reverse_cons, List.map_append, List.flatMap_append, ih, List.flatMap_cons, List.reverse_append]
      obtain ⟨s, l, f⟩ := b
      cases f <;> simp

/-- **The place of a number among the numbers of a list of blocks.** -/
def blockIdx : List (ℕ × ℕ × Bool) → ℕ → ℕ
  | [], _ => 0
  | b :: bs, c => if b.1 ≤ c ∧ c < b.1 + b.2.1 then (if b.2.2 then c - b.1 else b.1 + b.2.1 - 1 - c)
      else b.2.1 + blockIdx bs c

/-- The index of `c` in a range from `s` is `c - s`. -/
theorem idxOf_range' {s l c : ℕ} (h : s ≤ c ∧ c < s + l) : (List.range' s l).idxOf c = c - s := by
  have hlt : c - s < (List.range' s l).length := by simp; omega
  have hget : (List.range' s l)[c - s]'hlt = c := by simp; omega
  have := SymPlGH.Record.Direct.idxOf_getElem_of_nodup List.nodup_range' hlt
  rwa [hget] at this

/-- The index of `c` in a reversed range from `s` is the mirrored index. -/
theorem idxOf_range'_reverse {s l c : ℕ} (h : s ≤ c ∧ c < s + l) :
    (List.range' s l).reverse.idxOf c = s + l - 1 - c := by
  have hlt : s + l - 1 - c < (List.range' s l).reverse.length := by simp; omega
  have hget : (List.range' s l).reverse[s + l - 1 - c]'hlt = c := by
    rw [List.getElem_reverse]
    simp
    omega
  have := SymPlGH.Record.Direct.idxOf_getElem_of_nodup (List.nodup_reverse.mpr List.nodup_range') hlt
  rwa [hget] at this

/-- **The place of a number among the numbers of blocks is read off the blocks.** -/
theorem blockIdx_eq : ∀ (bs : List (ℕ × ℕ × Bool)) (c : ℕ), blockIdx bs c = (blockCoords bs).idxOf c
  | [], _ => by simp [blockIdx, blockCoords]
  | ⟨s, l, f⟩ :: bs, c => by
      have ih := blockIdx_eq bs c
      unfold blockCoords at ih ⊢
      rw [List.flatMap_cons, blockIdx]
      simp only
      by_cases h : s ≤ c ∧ c < s + l
      · have hmem : c ∈ (if f then List.range' s l else (List.range' s l).reverse) := by
          cases f <;> simp [List.mem_range'_1] <;> omega
        rw [ite_eq_left h, List.idxOf_append_of_mem hmem]
        cases f
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (idxOf_range'_reverse h).symm
        · simp only [↓reduceIte]
          exact (idxOf_range' h).symm
      · have hmem : c ∉ (if f then List.range' s l else (List.range' s l).reverse) := by
          cases f <;> simp [List.mem_range'_1] <;> omega
        rw [ite_eq_right h, List.idxOf_append_of_notMem hmem, ih]
        cases f <;> simp

/-! ## The marked bands -/

namespace System

/-- **The blocks of the marked bands of a system**, in the order of the source line. -/
def markedBlocks (S : System Bool) : List (ℕ × ℕ × Bool) :=
  (S.src.filter S.markOf).map fun j => (S.srcStart j, S.lenOf j, true)

variable {S : System Bool}

/-- The mark at a coordinate of a source band is the mark of the band. -/
theorem markAt_srcStart_add (hS : S.WF) {j t : ℕ} (hj : j ∈ S.src) (ht : t < S.lenOf j) :
    S.markAt (S.srcStart j + t) = S.markOf j := by
  unfold markAt bandAt
  rw [locate_srcStart_add hS hj ht]
  rfl

/-- A coordinate is in the marked blocks exactly when it is marked. -/
theorem mem_blockCoords_markedBlocks (hS : S.WF) {c : ℕ} :
    c ∈ blockCoords S.markedBlocks ↔ c < S.size ∧ S.markAt c = true := by
  unfold blockCoords markedBlocks
  rw [List.flatMap_map, List.mem_flatMap]
  simp only [↓reduceIte, List.mem_range'_1, List.mem_filter]
  constructor
  · rintro ⟨j, ⟨hj, hm⟩, h1, h2⟩
    have hle := startOn_add_le S.lenOf hj
    obtain ⟨t, rfl⟩ : ∃ t, c = S.srcStart j + t := ⟨c - S.srcStart j, by omega⟩
    refine ⟨?_, by rw [markAt_srcStart_add hS hj (by omega)]; exact hm⟩
    unfold size
    unfold srcStart at h2 ⊢
    omega
  · rintro ⟨hc, hm⟩
    obtain ⟨i, hi, t, ht, rfl⟩ := exists_src hS hc
    rw [markAt_srcStart_add hS hi ht] at hm
    exact ⟨i, ⟨hi, hm⟩, by omega, by omega⟩

/-- The coordinates of the marked blocks have no repeats. -/
theorem nodup_blockCoords_markedBlocks (hS : S.WF) : (blockCoords S.markedBlocks).Nodup := by
  unfold blockCoords markedBlocks
  rw [List.flatMap_map]
  simp only [↓reduceIte]
  refine List.nodup_flatMap.mpr ⟨fun j _ => List.nodup_range', ?_⟩
  refine List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) ?_ (hS.nodup.filter _)
  intro a b ha hb hab c hca hcb
  rw [List.mem_filter] at ha hb
  rw [List.mem_range'_1] at hca hcb
  obtain ⟨t, rfl⟩ : ∃ t, c = S.srcStart a + t := ⟨c - S.srcStart a, by omega⟩
  have e := eq_of_srcStart_add_eq hS ha.1 hb.1 (t := t) (t' := S.srcStart a + t - S.srcStart b) (by omega) (by omega)
    (by omega)
  exact hab e.1

end System

/-! ## The first of two searches -/

/-- **The first of two optional numbers.** -/
def optMin : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- The minimum of shifted options is the shifted minimum. -/
theorem optMin_map_succ (a b : Option ℕ) : optMin (a.map Nat.succ) (b.map Nat.succ) = (optMin a b).map Nat.succ := by
  cases a <;> cases b <;> simp [optMin, Nat.succ_min_succ]

/-- **The first number with one of two properties is the first of the first numbers with each.** -/
theorem find?_range_or : ∀ (n : ℕ) (p q : ℕ → Bool),
    (List.range n).find? (fun i => p i || q i) = optMin ((List.range n).find? p) ((List.range n).find? q)
  | 0, _, _ => rfl
  | n + 1, p, q => by
      have ih := find?_range_or n (p ∘ Nat.succ) (q ∘ Nat.succ)
      rw [List.range_succ_eq_map]
      simp only [List.find?_cons, List.find?_map]
      cases hp : p 0 <;> cases hq : q 0
      · simp only [Bool.or_false]
        rw [show ((fun i => p i || q i) ∘ Nat.succ) = fun i => (p ∘ Nat.succ) i || (q ∘ Nat.succ) i from rfl, ih,
          optMin_map_succ]
      · cases (List.find? (p ∘ Nat.succ) (List.range n)) <;> simp [optMin]
      · cases (List.find? (q ∘ Nat.succ) (List.range n)) <;> simp [optMin]
      · simp [optMin]

/-- **The first of a pair of numbers `i, 2n + i` with a property, read through a map giving both one value**, is the
first of the two searches over `[0, n)` and `[2n, 3n)`. -/
theorem find?_pairs_optMin {α : Type} (n : ℕ) (q : ℕ → Bool) (g : ℕ → α) (hg : ∀ i < n, g (2 * n + i) = g i) :
    (((List.range n).flatMap fun i => [i, 2 * n + i]).find? q).map g =
      (optMin ((List.range' 0 n).find? q) (((List.range' (2 * n) n).find? q).map (· - 2 * n))).map g := by
  rw [SymPlGH.Record.Direct.find?_pairs_map n q g g (fun i => q i || q (2 * n + i)) (fun _ _ => rfl) hg
    (fun _ _ => rfl) (List.range n) (fun i hi => List.mem_range.mp hi)]
  congr 1
  rw [find?_range_or, ← List.range_eq_range', List.range'_eq_map_range, List.find?_map, Option.map_map]
  congr 1
  have e : ((fun c => c - 2 * n) ∘ fun i => 2 * n + i) = id := by
    funext i
    simp
  rw [e, Option.map_id]
  rfl

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {r : SymPlGH.Record.Direct.Expr}

/-! ## The ends of the target -/

variable (ws) in
/-- **The blocks of the numbers of the ends of the target** with the kind of their missing partner: a word of the
target read forward gives the second ends of its letters, forward; a word read reversed the first ends of its letters,
backward. -/
def tgtCoordBlocks (r : SymPlGH.Record.Direct.Expr) : List (ℕ × ℕ × Bool) :=
  (CutGraph.tgtBlocks r).map fun wb => if wb.2
    then (retBefore ws (fun _ => false) r wb.1 0, (ws.word wb.1).length, false)
    else ((positions ws r).length + retBefore ws (fun _ => false) r wb.1 0, (ws.word wb.1).length, true)

/-- The target blocks lie at addresses of the recipe. -/
theorem tgtBlocks_addresses : ∀ (r : SymPlGH.Record.Direct.Expr), ∀ wb ∈ CutGraph.tgtBlocks r, wb.1 ∈ r.addresses
  | .coupon _ _ t, wb, h => by simp [CutGraph.tgtBlocks] at h; subst h; simp [addresses]
  | .identity w, wb, h => by simp [CutGraph.tgtBlocks] at h; subst h; simp [addresses]
  | .cup w, wb, h => by
      simp only [CutGraph.tgtBlocks, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [addresses]
  | .cap _, wb, h => by simp [CutGraph.tgtBlocks] at h
  | .comp f g, wb, h => List.mem_append_right _ (tgtBlocks_addresses g wb h)
  | .tensor f g, wb, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (tgtBlocks_addresses f wb h)
      · exact List.mem_append_right _ (tgtBlocks_addresses g wb h)

/-- With no letter on the rails the letters before a place are those before its word and the earlier letters of the
word. -/
theorem retBefore_noRail (w j : ℕ) (hj : j ≤ (ws.word w).length) :
    retBefore ws (fun _ => false) r w j = retBefore ws (fun _ => false) r w 0 + j := by
  unfold retBefore
  simp [List.countP_true, List.length_take, Nat.min_eq_left hj]

/-- The state coordinate of a letter without rails, in closed form. -/
theorem stateCoord_noRail_letter {w j : ℕ} (hw : w ∈ r.addresses)
    (hj : j < (ws.word w).length) (b u : Bool) :
    stateCoord ws (fun _ => false) r (((w, j), b), u) = (if u then 2 * (positions ws r).length else 0) +
      ((if b then (positions ws r).length else 0) + (retBefore ws (fun _ => false) r w 0 + j)) := by
  unfold stateCoord endCoord
  rw [idxOf_retained hw hj rfl, retBefore_noRail w j hj.le, retained_noRail]

/-- **The numbers of the ends of the target are the numbers of the blocks of the target.** -/
theorem blockCoords_tgtCoordBlocks : blockCoords (tgtCoordBlocks ws r) = tgtEndCoords ws r := by
  unfold blockCoords tgtCoordBlocks tgtEndCoords tgtEnds
  rw [CutGraph.tgtPos_eq_blocks, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun wb hwb => ?_
  have hw := tgtBlocks_addresses r wb hwb
  obtain ⟨w, rev⟩ := wb
  simp only at hw
  cases rev
  · show List.range' ((positions ws r).length + retBefore ws (fun _ => false) r w 0) (ws.word w).length =
      (((posWord ws w).map fun x => (x, false)).map fun xb => (xb.1, !xb.2)).map
        fun e => stateCoord ws (fun _ => false) r (e, false)
    refine List.ext_getElem (by simp [posWord]) fun i h1 h2 => ?_
    simp only [List.length_range'] at h1
    simp only [List.getElem_range', List.getElem_map, posWord, List.getElem_range, Bool.not_false]
    rw [stateCoord_noRail_letter hw h1]
    simp
    try omega
  · show (List.range' (retBefore ws (fun _ => false) r w 0) (ws.word w).length).reverse =
      ((((posWord ws w).map fun x => (x, true)).reverse).map fun xb => (xb.1, !xb.2)).map
        fun e => stateCoord ws (fun _ => false) r (e, false)
    refine List.ext_getElem (by simp [posWord]) fun i h1 h2 => ?_
    simp only [List.length_reverse, List.length_range'] at h1
    rw [List.getElem_reverse]
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range', posWord, List.getElem_range,
      List.length_map, List.length_range, Bool.not_true]
    rw [stateCoord_noRail_letter hw (by omega)]
    simp

/-! ## The first letter of a strand by two searches -/

variable (TP : TablePieces listOne tsrc)

open Classical in
/-- **The first letter of a strand by two searches**: over the states of the first ends of the letters followed to
their partners of each kind. -/
theorem strandRep_eq_blocks (hr : r.CircleTyped ws listOne tsrc) {x : ℕ × ℕ} (hx : x ∈ positions ws r) :
    ((optMin ((strandMarks ws TP r x).firstHit (List.range' 0 (positions ws r).length))
        (((strandMarks ws TP r x).firstHit (List.range' (2 * (positions ws r).length) (positions ws r).length)).map
          (· - 2 * (positions ws r).length))).map (retainedAt ws (fun _ => false) r)).getD x =
      strandRep listOne tsrc ws r x := by
  rw [← strandRep_eq_find TP hr hx]
  have hg : ∀ i < (positions ws r).length, retainedAt ws (fun _ => false) r (2 * (positions ws r).length + i) =
      retainedAt ws (fun _ => false) r i := by
    intro i hi
    unfold retainedAt
    rw [retained_noRail]
    have h1 : ¬ (2 * (positions ws r).length + i < 2 * (positions ws r).length) := by omega
    have h2 : i < 2 * (positions ws r).length := by omega
    rw [ite_eq_right h1, ite_eq_left h2, Nat.add_sub_cancel_left]
  have h := find?_pairs_optMin (positions ws r).length
    (fun c => decide (c < (strandMarks ws TP r x).size ∧ (strandMarks ws TP r x).Marked c))
    (retainedAt ws (fun _ => false) r) hg
  unfold System.firstHit firstEndCoords
  rw [h]

/-- **The first place of the target on a strand by one search** over the blocks of the ends of the target. -/
theorem portIndex_eq_blocks (hr : r.CircleTyped ws listOne tsrc) {x : ℕ × ℕ} (hx : x ∈ positions ws r) :
    ((strandMarks ws TP r x).firstHit (blockCoords (tgtCoordBlocks ws r))).map (blockIdx (tgtCoordBlocks ws r)) =
      portIndex listOne tsrc ws r x := by
  have e : blockIdx (tgtCoordBlocks ws r) = (tgtEndCoords ws r).idxOf := by
    funext c
    rw [blockIdx_eq, blockCoords_tgtCoordBlocks]
  rw [e, blockCoords_tgtCoordBlocks]
  exact portIndex_eq_find TP hr hx

end Expr

end SymPlGH.Record.Direct
