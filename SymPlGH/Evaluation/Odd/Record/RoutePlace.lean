module

public import SymPlGH.Evaluation.Odd.Record.RouteTransfer
public import SymPlGH.Evaluation.Odd.Phase.CheckEntriesNat

/-!
# The exchanges and the words of the routing of a canonical placement

Lemma 15.24 (the stable placement of the exponent products; an adjacent exchange
rebrackets with the two adjacent positions as siblings, and at most `O(N²)` exchanges suffice for each sorting or
repositioning).

The exchanges of the routing map of a placement (`routePos`) depend only on its list of source positions. For distinct
source positions, the letter of the target position `i` sits, once the letters of the earlier target positions are
carried to the front, at the position `relPos ord i` of the remaining word: its source position less the number of
earlier source positions below it. The exchanges at `i + relPos ord i - 1, …, i` carry it to the position `i`
(`routeJs`, `routePos_eq_routeJs`). The words along a list of exchanges are the words after its prefixes
(`routeWords`); exchanges permute the letters (`swapsWord_perm`) and commute with renaming them (`map_swapsWord`).

For a member of the canonical family, the agreement of the class counts, the exchanges of its routing and the words
along them are computed from lists of naturals over the fixed tables of the generators (`placeData`, `placeData_spec`,
through `CheckTables.countsOk` and `CheckTables.ordNat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CombExt

variable {α β : Type}

/-! ## Exchanges -/

/-- The moved positions of `q` are `q - 1, …, 0`. -/
theorem mlPos_eq_reverse : ∀ q : ℕ, mlPos q = (List.range q).reverse
  | 0 => rfl
  | q + 1 => by
    rw [mlPos, mlPos_eq_reverse q, List.range_succ_eq_map, List.reverse_cons, List.map_reverse]

/-- Swapping at a position permutes the word. -/
theorem swapAt_perm : ∀ (w : List α) (j : ℕ), (swapAt w j).Perm w
  | [], 0 => List.Perm.refl _
  | [_], 0 => List.Perm.refl _
  | _ :: _ :: _, 0 => List.Perm.swap _ _ _
  | [], _ + 1 => List.Perm.refl _
  | _ :: w, j + 1 => (swapAt_perm w j).cons _

/-- A sequence of swaps permutes the word. -/
theorem swapsWord_perm : ∀ (w : List α) (js : List ℕ), (swapsWord w js).Perm w
  | _, [] => List.Perm.refl _
  | w, j :: js => (swapsWord_perm (swapAt w j) js).trans (swapAt_perm w j)

/-- Swapping commutes with mapping. -/
theorem map_swapAt (f : α → β) : ∀ (w : List α) (j : ℕ), (swapAt w j).map f = swapAt (w.map f) j
  | [], 0 => rfl
  | [_], 0 => rfl
  | _ :: _ :: _, 0 => rfl
  | [], _ + 1 => rfl
  | b :: w, j + 1 => by
    show f b :: (swapAt w j).map f = f b :: swapAt (w.map f) j
    rw [map_swapAt f w j]

/-- A sequence of swaps commutes with mapping. -/
theorem map_swapsWord (f : α → β) : ∀ (w : List α) (js : List ℕ),
    (swapsWord w js).map f = swapsWord (w.map f) js
  | _, [] => rfl
  | w, j :: js => by
    show (swapsWord (swapAt w j) js).map f = swapsWord (swapAt (w.map f) j) js
    rw [map_swapsWord f (swapAt w j) js, map_swapAt]

/-- A sequence of swaps is the left fold of single swaps. -/
theorem swapsWord_eq_foldl : ∀ (w : List α) (js : List ℕ), swapsWord w js = js.foldl swapAt w
  | _, [] => rfl
  | w, j :: js => swapsWord_eq_foldl (swapAt w j) js

/-- **The exchange at the positions `j, j + 1` by cutting the word** (the word itself if `j + 1` is not a
position). -/
theorem swapAt_eq (d₀ : α) : ∀ (w : List α) (j : ℕ), swapAt w j =
    if j + 1 < w.length then w.take j ++ w.getD (j + 1) d₀ :: w.getD j d₀ :: w.drop (j + 2) else w
  | [], 0 => by simp [swapAt]
  | [_], 0 => by simp [swapAt]
  | _ :: _ :: _, 0 => by simp [swapAt]
  | [], _ + 1 => by simp [swapAt]
  | b :: w, j + 1 => by
    show b :: swapAt w j = _
    rw [swapAt_eq d₀ w j]
    by_cases h : j + 1 < w.length
    · have h' : j + 1 + 1 < (b :: w).length := by simp only [List.length_cons]; omega
      simp only [h, h', ↓reduceIte, List.take_succ_cons, List.getD_cons_succ, List.drop_succ_cons, List.cons_append]
    · have h' : ¬ (j + 1 + 1 < (b :: w).length) := by simp only [List.length_cons]; omega
      simp only [h, h', ↓reduceIte]

/-- **The words along a list of exchanges**: the word after each prefix of the exchanges. -/
def routeWords (w : List α) (js : List ℕ) : List (List α) :=
  (List.range (js.length + 1)).map fun t => swapsWord w (js.take t)

/-- The route words have one more entry than the swaps. -/
theorem length_routeWords (w : List α) (js : List ℕ) : (routeWords w js).length = js.length + 1 := by
  simp [routeWords]

/-- The `t`-th route word is the word after the first `t` swaps. -/
theorem getD_routeWords (w : List α) (js : List ℕ) {t : ℕ} (ht : t ≤ js.length) :
    (routeWords w js).getD t [] = swapsWord w (js.take t) := by
  rw [routeWords, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega),
    List.getElem_map, List.getElem_range]

/-! ## The exchanges from the source positions -/

/-- The number of earlier source positions below the source position of the target position `i`. -/
def lowerBefore (ord : List ℕ) (i : ℕ) : ℕ :=
  ((List.range i).filter fun k => decide (ord.getD k 0 < ord.getD i 0)).length

/-- **The position of the letter of the target position `i`** in the word left after the letters of the earlier
target positions are carried to the front. -/
def relPos (ord : List ℕ) (i : ℕ) : ℕ := ord.getD i 0 - lowerBefore ord i

/-- **The exchanges of a routing from its source positions**: for each target position `i` in order, the exchanges at
`i + relPos ord i - 1, …, i`. -/
def routeJs (ord : List ℕ) : List ℕ :=
  (List.range ord.length).flatMap fun i => (mlPos (relPos ord i)).map (· + i)

/-- The source position `r` in the word left after the position `q` is removed. -/
def dropAdj (q r : ℕ) : ℕ := if r < q then r else r - 1

/-- The adjusted index of zero is zero. -/
theorem dropAdj_zero (q : ℕ) : dropAdj q 0 = 0 := by
  unfold dropAdj
  split_ifs <;> rfl

/-- The adjusted index of `r ≠ q` is `r` minus one when `r` is above `q`. -/
theorem dropAdj_eq {q r : ℕ} (h : r ≠ q) : dropAdj q r = r - if q < r then 1 else 0 := by
  unfold dropAdj
  split_ifs <;> omega

/-- The adjusted index preserves the order of positions different from `q`. -/
theorem dropAdj_lt_iff {q a b : ℕ} (ha : a ≠ q) (hb : b ≠ q) : dropAdj q a < dropAdj q b ↔ a < b := by
  unfold dropAdj
  split_ifs <;> omega

/-- The adjusted index is injective on positions different from `q`. -/
theorem dropAdj_inj {q a b : ℕ} (ha : a ≠ q) (hb : b ≠ q) (h : dropAdj q a = dropAdj q b) : a = b := by
  unfold dropAdj at h
  split_ifs at h <;> omega

/-- Reading the adjusted order is adjusting the read entry. -/
theorem getD_map_dropAdj (q : ℕ) (ord : List ℕ) (k : ℕ) :
    (ord.map (dropAdj q)).getD k 0 = dropAdj q (ord.getD k 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ord[k]? with
  | none => exact (dropAdj_zero q).symm
  | some x => rfl

/-- The relative position of a later entry in `q :: ord` is its relative position in the adjusted
order. -/
theorem relPos_cons (q : ℕ) (ord : List ℕ) (hq : q ∉ ord) {i : ℕ} (hi : i < ord.length) :
    relPos (q :: ord) (i + 1) = relPos (ord.map (dropAdj q)) i := by
  have hne : ∀ k < ord.length, ord.getD k 0 ≠ q := fun k hk h => by
    rw [List.getD_eq_getElem _ _ hk] at h
    exact hq (h ▸ List.getElem_mem hk)
  have hfil : ((List.range i).filter fun k =>
      decide ((ord.map (dropAdj q)).getD k 0 < (ord.map (dropAdj q)).getD i 0)) =
      (List.range i).filter fun k => decide (ord.getD k 0 < ord.getD i 0) := by
    refine List.filter_congr fun k hk => ?_
    have hk' : k < ord.length := by
      have := List.mem_range.mp hk
      omega
    simp only [getD_map_dropAdj, dropAdj_lt_iff (hne k hk') (hne i hi)]
  unfold relPos lowerBefore
  rw [hfil, getD_map_dropAdj, dropAdj_eq (hne i hi), List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Function.comp_def]
  by_cases h : q < ord.getD i 0
  · simp only [h, decide_true, ↓reduceIte, List.length_cons, List.length_map]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_map]
    omega

/-- The route swaps of `q :: ord` move `q` to the front, then route the adjusted order shifted by
one. -/
theorem routeJs_cons (q : ℕ) (ord : List ℕ) (hq : q ∉ ord) :
    routeJs (q :: ord) = mlPos q ++ (routeJs (ord.map (dropAdj q))).map (· + 1) := by
  have h0 : relPos (q :: ord) 0 = q := by simp [relPos, lowerBefore]
  simp only [routeJs]
  rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, h0, List.length_map,
    List.map_flatMap]
  congr 1
  · simp
  · refine List.flatMap_congr fun i hi => ?_
    rw [relPos_cons q ord hq (List.mem_range.mp hi), List.map_map]
    congr 1

/-- The relative position of an entry is at most the entry. -/
theorem relPos_le (ord : List ℕ) (i : ℕ) : relPos ord i ≤ ord.getD i 0 := Nat.sub_le _ _

/-- The exchanges of a routing as the program computes them, the ranges cut at the number of target positions. -/
def routeJsB (ord : List ℕ) : List ℕ :=
  (List.range ord.length).flatMap fun i => ((List.range (min (relPos ord i) ord.length)).map (· + i)).reverse

/-- For an order of positions below its length, the bounded route swaps are the route swaps. -/
theorem routeJsB_eq (ord : List ℕ) (h : ∀ x ∈ ord, x < ord.length) : routeJsB ord = routeJs ord := by
  simp only [routeJsB, routeJs]
  refine List.flatMap_congr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  have hlt : relPos ord i < ord.length := by
    refine lt_of_le_of_lt (relPos_le ord i) ?_
    rw [List.getD_eq_getElem _ _ hi']
    exact h _ (List.getElem_mem hi')
  rw [Nat.min_eq_left hlt.le, mlPos_eq_reverse, List.map_reverse]

end CombExt

namespace VerShared

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws}

/-- **The exchanges of a routing map depend only on its source positions** (Section 15): for distinct source positions,
one for each target position, they are `CombExt.routeJs`. -/
theorem routePos_eq_routeJs : ∀ (W U : List (Fin V.pieces)) (ord : List ℕ), ord.Nodup → ord.length = U.length →
    routePos (V := V) W U ord = CombExt.routeJs ord
  | W, [], ord, _, hl => by
    have : ord = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    rfl
  | _, _ :: _, [], _, hl => by simp at hl
  | W, _ :: U, q :: ord, hnd, hl => by
    have hq : q ∉ ord := (List.nodup_cons.mp hnd).1
    have hnd' : (ord.map (CombExt.dropAdj q)).Nodup := by
      refine List.Nodup.map_on (fun a ha b hb h => ?_) (List.nodup_cons.mp hnd).2
      exact CombExt.dropAdj_inj (fun e : a = q => hq (e ▸ ha)) (fun e : b = q => hq (e ▸ hb)) h
    have hl' : (ord.map (CombExt.dropAdj q)).length = U.length := by
      simp only [List.length_map]
      simp only [List.length_cons] at hl
      omega
    have ih := routePos_eq_routeJs (W.take q ++ W.drop (q + 1)) U (ord.map (CombExt.dropAdj q)) hnd' hl'
    rw [CombExt.routeJs_cons q ord hq, ← ih]
    rfl

end VerShared

/-! ## The placement data of a member -/

namespace CheckTables

variable {K : Type} (T : CheckTables K)

/-- **The placement data of a member of the canonical family**: whether the class counts agree, the exchanges of
its routing and the words of pairs (piece, class code) along them, from the exponent list, the word of pieces and its
class codes, over the fixed tables of the generators and the class codes `sw` of the transposition variant. -/
def placeData (sw ks cl : List ℕ) : Bool × (List ℕ × List (List (ℕ × ℕ))) :=
  (T.countsOk cl ks, (CombExt.routeJsB (T.ordNat sw cl ks),
    CombExt.routeWords ((T.wordW ks).zip (T.colW ks)) (CombExt.routeJsB (T.ordNat sw cl ks))))

end CheckTables

section Spec

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} (Rz : PhaseRealization V P)
  {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
  (gens : List (V.ColouredGen C letterOf)) (code : C → ℕ) (hcode : Function.Injective code)

open VerificationData (canonicalPlacement expWord expColours)
open VerShared (routePos)

end Spec

end SymPlGH.Evaluation.Odd.Record
