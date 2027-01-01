module

public import SymPlGH.Algorithm.Bands.RunFold

/-!
# Closed forms of the operations of a run step

Section 14 (the interval calculation). The operations of a run step in forms
read off indices, prefixes and suffixes of the lines (`startOn_eq_sum`, `insertAfter_eq_take`, `insertBefore_eq_take`,
`replaceFirst_eq_take`, `getLast?_eq_getD`), the trailing part taken by a winner as a fold over the reversed line
(`trailAux_eq_foldl`), and the records of the partial turns indexed by their positions (`consecMoves_eq_mapIdx`,
`negMovesI_eq_mapIdx`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable (len : ℕ → ℕ)

/-- The start position of a band on a line is the sum of the lengths of the bands before it. -/
theorem startOn_eq_sum : ∀ (l : List ℕ) (i : ℕ), startOn len l i = ((l.take (l.idxOf i)).map len).sum
  | [], _ => rfl
  | j :: l, i => by
      rw [startOn, List.idxOf_cons]
      by_cases h : j = i
      · subst h
        simp
      · have hb : (j == i) = false := by simpa using h
        rw [ite_eq_right h, hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.take_succ_cons, List.map_cons, List.sum_cons, startOn_eq_sum l i]

/-- Inserting `b` after `a` in `l` puts `b` just after position `l.idxOf a` when `a ∈ l`, and
    leaves `l` unchanged otherwise. -/
theorem insertAfter_eq_take (a b : ℕ) : ∀ l : List ℕ,
    insertAfter a b l = if a ∈ l then l.take (l.idxOf a + 1) ++ b :: l.drop (l.idxOf a + 1) else l
  | [] => rfl
  | x :: xs => by
      rw [insertAfter]
      by_cases h : x = a
      · subst h
        simp
      · have hb : (x == a) = false := by simpa using h
        rw [ite_eq_right h, insertAfter_eq_take a b xs, List.idxOf_cons, hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hm : a ∈ xs
        · simp [hm, List.mem_cons, Ne.symm h]
        · have : ¬ a ∈ x :: xs := by simp [hm, Ne.symm h]
          rw [ite_eq_right hm, ite_eq_right this]

/-- Inserting `b` before `a` in `l` puts `b` at position `l.idxOf a` when `a ∈ l`, and leaves `l`
    unchanged otherwise. -/
theorem insertBefore_eq_take (a b : ℕ) : ∀ l : List ℕ,
    insertBefore a b l = if a ∈ l then l.take (l.idxOf a) ++ b :: l.drop (l.idxOf a) else l
  | [] => rfl
  | x :: xs => by
      rw [insertBefore]
      by_cases h : x = a
      · subst h
        simp
      · have hb : (x == a) = false := by simpa using h
        rw [ite_eq_right h, insertBefore_eq_take a b xs, List.idxOf_cons, hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hm : a ∈ xs
        · simp [hm, List.mem_cons, Ne.symm h]
        · have : ¬ a ∈ x :: xs := by simp [hm, Ne.symm h]
          rw [ite_eq_right hm, ite_eq_right this]

/-- Replacing the first occurrence of `a` by `b` replaces the entry at position `l.idxOf a` when `a
    ∈ l`, and leaves `l` unchanged otherwise. -/
theorem replaceFirst_eq_take (a b : ℕ) : ∀ l : List ℕ,
    replaceFirst a b l = if a ∈ l then l.take (l.idxOf a) ++ b :: l.drop (l.idxOf a + 1) else l
  | [] => rfl
  | x :: xs => by
      rw [replaceFirst]
      by_cases h : x = a
      · subst h
        simp
      · have hb : (x == a) = false := by simpa using h
        rw [ite_eq_right h, replaceFirst_eq_take a b xs, List.idxOf_cons, hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hm : a ∈ xs
        · simp [hm, List.mem_cons, Ne.symm h]
        · have : ¬ a ∈ x :: xs := by simp [hm, Ne.symm h]
          rw [ite_eq_right hm, ite_eq_right this]

/-- The last element of a list is `none` for the empty list and otherwise the entry at index
    `l.length - 1`. -/
theorem getLast?_eq_getD (l : List ℕ) :
    l.getLast? = if l.length = 0 then none else some (l.getD (l.length - 1) 0) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, x, rfl⟩
  · rfl
  · simp [List.getD_eq_getElem?_getD]

/-- One band of the trailing part: taken while its length is below the remaining length. -/
def trailStep (st : ℕ × List ℕ × Bool) (x : ℕ) : ℕ × List ℕ × Bool :=
  if st.2.2 && decide (len x < st.1) then (st.1 - len x, st.2.1 ++ [x], true) else (st.1, st.2.1, false)

/-- Once the trail split has stopped, further trail steps leave the state unchanged. -/
theorem foldl_trailStep_stop : ∀ (R : List ℕ) (L : ℕ) (T : List ℕ),
    R.foldl (trailStep len) (L, T, false) = (L, T, false)
  | [], _, _ => rfl
  | x :: R, L, T => by
      rw [List.foldl_cons]
      have e : trailStep len (L, T, false) x = (L, T, false) := by simp [trailStep]
      rw [e]
      exact foldl_trailStep_stop R L T

/-- Folding the trail step over a list appends its trail to the accumulator. -/
theorem foldl_trailStep : ∀ (R : List ℕ) (L : ℕ) (T : List ℕ),
    (R.foldl (trailStep len) (L, T, true)).2.1 = T ++ trailAux len L R
  | [], _, _ => by simp [trailAux]
  | x :: R, L, T => by
      rw [List.foldl_cons, trailAux]
      by_cases hx : len x < L
      · have e : trailStep len (L, T, true) x = (L - len x, T ++ [x], true) := by simp [trailStep, hx]
        rw [e, foldl_trailStep R, ite_eq_left hx, List.append_assoc, List.singleton_append]
      · have e : trailStep len (L, T, true) x = (L, T, false) := by simp [trailStep, hx]
        rw [e, foldl_trailStep_stop, ite_eq_right hx, List.append_nil]

/-- **The trailing part taken by a winner as a fold.** -/
theorem trailAux_eq_foldl (L : ℕ) (R : List ℕ) : trailAux len L R = (R.foldl (trailStep len) (L, [], true)).2.1 := by
  rw [foldl_trailStep, List.nil_append]

/-- The trail split of `C` is computed by folding the trail step over the reversed line: the
    trailing part is the reverse of the collected trail, and the front part is `C` without that
    many final entries. -/
theorem trailSplit_eq (L : ℕ) (C : List ℕ) :
    trailSplit len L C =
      ((C.reverse.drop (C.reverse.foldl (trailStep len) (L, [], true)).2.1.length).reverse,
        (C.reverse.foldl (trailStep len) (L, [], true)).2.1.reverse) := by
  unfold trailSplit
  rw [trailAux_eq_foldl]

variable {B : Type}

/-- **The moves of a partial image turn, indexed by their positions.** -/
theorem consecMoves_eq_mapIdx (T : System Bool) : ∀ (D : List ℕ) (st : ℕ),
    consecMoves T st D = D.mapIdx fun t d => MRecord.move (T.lenOf d) (st + ((D.take t).map T.lenOf).sum) false
  | [], _ => rfl
  | d :: D, st => by
      rw [consecMoves, consecMoves_eq_mapIdx T D, List.mapIdx_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.map_cons,
        List.sum_cons, Nat.add_assoc]

/-- **The moves of a reversing image run, indexed by their positions.** -/
theorem negMovesI_eq_mapIdx (T : System Bool) (s0 : ℕ) : ∀ U : List ℕ,
    negMovesI T s0 U = U.mapIdx fun t u => MRecord.move (T.lenOf u) (s0 + ((U.drop (t + 1)).map T.lenOf).sum) true
  | [] => rfl
  | u :: U => by
      rw [negMovesI, negMovesI_eq_mapIdx T s0 U, List.mapIdx_cons]
      simp only [List.drop_succ_cons, List.drop_zero, Nat.zero_add]

/-! ## The bands of a turn -/

/-- **The bands of a turn**: the winner `a` set to `(L, ρa, its mark)`, the bands with `B` flipped by `flip` and marked
when the winner is, the others kept. -/
def turnBands (T : System Bool) (a L : ℕ) (ρa flip : Bool) (B : ℕ → Bool) : List (Band Bool) :=
  T.bands.mapIdx fun i bnd => if i = a then (L, ρa, T.markOf a) else
    if B i then (bnd.1, bnd.2.1 ^^ flip, bnd.2.2 || T.markOf a) else bnd

/-- A turn of the marked system has bands `turnBands T a L false false B`, the old source line and
    image line `img`. -/
theorem turnSys_eq (T : System Bool) (a L : ℕ) (B : ℕ → Bool) (img : List ℕ) :
    turnSys T a L B img = (turnBands T a L false false B, T.src, img) := by
  simp only [turnSys, turnBands, Bool.xor_false]

/-- A reversing turn of the marked system has bands `turnBands T a L true true B`, the old source
    line and image line `img`. -/
theorem turnSysN_eq (T : System Bool) (a L : ℕ) (B : ℕ → Bool) (img : List ℕ) :
    turnSysN T a L B img = (turnBands T a L true true B, T.src, img) := by
  simp only [turnSysN, turnBands, Bool.xor_true]

/-- An inverse turn of the marked system has bands `turnBands T b L false false B`, source line
    `src` and the old image line. -/
theorem turnSysI_eq (T : System Bool) (b L : ℕ) (B : ℕ → Bool) (src : List ℕ) :
    turnSysI T b L B src = (turnBands T b L false false B, src, T.img) := by
  simp only [turnSysI, turnBands, Bool.xor_false, Bool.or_comm]

/-- A reversing inverse turn of the marked system has bands `turnBands T b L true true B`, source
    line `src` and the old image line. -/
theorem turnSysNI_eq (T : System Bool) (b L : ℕ) (B : ℕ → Bool) (src : List ℕ) :
    turnSysNI T b L B src = (turnBands T b L true true B, src, T.img) := by
  simp only [turnSysNI, turnBands, Bool.xor_true, Bool.or_comm]

end SymPlGH.Algorithm.Bands
