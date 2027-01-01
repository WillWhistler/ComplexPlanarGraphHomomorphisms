module

public import SymPlGH.Algorithm.Bands.Turns

/-!
# Runs of a reversing winner

Section 14, the binary lengths of the interval calculation: a negative win removes one name from the
suffix each time. While the last source band `a`, reversing order, is longer than the last image band, each step moves
that band just before `a`, reverses it and marks it when `a` is, and shortens `a` by it; the moved bands leave the part
of the image line after `a` (`msteps_negturn`). The same holds on the other line, where the records read slices ending
at the start of the winner's source (`msteps_negturnI`, `negMovesI`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Source runs of a reversing winner -/

/-- **The system during a source run of the reversing band `a`**: `a` of length `L`, the bands of `B` reversed and
marked when `a` is, the image line `img`. -/
def turnSysN (T : System Bool) (a L : ℕ) (B : ℕ → Bool) (img : List ℕ) : System Bool :=
  (T.bands.mapIdx fun i bnd =>
    if i = a then (L, true, T.markOf a) else if B i then (bnd.1, !bnd.2.1, bnd.2.2 || T.markOf a) else bnd, T.src, img)

section TurnSysN

variable {T : System Bool} {a L : ℕ} {B : ℕ → Bool} {img : List ℕ}

/-- A reversing turn keeps the number of bands. -/
theorem length_turnSysN : (turnSysN T a L B img).bands.length = T.bands.length := by
  unfold turnSysN
  simp [System.bands]

set_option backward.proofsInPublic true in
/-- The bands of the negative turn of the system. -/
theorem getElem_turnSysN {i : ℕ} (hi : i < T.bands.length) :
    (turnSysN T a L B img).bands[i]'(by rw [length_turnSysN]; exact hi) =
      if i = a then (L, true, T.markOf a) else if B i then (T.lenOf i, !T.revOf i, T.markOf i || T.markOf a)
      else (T.lenOf i, T.revOf i, T.markOf i) := by
  unfold turnSysN
  simp only [System.bands, List.getElem_mapIdx]
  rw [getElem_band T hi]

/-- A reversing turn of band `a` sets its length to `L` and keeps the other band lengths. -/
theorem lenOf_turnSysN (ha : a < T.bands.length) (i : ℕ) :
    (turnSysN T a L B img).lenOf i = if i = a then L else T.lenOf i := by
  by_cases hi : i < T.bands.length
  · rw [lenOf_eq_getElem _ (by rw [length_turnSysN]; exact hi), getElem_turnSysN hi]
    split_ifs <;> rfl
  · have hia : i ≠ a := fun h => hi (h ▸ ha)
    rw [ite_eq_right hia]
    unfold System.lenOf
    rw [List.getElem?_eq_none (by rw [length_turnSysN]; omega), List.getElem?_eq_none (by omega)]

/-- The reversal flags after the negative turn: band `a` becomes reversed, the bands selected by
    `B` have their flag flipped, and the others keep it. -/
theorem revOf_turnSysN {i : ℕ} (hi : i < T.bands.length) :
    (turnSysN T a L B img).revOf i = if i = a then true else if B i then !T.revOf i else T.revOf i := by
  rw [revOf_eq_getElem _ (by rw [length_turnSysN]; exact hi), getElem_turnSysN hi]
  split_ifs <;> rfl

/-- The negative turn keeps the mark of band `a`, adds the mark of `a` to each other band `i` with
    `B i`, and keeps the rest. -/
theorem markOf_turnSysN {i : ℕ} (hi : i < T.bands.length) :
    (turnSysN T a L B img).markOf i =
      if i = a then T.markOf a else if B i then (T.markOf i || T.markOf a) else T.markOf i := by
  rw [markOf_eq_getElem _ (by rw [length_turnSysN]; exact hi), getElem_turnSysN hi]
  split_ifs <;> rfl

end TurnSysN

/-- A reversing turn of band `a` by its full length with the trivial data leaves the system
    unchanged. -/
theorem turnSysN_self {T : System Bool} {a : ℕ} (hra : T.revOf a = true) :
    turnSysN T a (T.lenOf a) (fun _ => false) T.img = T := by
  refine Prod.ext ?_ rfl
  refine List.ext_getElem length_turnSysN fun i h1 h2 => ?_
  rw [getElem_turnSysN h2, getElem_band T h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hi
  · subst hi
    rw [hra]
  · rfl

/-- For a well-formed system whose last source band is `a`, the negative turn keeps the source
    start of every other source band. -/
theorem srcStart_turnSysN {T : System Bool} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) {L : ℕ}
    {B : ℕ → Bool} {img : List ℕ} {c : ℕ} (hc : c ∈ T.src) (hca : c ≠ a) :
    (turnSysN T a L B img).srcStart c = T.srcStart c := by
  have hal : a < T.bands.length := System.lt_length_of_lenOf_pos T (hT.pos a (List.mem_of_getLast? ha))
  have e := eq_dropLast_append ha
  have hnd := hT.nodup
  rw [e] at hnd
  have haL : a ∉ T.src.dropLast := fun hm => (List.nodup_append.mp hnd).2.2 a hm a (List.mem_singleton_self a) rfl
  have hc_l : c ∈ T.src.dropLast := by
    rw [e] at hc
    rcases List.mem_append.mp hc with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hca
  unfold System.srcStart
  rw [show (turnSysN T a L B img).src = T.src from rfl, e, startOn_left _ [a] hc_l, startOn_left _ [a] hc_l]
  refine startOn_congr_all _ (fun j hj => ?_) c
  have hja : j ≠ a := fun h => haL (h ▸ hj)
  rw [lenOf_turnSysN hal, ite_eq_right hja]

/-- **One step of a source run of a reversing winner**: the last image band `c`, shorter than `a`, is moved just
before `a`, reversed and marked when `a` is, and `a` is shortened by it. -/
theorem mstep_negturn {T : System Bool} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) {L : ℕ} {B : ℕ → Bool}
    {P X : List ℕ} {c : ℕ} (hnd : (P ++ a :: (X ++ [c])).Nodup) (hmem : ∀ x, x ∈ P ++ a :: (X ++ [c]) ↔ x ∈ T.src)
    (hBc : B c = false) (hlt : T.lenOf c < L) :
    mstep (turnSysN T a L B (P ++ a :: (X ++ [c]))) =
      some (turnSysN T a (L - T.lenOf c) (fun i => B i || decide (i = c)) (P ++ c :: a :: X), turnRec T c) := by
  have haS : a ∈ T.src := List.mem_of_getLast? ha
  have hal : a < T.bands.length := System.lt_length_of_lenOf_pos T (hT.pos a haS)
  have hcS : c ∈ T.src := (hmem c).mp (by simp)
  have hcl : c < T.bands.length := System.lt_length_of_lenOf_pos T (hT.pos c hcS)
  have hca : c ≠ a := by
    intro h
    subst h
    have := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons] at this
    exact this.1 (by simp)
  have haP : a ∉ P := fun h => (List.nodup_append.mp hnd).2.2 a h a List.mem_cons_self rfl
  have himgL : (P ++ a :: (X ++ [c])).getLast? = some c := by
    rw [show P ++ a :: (X ++ [c]) = (P ++ a :: X) ++ [c] by simp, List.getLast?_concat]
  have hdl : (P ++ a :: (X ++ [c])).dropLast = P ++ a :: X := by
    rw [show P ++ a :: (X ++ [c]) = (P ++ a :: X) ++ [c] by simp, List.dropLast_concat]
  unfold mstep
  rw [show (turnSysN T a L B (P ++ a :: (X ++ [c]))).src = T.src from rfl, ha,
    show (turnSysN T a L B (P ++ a :: (X ++ [c]))).img = P ++ a :: (X ++ [c]) from rfl, himgL]
  simp only
  rw [ite_eq_right hca.symm, lenOf_turnSysN hal, lenOf_turnSysN hal, ite_eq_right hca, ite_eq_left rfl,
    ite_eq_left hlt, revOf_turnSysN hal, ite_eq_left rfl, revOf_turnSysN hcl, ite_eq_right hca, hBc, hdl,
    insertBefore_eq X haP, srcStart_turnSysN hT ha hcS hca, markOf_turnSysN hal, markOf_turnSysN hcl]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_xor, hca, hBc]
  refine congrArg some (Prod.ext (Prod.ext ?_ rfl) rfl)
  refine List.ext_getElem (by simp [length_turnSysN]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by rw [length_turnSysN] at h2; exact h2
  rw [List.getElem_set, List.getElem_set, getElem_turnSysN hi, getElem_turnSysN hi]
  by_cases hic : i = c
  · subst hic
    simp only [↓reduceIte, hca, decide_true, Bool.or_true]
  · by_cases hia : i = a
    · subst hia
      rw [ite_eq_right hca]
      simp only [↓reduceIte]
    · simp only [Ne.symm hic, Ne.symm hia, hia, ↓reduceIte, hic, decide_false, Bool.or_false]

/-- **A source run of a reversing winner**: the bands `U` at the end of the image line are moved, from the last, just
before `a`, each reversed and marked when `a` is. -/
theorem msteps_negturn {T : System Bool} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) :
    ∀ (U P V : List ℕ) (L : ℕ) (B : ℕ → Bool), (∀ u ∈ U, B u = false) → (P ++ a :: (V ++ U)).Nodup →
      (∀ x, x ∈ P ++ a :: (V ++ U) ↔ x ∈ T.src) → (U.map T.lenOf).sum < L →
      MSteps (turnSysN T a L B (P ++ a :: (V ++ U))) (U.map (turnRec T))
        (turnSysN T a (L - (U.map T.lenOf).sum) (fun i => B i || decide (i ∈ U)) (P ++ U.reverse ++ a :: V)) := by
  intro U
  induction U using List.reverseRecOn with
  | nil =>
      intro P V L B _ _ _ _
      simp only [List.append_nil, List.reverse_nil, List.map_nil, List.sum_nil, Nat.sub_zero,
        List.not_mem_nil, decide_false, Bool.or_false]
      exact MSteps.refl _
  | append_singleton U' u ih =>
      intro P V L B hB hnd hmem hsum
      have hsum' : (U'.map T.lenOf).sum + T.lenOf u < L := by simpa using hsum
      have e1 : P ++ a :: (V ++ (U' ++ [u])) = P ++ a :: ((V ++ U') ++ [u]) := by simp
      rw [e1] at hnd
      have hmem1 : ∀ x, x ∈ P ++ a :: ((V ++ U') ++ [u]) ↔ x ∈ T.src := fun x => by rw [← e1]; exact hmem x
      have hstep := mstep_negturn (B := B) hT ha hnd hmem1 (hB u (by simp)) (show T.lenOf u < L by omega)
      have hperm : ((P ++ [u]) ++ a :: (V ++ U')).Perm (P ++ a :: ((V ++ U') ++ [u])) := by
        rw [List.append_assoc]
        refine List.Perm.append_left P ?_
        rw [List.singleton_append]
        exact (List.Perm.swap a u _).trans (List.Perm.cons a (List.perm_append_singleton u (V ++ U')).symm)
      have hnd' := hperm.nodup_iff.mpr hnd
      have hmem' : ∀ x, x ∈ (P ++ [u]) ++ a :: (V ++ U') ↔ x ∈ T.src := fun x => hperm.mem_iff.trans (hmem1 x)
      have huU : u ∉ U' := by
        intro h
        have hnd2 := (List.nodup_append.mp hnd).2.1
        rw [List.nodup_cons, List.nodup_append] at hnd2
        exact hnd2.2.2.2 u (List.mem_append_right V h) u (List.mem_singleton_self u) rfl
      have hB' : ∀ u' ∈ U', (B u' || decide (u' = u)) = false := by
        intro u' hu'
        have hne : u' ≠ u := fun h => huU (h ▸ hu')
        simp [hB u' (List.mem_append_left _ hu'), hne]
      have hrest := ih (P ++ [u]) V (L - T.lenOf u) (fun i => B i || decide (i = u)) hB' hnd' hmem' (by omega)
      rw [e1]
      have e2 : P ++ u :: a :: (V ++ U') = (P ++ [u]) ++ a :: (V ++ U') := by simp
      rw [e2] at hstep
      have hfin : turnSysN T a (L - T.lenOf u - (U'.map T.lenOf).sum)
            (fun i => (B i || decide (i = u)) || decide (i ∈ U')) ((P ++ [u]) ++ U'.reverse ++ a :: V) =
          turnSysN T a (L - ((U' ++ [u]).map T.lenOf).sum) (fun i => B i || decide (i ∈ U' ++ [u]))
            (P ++ (U' ++ [u]).reverse ++ a :: V) := by
        have hfun : (fun i => (B i || decide (i = u)) || decide (i ∈ U')) = fun i => B i || decide (i ∈ U' ++ [u]) := by
          funext i
          by_cases h1 : i = u <;> by_cases h2 : i ∈ U' <;> simp [h1, h2, Bool.or_comm]
        rw [hfun, show L - T.lenOf u - (U'.map T.lenOf).sum = L - ((U' ++ [u]).map T.lenOf).sum by simp; omega]
        simp
      rw [← hfin, List.map_append, List.map_singleton]
      exact MSteps.step _ _ _ _ _ hstep hrest

/-! ## Image runs of a reversing winner -/

/-- **The system during an image run of the reversing band `b`**: `b` of length `L`, the bands of `B` reversed and
marked when `b` is, the source line `src`. -/
def turnSysNI (T : System Bool) (b L : ℕ) (B : ℕ → Bool) (src : List ℕ) : System Bool :=
  (T.bands.mapIdx fun i bnd =>
    if i = b then (L, true, T.markOf b) else if B i then (bnd.1, !bnd.2.1, T.markOf b || bnd.2.2) else bnd, src, T.img)

section TurnSysNI

variable {T : System Bool} {b L : ℕ} {B : ℕ → Bool} {src : List ℕ}

/-- A reversing inverse turn keeps the number of bands. -/
theorem length_turnSysNI : (turnSysNI T b L B src).bands.length = T.bands.length := by
  unfold turnSysNI
  simp [System.bands]

set_option backward.proofsInPublic true in
/-- The bands of the negative image turn of the system. -/
theorem getElem_turnSysNI {i : ℕ} (hi : i < T.bands.length) :
    (turnSysNI T b L B src).bands[i]'(by rw [length_turnSysNI]; exact hi) =
      if i = b then (L, true, T.markOf b) else if B i then (T.lenOf i, !T.revOf i, T.markOf b || T.markOf i)
      else (T.lenOf i, T.revOf i, T.markOf i) := by
  unfold turnSysNI
  simp only [System.bands, List.getElem_mapIdx]
  rw [getElem_band T hi]

/-- A reversing inverse turn of band `b` sets its length to `L` and keeps the other band lengths. -/
theorem lenOf_turnSysNI (hb : b < T.bands.length) (i : ℕ) :
    (turnSysNI T b L B src).lenOf i = if i = b then L else T.lenOf i := by
  by_cases hi : i < T.bands.length
  · rw [lenOf_eq_getElem _ (by rw [length_turnSysNI]; exact hi), getElem_turnSysNI hi]
    split_ifs <;> rfl
  · have hib : i ≠ b := fun h => hi (h ▸ hb)
    rw [ite_eq_right hib]
    unfold System.lenOf
    rw [List.getElem?_eq_none (by rw [length_turnSysNI]; omega), List.getElem?_eq_none (by omega)]

/-- The reversal flags after the negative image turn: band `b` becomes reversed, the bands selected
    by `B` have their flag flipped, and the others keep it. -/
theorem revOf_turnSysNI {i : ℕ} (hi : i < T.bands.length) :
    (turnSysNI T b L B src).revOf i = if i = b then true else if B i then !T.revOf i else T.revOf i := by
  rw [revOf_eq_getElem _ (by rw [length_turnSysNI]; exact hi), getElem_turnSysNI hi]
  split_ifs <;> rfl

/-- The negative image turn keeps the mark of band `b`, adds the mark of `b` to each other band `i`
    with `B i`, and keeps the rest. -/
theorem markOf_turnSysNI {i : ℕ} (hi : i < T.bands.length) :
    (turnSysNI T b L B src).markOf i =
      if i = b then T.markOf b else if B i then (T.markOf b || T.markOf i) else T.markOf i := by
  rw [markOf_eq_getElem _ (by rw [length_turnSysNI]; exact hi), getElem_turnSysNI hi]
  split_ifs <;> rfl

end TurnSysNI

/-- A reversing inverse turn of band `b` by its full length with the trivial data leaves the system
    unchanged. -/
theorem turnSysNI_self {T : System Bool} {b : ℕ} (hrb : T.revOf b = true) :
    turnSysNI T b (T.lenOf b) (fun _ => false) T.src = T := by
  refine Prod.ext ?_ rfl
  refine List.ext_getElem length_turnSysNI fun i h1 h2 => ?_
  rw [getElem_turnSysNI h2, getElem_band T h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hi
  · subst hi
    rw [hrb]
  · rfl

/-- **The moves of an image run of a reversing winner**, newest first: each reads, reversed, the slice starting at the
sum of `s0` and the lengths of the bands after it. -/
def negMovesI (T : System Bool) (s0 : ℕ) : List ℕ → List MRecord
  | [] => []
  | u :: U => .move (T.lenOf u) (s0 + (U.map T.lenOf).sum) true :: negMovesI T s0 U

/-- The negative image moves of `U ++ [u]` from `s0` are those of `U` from `s0 + T.lenOf u`,
    followed by the move of length `T.lenOf u` at `s0` with flag `true`. -/
theorem negMovesI_snoc (T : System Bool) (u : ℕ) : ∀ (U : List ℕ) (s0 : ℕ),
    negMovesI T s0 (U ++ [u]) = negMovesI T (s0 + T.lenOf u) U ++ [.move (T.lenOf u) s0 true]
  | [], s0 => by simp [negMovesI]
  | x :: U, s0 => by
      rw [List.cons_append, negMovesI, negMovesI_snoc T u U s0, negMovesI, List.cons_append]
      have h : s0 + ((U ++ [u]).map T.lenOf).sum = s0 + T.lenOf u + (U.map T.lenOf).sum := by simp; omega
      rw [h]

/-- **One step of an image run of a reversing winner**: the last source band `d`, shorter than `b`, is moved just
before `b`, reversed and marked when `b` is, and `b` is shortened by it; the record reads the slice at the start of the
source of `b`, reversed. -/
theorem mstep_negturnI {T : System Bool} (hT : T.WF) {b : ℕ} (hb : T.img.getLast? = some b) {L : ℕ} {B : ℕ → Bool}
    {P X : List ℕ} {d : ℕ} (hnd : (P ++ b :: (X ++ [d])).Nodup) (hmem : ∀ x, x ∈ P ++ b :: (X ++ [d]) ↔ x ∈ T.src)
    (hBd : B d = false) (hlt : T.lenOf d < L) :
    mstep (turnSysNI T b L B (P ++ b :: (X ++ [d]))) =
      some (turnSysNI T b (L - T.lenOf d) (fun i => B i || decide (i = d)) (P ++ d :: b :: X),
        .move (T.lenOf d) ((P.map T.lenOf).sum) true) := by
  have hbS : b ∈ T.src := hT.mem_img.mp (List.mem_of_getLast? hb)
  have hbl : b < T.bands.length := System.lt_length_of_lenOf_pos T (hT.pos b hbS)
  have hdS : d ∈ T.src := (hmem d).mp (by simp)
  have hdl : d < T.bands.length := System.lt_length_of_lenOf_pos T (hT.pos d hdS)
  have hdb : d ≠ b := by
    intro h
    subst h
    have := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons] at this
    exact this.1 (by simp)
  have hbP : b ∉ P := fun h => (List.nodup_append.mp hnd).2.2 b h b List.mem_cons_self rfl
  have hsrcL : (P ++ b :: (X ++ [d])).getLast? = some d := by
    rw [show P ++ b :: (X ++ [d]) = (P ++ b :: X) ++ [d] by simp, List.getLast?_concat]
  have hdrop : (P ++ b :: (X ++ [d])).dropLast = P ++ b :: X := by
    rw [show P ++ b :: (X ++ [d]) = (P ++ b :: X) ++ [d] by simp, List.dropLast_concat]
  have hst : (turnSysNI T b L B (P ++ b :: (X ++ [d]))).srcStart b = (P.map T.lenOf).sum := by
    unfold System.srcStart
    rw [show (turnSysNI T b L B (P ++ b :: (X ++ [d]))).src = P ++ b :: (X ++ [d]) from rfl, startOn_mid _ _ hbP]
    refine sum_map_congr _ fun j hj => ?_
    have hjb : j ≠ b := fun h => hbP (h ▸ hj)
    rw [lenOf_turnSysNI hbl, ite_eq_right hjb]
  unfold mstep
  rw [show (turnSysNI T b L B (P ++ b :: (X ++ [d]))).src = P ++ b :: (X ++ [d]) from rfl, hsrcL,
    show (turnSysNI T b L B (P ++ b :: (X ++ [d]))).img = T.img from rfl, hb]
  simp only
  rw [ite_eq_right hdb, lenOf_turnSysNI hbl, lenOf_turnSysNI hbl, ite_eq_right hdb, ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_left hlt, revOf_turnSysNI hbl, ite_eq_left rfl, revOf_turnSysNI hdl,
    ite_eq_right hdb, hBd, hdrop, insertBefore_eq X hbP, hst, markOf_turnSysNI hbl, markOf_turnSysNI hdl]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_true, hdb, hBd, Nat.add_zero]
  refine congrArg some (Prod.ext (Prod.ext ?_ rfl) rfl)
  refine List.ext_getElem (by simp [length_turnSysNI]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by rw [length_turnSysNI] at h2; exact h2
  rw [List.getElem_set, List.getElem_set, getElem_turnSysNI hi, getElem_turnSysNI hi]
  by_cases hid : i = d
  · subst hid
    simp only [↓reduceIte, hdb, decide_true, Bool.or_true]
  · by_cases hib : i = b
    · subst hib
      rw [ite_eq_right hdb]
      simp only [↓reduceIte]
    · simp only [Ne.symm hid, Ne.symm hib, hib, ↓reduceIte, hid, decide_false, Bool.or_false]

/-- **An image run of a reversing winner**: the bands `U` at the end of the source line are moved, from the last, just
before `b`, each reversed and marked when `b` is. -/
theorem msteps_negturnI {T : System Bool} (hT : T.WF) {b : ℕ} (hb : T.img.getLast? = some b) :
    ∀ (U P V : List ℕ) (L : ℕ) (B : ℕ → Bool), (∀ u ∈ U, B u = false) → (P ++ b :: (V ++ U)).Nodup →
      (∀ x, x ∈ P ++ b :: (V ++ U) ↔ x ∈ T.src) → (U.map T.lenOf).sum < L →
      MSteps (turnSysNI T b L B (P ++ b :: (V ++ U))) (negMovesI T (P.map T.lenOf).sum U)
        (turnSysNI T b (L - (U.map T.lenOf).sum) (fun i => B i || decide (i ∈ U)) (P ++ U.reverse ++ b :: V)) := by
  intro U
  induction U using List.reverseRecOn with
  | nil =>
      intro P V L B _ _ _ _
      simp only [List.append_nil, List.reverse_nil, List.map_nil, List.sum_nil, Nat.sub_zero,
        List.not_mem_nil, decide_false, Bool.or_false, negMovesI]
      exact MSteps.refl _
  | append_singleton U' u ih =>
      intro P V L B hB hnd hmem hsum
      have hsum' : (U'.map T.lenOf).sum + T.lenOf u < L := by simpa using hsum
      have e1 : P ++ b :: (V ++ (U' ++ [u])) = P ++ b :: ((V ++ U') ++ [u]) := by simp
      rw [e1] at hnd
      have hmem1 : ∀ x, x ∈ P ++ b :: ((V ++ U') ++ [u]) ↔ x ∈ T.src := fun x => by rw [← e1]; exact hmem x
      have hstep := mstep_negturnI (B := B) hT hb hnd hmem1 (hB u (by simp)) (show T.lenOf u < L by omega)
      have hperm : ((P ++ [u]) ++ b :: (V ++ U')).Perm (P ++ b :: ((V ++ U') ++ [u])) := by
        rw [List.append_assoc]
        refine List.Perm.append_left P ?_
        rw [List.singleton_append]
        exact (List.Perm.swap b u _).trans (List.Perm.cons b (List.perm_append_singleton u (V ++ U')).symm)
      have hnd' := hperm.nodup_iff.mpr hnd
      have hmem' : ∀ x, x ∈ (P ++ [u]) ++ b :: (V ++ U') ↔ x ∈ T.src := fun x => hperm.mem_iff.trans (hmem1 x)
      have huU : u ∉ U' := by
        intro h
        have hnd2 := (List.nodup_append.mp hnd).2.1
        rw [List.nodup_cons, List.nodup_append] at hnd2
        exact hnd2.2.2.2 u (List.mem_append_right V h) u (List.mem_singleton_self u) rfl
      have hB' : ∀ u' ∈ U', (B u' || decide (u' = u)) = false := by
        intro u' hu'
        have hne : u' ≠ u := fun h => huU (h ▸ hu')
        simp [hB u' (List.mem_append_left _ hu'), hne]
      have hrest := ih (P ++ [u]) V (L - T.lenOf u) (fun i => B i || decide (i = u)) hB' hnd' hmem' (by omega)
      rw [e1]
      have e2 : P ++ u :: b :: (V ++ U') = (P ++ [u]) ++ b :: (V ++ U') := by simp
      rw [e2] at hstep
      have hfin : turnSysNI T b (L - T.lenOf u - (U'.map T.lenOf).sum)
            (fun i => (B i || decide (i = u)) || decide (i ∈ U')) ((P ++ [u]) ++ U'.reverse ++ b :: V) =
          turnSysNI T b (L - ((U' ++ [u]).map T.lenOf).sum) (fun i => B i || decide (i ∈ U' ++ [u]))
            (P ++ (U' ++ [u]).reverse ++ b :: V) := by
        have hfun : (fun i => (B i || decide (i = u)) || decide (i ∈ U')) = fun i => B i || decide (i ∈ U' ++ [u]) := by
          funext i
          by_cases h1 : i = u <;> by_cases h2 : i ∈ U' <;> simp [h1, h2, Bool.or_comm]
        rw [hfun, show L - T.lenOf u - (U'.map T.lenOf).sum = L - ((U' ++ [u]).map T.lenOf).sum by simp; omega]
        simp
      have hrec : negMovesI T (P.map T.lenOf).sum (U' ++ [u]) =
          negMovesI T ((P ++ [u]).map T.lenOf).sum U' ++ [.move (T.lenOf u) (P.map T.lenOf).sum true] := by
        rw [negMovesI_snoc]
        simp
      rw [← hfin, hrec]
      exact MSteps.step _ _ _ _ _ hstep hrest

end SymPlGH.Algorithm.Bands
