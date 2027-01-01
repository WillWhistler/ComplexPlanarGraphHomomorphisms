module

public import SymPlGH.Algorithm.Bands.Marks

/-!
# Whole turns of the marked reduction

Section 14, the batches of the interval calculation: while the last source
band `a`, preserving order, is longer than the bands after it on the image line together (the suffix `C`), each step
moves the last image band just after `a`, so `|C|` steps restore the image line and subtract the sum of `C` from `a`;
the moved bands are then marked when `a` is (`msteps_turn`). So `k` whole turns are `k · |C|` steps reaching the system
with `a` shortened by `k` times the sum and every band of `C` marked with `a` (`msteps_turns`), and their records
append `k` copies of the block read from the slices of the bands of `C` (`foldl_turns`). The same holds on the other
line (image turns, `msteps_turnsI`, `foldl_turnRecsI`), the block being the last values of the surviving word.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Finite sequences of steps -/

/-- **Steps of the marked reduction** from one system to another, with their records, newest first. -/
inductive MSteps : System Bool → List MRecord → System Bool → Prop
  | refl (S : System Bool) : MSteps S [] S
  | step (S S' S'' : System Bool) (r : MRecord) (rs : List MRecord) :
      mstep S = some (S', r) → MSteps S' rs S'' → MSteps S (rs ++ [r]) S''

/-- Marked reduction step sequences compose, with the record lists concatenated. -/
theorem MSteps.trans {S S' S'' : System Bool} {rs rs' : List MRecord} (h : MSteps S rs S') (h' : MSteps S' rs' S'') :
    MSteps S (rs' ++ rs) S'' := by
  induction h with
  | refl S => simpa using h'
  | step S S₁ S₂ r rs₁ h1 _ ih =>
      have := MSteps.step S S₁ S'' r (rs' ++ rs₁) h1 (ih h')
      simpa [List.append_assoc] using this

/-- **A run after steps** is a run. -/
theorem MRuns.of_steps {S S' : System Bool} {rs rs' : List MRecord} (h : MSteps S rs S') (h' : MRuns S' rs') :
    MRuns S (rs' ++ rs) := by
  induction h with
  | refl S => simpa using h'
  | step S S₁ S₂ r rs₁ h1 _ ih =>
      have := MRuns.step S S₁ r (rs' ++ rs₁) h1 (ih h')
      simpa [List.append_assoc] using this

/-! ## The system during a turn -/

/-- **The system during a source turn of the band `a`**: `a` of length `L` and keeping its order, the bands of `B`
marked when `a` is, the image line `img`. -/
def turnSys (T : System Bool) (a L : ℕ) (B : ℕ → Bool) (img : List ℕ) : System Bool :=
  (T.bands.mapIdx fun i bnd =>
    if i = a then (L, false, T.markOf a) else if B i then (bnd.1, bnd.2.1, bnd.2.2 || T.markOf a) else bnd, T.src, img)

/-- A band of a system is its length, sign and mark. -/
theorem getElem_band (T : System Bool) {i : ℕ} (hi : i < T.bands.length) :
    T.bands[i] = (T.lenOf i, T.revOf i, T.markOf i) := by
  unfold System.lenOf System.revOf System.markOf System.fnOf
  rw [List.getElem?_eq_getElem hi]
  rfl

/-- The length of a band is the first component of its entry. -/
theorem lenOf_eq_getElem (T : System Bool) {i : ℕ} (hi : i < T.bands.length) : T.lenOf i = (T.bands[i]).1 := by
  rw [getElem_band T hi]

/-- The orientation of a band is the second component of its entry. -/
theorem revOf_eq_getElem (T : System Bool) {i : ℕ} (hi : i < T.bands.length) : T.revOf i = (T.bands[i]).2.1 := by
  rw [getElem_band T hi]

/-- The mark of a band is the third component of its entry. -/
theorem markOf_eq_getElem (T : System Bool) {i : ℕ} (hi : i < T.bands.length) : T.markOf i = (T.bands[i]).2.2 := by
  rw [getElem_band T hi]

section TurnSys

variable {T : System Bool} {a L : ℕ} {B : ℕ → Bool} {img : List ℕ}

/-- A turn keeps the number of bands. -/
theorem length_turnSys : (turnSys T a L B img).bands.length = T.bands.length := by
  unfold turnSys
  simp [System.bands]

set_option backward.proofsInPublic true in
/-- After the turn, band `a` is the entry `(L, false, T.markOf a)`; every other band keeps its
    length and orientation, and its mark becomes `T.markOf i || T.markOf a` when `B i` holds and
    stays otherwise. -/
theorem getElem_turnSys {i : ℕ} (hi : i < T.bands.length) :
    (turnSys T a L B img).bands[i]'(by rw [length_turnSys]; exact hi) =
      if i = a then (L, false, T.markOf a) else if B i then (T.lenOf i, T.revOf i, T.markOf i || T.markOf a)
      else (T.lenOf i, T.revOf i, T.markOf i) := by
  unfold turnSys
  simp only [System.bands, List.getElem_mapIdx]
  rw [getElem_band T hi]

/-- A turn of band `a` sets its length to `L` and keeps the other band lengths. -/
theorem lenOf_turnSys (ha : a < T.bands.length) (i : ℕ) :
    (turnSys T a L B img).lenOf i = if i = a then L else T.lenOf i := by
  by_cases hi : i < T.bands.length
  · rw [lenOf_eq_getElem _ (by rw [length_turnSys]; exact hi), getElem_turnSys hi]
    split_ifs <;> rfl
  · have hia : i ≠ a := fun h => hi (h ▸ ha)
    rw [ite_eq_right hia]
    unfold System.lenOf
    rw [List.getElem?_eq_none (by rw [length_turnSys]; omega), List.getElem?_eq_none (by omega)]

/-- The turn makes band `a` unreversed and keeps the other reversal flags. -/
theorem revOf_turnSys (ha : a < T.bands.length) (i : ℕ) :
    (turnSys T a L B img).revOf i = if i = a then false else T.revOf i := by
  by_cases hi : i < T.bands.length
  · rw [revOf_eq_getElem _ (by rw [length_turnSys]; exact hi), getElem_turnSys hi]
    split_ifs <;> rfl
  · have hia : i ≠ a := fun h => hi (h ▸ ha)
    rw [ite_eq_right hia]
    unfold System.revOf
    rw [List.getElem?_eq_none (by rw [length_turnSys]; omega), List.getElem?_eq_none (by omega)]

/-- After the turn, band `a` keeps its mark, every other band `i` with `B i` has mark `T.markOf i
    || T.markOf a`, and the remaining bands keep their marks. -/
theorem markOf_turnSys {i : ℕ} (hi : i < T.bands.length) :
    (turnSys T a L B img).markOf i =
      if i = a then T.markOf a else if B i then (T.markOf i || T.markOf a) else T.markOf i := by
  rw [markOf_eq_getElem _ (by rw [length_turnSys]; exact hi), getElem_turnSys hi]
  split_ifs <;> rfl

end TurnSys

/-- The system is its own turn system at the start. -/
theorem turnSys_self {T : System Bool} {a : ℕ} (hra : T.revOf a = false) :
    turnSys T a (T.lenOf a) (fun _ => false) T.img = T := by
  refine Prod.ext ?_ rfl
  refine List.ext_getElem length_turnSys fun i h1 h2 => ?_
  rw [getElem_turnSys h2, getElem_band T h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hi
  · subst hi
    rw [hra]
  · rfl

/-- The start of a band before the last band of the source line does not depend on the length of the last band. -/
theorem srcStart_turnSys {T : System Bool} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) {L : ℕ}
    {B : ℕ → Bool} {img : List ℕ} {c : ℕ} (hc : c ∈ T.src) (hca : c ≠ a) :
    (turnSys T a L B img).srcStart c = T.srcStart c := by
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
  rw [show (turnSys T a L B img).src = T.src from rfl, e, startOn_left _ [a] hc_l, startOn_left _ [a] hc_l]
  refine startOn_congr_all _ (fun j hj => ?_) c
  have hja : j ≠ a := fun h => haL (h ▸ hj)
  rw [lenOf_turnSys hal, ite_eq_right hja]

/-! ## Source turns -/

/-- The record of a band moved after the winner of a source turn. -/
def turnRec (T : System Bool) (c : ℕ) : MRecord := .move (T.lenOf c) (T.srcStart c) (T.revOf c)

/-- **One step of a source turn**: the last image band `c`, shorter than `a`, is moved just after `a`, marked when `a`
is, and `a` is shortened by it. -/
theorem mstep_turn {T : System Bool} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) {L : ℕ} {B : ℕ → Bool}
    {P X : List ℕ} {c : ℕ} (hnd : (P ++ a :: (X ++ [c])).Nodup) (hmem : ∀ x, x ∈ P ++ a :: (X ++ [c]) ↔ x ∈ T.src)
    (hlt : T.lenOf c < L) :
    mstep (turnSys T a L B (P ++ a :: (X ++ [c]))) =
      some (turnSys T a (L - T.lenOf c) (fun i => B i || decide (i = c)) (P ++ a :: c :: X), turnRec T c) := by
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
  rw [show (turnSys T a L B (P ++ a :: (X ++ [c]))).src = T.src from rfl, ha,
    show (turnSys T a L B (P ++ a :: (X ++ [c]))).img = P ++ a :: (X ++ [c]) from rfl, himgL]
  simp only
  rw [ite_eq_right hca.symm, lenOf_turnSys hal, lenOf_turnSys hal, ite_eq_right hca, ite_eq_left rfl,
    ite_eq_left hlt, revOf_turnSys hal, ite_eq_left rfl, revOf_turnSys hal, ite_eq_right hca]
  rw [hdl, insertAfter_eq X haP, srcStart_turnSys hT ha hcS hca, markOf_turnSys hal, markOf_turnSys hcl]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, hca]
  refine congrArg some (Prod.ext (Prod.ext ?_ rfl) rfl)
  refine List.ext_getElem (by simp [length_turnSys]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by rw [length_turnSys] at h2; exact h2
  rw [List.getElem_set, List.getElem_set, getElem_turnSys hi, getElem_turnSys hi]
  by_cases hic : i = c
  · subst hic
    simp only [↓reduceIte, hca, decide_true, Bool.or_true]
    by_cases hb : B i <;> simp [hb]
  · by_cases hia : i = a
    · subst hia
      rw [ite_eq_right hca]
      simp only [↓reduceIte]
    · simp only [Ne.symm hic, Ne.symm hia, hia, ↓reduceIte, hic, decide_false, Bool.or_false]

/-- Moving an element after `a` across a block gives a permutation of the line. -/
theorem perm_turn (P V U' : List ℕ) (a u : ℕ) :
    (P ++ a :: ((u :: V) ++ U')).Perm (P ++ a :: (V ++ (U' ++ [u]))) := by
  refine List.Perm.append_left P (List.Perm.cons a ?_)
  rw [List.cons_append, ← List.append_assoc]
  exact (List.perm_append_singleton u (V ++ U')).symm

/-- **The rest of a source turn**: the bands `U` at the end of the image line are moved, from the last, just after
`a`, each marked when `a` is. -/
theorem msteps_turn {T : System Bool} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) {P : List ℕ} :
    ∀ (U V : List ℕ) (L : ℕ) (B : ℕ → Bool), (P ++ a :: (V ++ U)).Nodup →
      (∀ x, x ∈ P ++ a :: (V ++ U) ↔ x ∈ T.src) → (U.map T.lenOf).sum < L →
      MSteps (turnSys T a L B (P ++ a :: (V ++ U))) (U.map (turnRec T))
        (turnSys T a (L - (U.map T.lenOf).sum) (fun i => B i || decide (i ∈ U)) (P ++ a :: (U ++ V))) := by
  intro U
  induction U using List.reverseRecOn with
  | nil =>
      intro V L B _ _ _
      simp only [List.append_nil, List.nil_append, List.map_nil, List.sum_nil, Nat.sub_zero, List.not_mem_nil,
        decide_false, Bool.or_false]
      exact MSteps.refl _
  | append_singleton U' u ih =>
      intro V L B hnd hmem hsum
      have hsum' : (U'.map T.lenOf).sum + T.lenOf u < L := by simpa using hsum
      have e1 : P ++ a :: (V ++ (U' ++ [u])) = P ++ a :: ((V ++ U') ++ [u]) := by simp
      rw [e1] at hnd
      have hmem1 : ∀ x, x ∈ P ++ a :: ((V ++ U') ++ [u]) ↔ x ∈ T.src := fun x => by rw [← e1]; exact hmem x
      have hstep := mstep_turn (B := B) hT ha hnd hmem1 (show T.lenOf u < L by omega)
      have hperm := perm_turn P V U' a u
      rw [e1] at hperm
      have hnd' := hperm.nodup_iff.mpr hnd
      have hmem' : ∀ x, x ∈ P ++ a :: ((u :: V) ++ U') ↔ x ∈ T.src := fun x => hperm.mem_iff.trans (hmem1 x)
      have hrest := ih (u :: V) (L - T.lenOf u) (fun i => B i || decide (i = u)) hnd' hmem' (by omega)
      rw [e1]
      have hfin : turnSys T a (L - T.lenOf u - (U'.map T.lenOf).sum)
            (fun i => (B i || decide (i = u)) || decide (i ∈ U')) (P ++ a :: (U' ++ u :: V)) =
          turnSys T a (L - ((U' ++ [u]).map T.lenOf).sum) (fun i => B i || decide (i ∈ U' ++ [u]))
            (P ++ a :: ((U' ++ [u]) ++ V)) := by
        have hfun : (fun i => (B i || decide (i = u)) || decide (i ∈ U')) = fun i => B i || decide (i ∈ U' ++ [u]) := by
          funext i
          by_cases h1 : i = u <;> by_cases h2 : i ∈ U' <;> simp [h1, h2, Bool.or_comm]
        rw [hfun, show L - T.lenOf u - (U'.map T.lenOf).sum = L - ((U' ++ [u]).map T.lenOf).sum by simp; omega]
        simp
      rw [← hfin, List.map_append, List.map_singleton]
      exact MSteps.step _ _ _ _ _ hstep (by simpa using hrest)

/-- **Whole source turns**: `k` turns of the last source band `a`, preserving order and longer than `k` times the sum of
the bands after it on the image line, reach `a` shortened by that and those bands marked when `a` is. -/
theorem msteps_turns {T : System Bool} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) (hra : T.revOf a = false)
    {P C : List ℕ} (himg : T.img = P ++ a :: C) :
    ∀ k, k * (C.map T.lenOf).sum < T.lenOf a →
      MSteps T ((List.replicate k (C.map (turnRec T))).flatten)
        (turnSys T a (T.lenOf a - k * (C.map T.lenOf).sum) (fun i => decide (0 < k) && decide (i ∈ C)) T.img)
  | 0, _ => by
      simp only [List.replicate_zero, List.flatten_nil, Nat.zero_mul, Nat.sub_zero, Nat.lt_irrefl, decide_false,
        Bool.false_and]
      rw [turnSys_self hra]
      exact MSteps.refl T
  | k + 1, hk => by
      have ih := msteps_turns hT ha hra himg k (by rw [Nat.succ_mul] at hk; omega)
      have hnd : (P ++ a :: ([] ++ C)).Nodup := by rw [List.nil_append, ← himg]; exact hT.img_nodup
      have hmem : ∀ x, x ∈ P ++ a :: ([] ++ C) ↔ x ∈ T.src := fun x => by
        rw [List.nil_append, ← himg]; exact hT.mem_img
      have hturn := msteps_turn hT ha C [] (T.lenOf a - k * (C.map T.lenOf).sum)
        (fun i => decide (0 < k) && decide (i ∈ C)) hnd hmem (by rw [Nat.succ_mul] at hk; omega)
      rw [List.nil_append, ← himg, List.append_nil, ← himg] at hturn
      have hfin : turnSys T a (T.lenOf a - k * (C.map T.lenOf).sum - (C.map T.lenOf).sum)
            (fun i => (decide (0 < k) && decide (i ∈ C)) || decide (i ∈ C)) T.img =
          turnSys T a (T.lenOf a - (k + 1) * (C.map T.lenOf).sum)
            (fun i => decide (0 < k + 1) && decide (i ∈ C)) T.img := by
        have hfun : (fun i => (decide (0 < k) && decide (i ∈ C)) || decide (i ∈ C)) =
            fun i => decide (0 < k + 1) && decide (i ∈ C) := by
          funext i
          by_cases h : i ∈ C <;> simp [h]
        rw [hfun, Nat.succ_mul, Nat.sub_sub]
      rw [← hfin, List.replicate_succ, List.flatten_cons]
      exact ih.trans hturn

/-! ## The records of whole turns -/

/-- A slice that lies within the first list is unchanged by appending a second list. -/
theorem sliceOf_append {W Y : List ℕ} {sl : ℕ × ℕ × Bool} (h : sl.1 + sl.2.1 ≤ W.length) :
    sliceOf (W ++ Y) sl = sliceOf W sl := by
  unfold sliceOf
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- The moves of a block of slices of a word append the block. -/
theorem foldl_moves (W : List ℕ) (cnt : ℕ) : ∀ (sl : List (ℕ × ℕ × Bool)), (∀ x ∈ sl, x.1 + x.2.1 ≤ W.length) →
    ∀ (Y : List ℕ), (sl.map fun x => MRecord.move x.2.1 x.1 x.2.2).foldl mexpand (W ++ Y, cnt) =
      (W ++ Y ++ sl.flatMap (sliceOf W), cnt)
  | [], _, Y => by simp
  | x :: sl, hsl, Y => by
      rw [List.map_cons, List.foldl_cons]
      have e : mexpand (W ++ Y, cnt) (MRecord.move x.2.1 x.1 x.2.2) = (W ++ (Y ++ sliceOf W x), cnt) := by
        show ((W ++ Y) ++ sliceOf (W ++ Y) (x.1, x.2.1, x.2.2), cnt) = _
        rw [sliceOf_append (hsl x List.mem_cons_self), List.append_assoc]
      rw [e, foldl_moves W cnt sl (fun y hy => hsl y (List.mem_cons_of_mem _ hy)) (Y ++ sliceOf W x)]
      simp

/-- **The records of whole turns append repeated blocks.** -/
theorem foldl_turns (W : List ℕ) (cnt : ℕ) (sl : List (ℕ × ℕ × Bool)) (hsl : ∀ x ∈ sl, x.1 + x.2.1 ≤ W.length) :
    ∀ (k : ℕ) (Y : List ℕ),
      ((List.replicate k (sl.map fun x => MRecord.move x.2.1 x.1 x.2.2)).flatten).foldl mexpand (W ++ Y, cnt) =
        (W ++ Y ++ (List.replicate k (sl.flatMap (sliceOf W))).flatten, cnt)
  | 0, Y => by simp
  | k + 1, Y => by
      rw [List.replicate_succ, List.flatten_cons, List.foldl_append, foldl_moves W cnt sl hsl Y,
        List.append_assoc W Y, foldl_turns W cnt sl hsl k (Y ++ sl.flatMap (sliceOf W)), List.replicate_succ,
        List.flatten_cons]
      simp

/-- The records of a source turn are the moves of the slices of its bands. -/
theorem turnRecs_eq (T : System Bool) (C : List ℕ) :
    C.map (turnRec T) = (C.map fun c => (T.srcStart c, T.lenOf c, T.revOf c)).map
      fun x => MRecord.move x.2.1 x.1 x.2.2 := by
  rw [List.map_map]
  rfl

/-- **The size of a system during a source turn.** -/
theorem size_turnSys {T : System Bool} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) (L : ℕ) (B : ℕ → Bool)
    (img : List ℕ) : (turnSys T a L B img).size + T.lenOf a = T.size + L := by
  have hal : a < T.bands.length := System.lt_length_of_lenOf_pos T (hT.pos a (List.mem_of_getLast? ha))
  have e := eq_dropLast_append ha
  have hnd := hT.nodup
  rw [e] at hnd
  have haL : a ∉ T.src.dropLast := fun hm => (List.nodup_append.mp hnd).2.2 a hm a (List.mem_singleton_self a) rfl
  have hsum : ((T.src.dropLast).map (turnSys T a L B img).lenOf).sum = ((T.src.dropLast).map T.lenOf).sum := by
    refine sum_map_congr _ fun j hj => ?_
    have hja : j ≠ a := fun h => haL (h ▸ hj)
    rw [lenOf_turnSys hal, ite_eq_right hja]
  unfold System.size
  rw [show (turnSys T a L B img).src = T.src from rfl, e, List.map_append, List.map_append, List.sum_append,
    List.sum_append, hsum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lenOf_turnSys hal, ↓reduceIte]
  omega

/-- A band before the last band of the source line ends before it. -/
theorem srcStart_add_le_last {T : System Bool} (hT : T.WF) {a c : ℕ} (ha : T.src.getLast? = some a) (hc : c ∈ T.src)
    (hca : c ≠ a) : T.srcStart c + T.lenOf c ≤ T.srcStart a := by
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
  rw [e, startOn_left _ [a] hc_l, startOn_mid _ [] haL]
  exact startOn_add_le _ hc_l

/-! ## Image turns -/

/-- **The system during an image turn of the band `b`**: `b` of length `L` and keeping its order, the bands of `B`
marked when `b` is, the source line `src`. -/
def turnSysI (T : System Bool) (b L : ℕ) (B : ℕ → Bool) (src : List ℕ) : System Bool :=
  (T.bands.mapIdx fun i bnd =>
    if i = b then (L, false, T.markOf b) else if B i then (bnd.1, bnd.2.1, T.markOf b || bnd.2.2) else bnd, src, T.img)

section TurnSysI

variable {T : System Bool} {b L : ℕ} {B : ℕ → Bool} {src : List ℕ}

/-- An inverse turn keeps the number of bands. -/
theorem length_turnSysI : (turnSysI T b L B src).bands.length = T.bands.length := by
  unfold turnSysI
  simp [System.bands]

set_option backward.proofsInPublic true in
/-- After the image turn, band `b` is the entry `(L, false, T.markOf b)`; every other band keeps
    its length and orientation, and its mark becomes `T.markOf b || T.markOf i` when `B i` holds
    and stays otherwise. -/
theorem getElem_turnSysI {i : ℕ} (hi : i < T.bands.length) :
    (turnSysI T b L B src).bands[i]'(by rw [length_turnSysI]; exact hi) =
      if i = b then (L, false, T.markOf b) else if B i then (T.lenOf i, T.revOf i, T.markOf b || T.markOf i)
      else (T.lenOf i, T.revOf i, T.markOf i) := by
  unfold turnSysI
  simp only [System.bands, List.getElem_mapIdx]
  rw [getElem_band T hi]

/-- An inverse turn of band `b` sets its length to `L` and keeps the other band lengths. -/
theorem lenOf_turnSysI (hb : b < T.bands.length) (i : ℕ) :
    (turnSysI T b L B src).lenOf i = if i = b then L else T.lenOf i := by
  by_cases hi : i < T.bands.length
  · rw [lenOf_eq_getElem _ (by rw [length_turnSysI]; exact hi), getElem_turnSysI hi]
    split_ifs <;> rfl
  · have hib : i ≠ b := fun h => hi (h ▸ hb)
    rw [ite_eq_right hib]
    unfold System.lenOf
    rw [List.getElem?_eq_none (by rw [length_turnSysI]; omega), List.getElem?_eq_none (by omega)]

/-- The image turn makes band `b` unreversed and keeps the other reversal flags. -/
theorem revOf_turnSysI (hb : b < T.bands.length) (i : ℕ) :
    (turnSysI T b L B src).revOf i = if i = b then false else T.revOf i := by
  by_cases hi : i < T.bands.length
  · rw [revOf_eq_getElem _ (by rw [length_turnSysI]; exact hi), getElem_turnSysI hi]
    split_ifs <;> rfl
  · have hib : i ≠ b := fun h => hi (h ▸ hb)
    rw [ite_eq_right hib]
    unfold System.revOf
    rw [List.getElem?_eq_none (by rw [length_turnSysI]; omega), List.getElem?_eq_none (by omega)]

/-- After the image turn, band `b` keeps its mark, every other band `i` with `B i` has mark
    `T.markOf b || T.markOf i`, and the remaining bands keep their marks. -/
theorem markOf_turnSysI {i : ℕ} (hi : i < T.bands.length) :
    (turnSysI T b L B src).markOf i =
      if i = b then T.markOf b else if B i then (T.markOf b || T.markOf i) else T.markOf i := by
  rw [markOf_eq_getElem _ (by rw [length_turnSysI]; exact hi), getElem_turnSysI hi]
  split_ifs <;> rfl

end TurnSysI

/-- The image turn of an unreversed band with its own length, no flips and the original source is
    the identity. -/
theorem turnSysI_self {T : System Bool} {b : ℕ} (hrb : T.revOf b = false) :
    turnSysI T b (T.lenOf b) (fun _ => false) T.src = T := by
  refine Prod.ext ?_ rfl
  refine List.ext_getElem length_turnSysI fun i h1 h2 => ?_
  rw [getElem_turnSysI h2, getElem_band T h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hi
  · subst hi
    rw [hrb]
  · rfl

/-- **Moves reading consecutive slices** from `st`, the bands of a list in order. -/
def consecMoves (T : System Bool) : ℕ → List ℕ → List MRecord
  | _, [] => []
  | st, d :: D => .move (T.lenOf d) st false :: consecMoves T (st + T.lenOf d) D

/-- The consecutive moves of `D ++ [d]` from `st` are those of `D`, followed by the move of length
    `T.lenOf d` at `st` plus the total length of `D`, with flag `false`. -/
theorem consecMoves_snoc (T : System Bool) (d : ℕ) : ∀ (D : List ℕ) (st : ℕ),
    consecMoves T st (D ++ [d]) = consecMoves T st D ++ [.move (T.lenOf d) (st + (D.map T.lenOf).sum) false]
  | [], st => by simp [consecMoves]
  | x :: D, st => by
      simp only [List.cons_append, consecMoves, List.map_cons, List.sum_cons, consecMoves_snoc T d D (st + T.lenOf x),
        List.cons_append, Nat.add_assoc]

/-- **One step of an image turn**: the last source band `d`, shorter than `b`, is moved just after `b`, marked when `b`
is, and `b` is shortened by it; the record reads the end of the source of `b`. -/
theorem mstep_turnI {T : System Bool} (hT : T.WF) {b : ℕ} (hb : T.img.getLast? = some b) {L : ℕ} {B : ℕ → Bool}
    {P X : List ℕ} {d : ℕ} (hnd : (P ++ b :: (X ++ [d])).Nodup) (hmem : ∀ x, x ∈ P ++ b :: (X ++ [d]) ↔ x ∈ T.src)
    (hlt : T.lenOf d < L) :
    mstep (turnSysI T b L B (P ++ b :: (X ++ [d]))) =
      some (turnSysI T b (L - T.lenOf d) (fun i => B i || decide (i = d)) (P ++ b :: d :: X),
        .move (T.lenOf d) ((P.map T.lenOf).sum + (L - T.lenOf d)) false) := by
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
  have hst : (turnSysI T b L B (P ++ b :: (X ++ [d]))).srcStart b = (P.map T.lenOf).sum := by
    unfold System.srcStart
    rw [show (turnSysI T b L B (P ++ b :: (X ++ [d]))).src = P ++ b :: (X ++ [d]) from rfl, startOn_mid _ _ hbP]
    refine sum_map_congr _ fun j hj => ?_
    have hjb : j ≠ b := fun h => hbP (h ▸ hj)
    rw [lenOf_turnSysI hbl, ite_eq_right hjb]
  unfold mstep
  rw [show (turnSysI T b L B (P ++ b :: (X ++ [d]))).src = P ++ b :: (X ++ [d]) from rfl, hsrcL,
    show (turnSysI T b L B (P ++ b :: (X ++ [d]))).img = T.img from rfl, hb]
  simp only
  rw [ite_eq_right hdb, lenOf_turnSysI hbl, lenOf_turnSysI hbl, ite_eq_right hdb, ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_left hlt, revOf_turnSysI hbl, ite_eq_left rfl, revOf_turnSysI hbl,
    ite_eq_right hdb, hdrop, insertAfter_eq X hbP, hst, markOf_turnSysI hbl, markOf_turnSysI hdl]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, hdb]
  refine congrArg some (Prod.ext (Prod.ext ?_ rfl) rfl)
  refine List.ext_getElem (by simp [length_turnSysI]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by rw [length_turnSysI] at h2; exact h2
  rw [List.getElem_set, List.getElem_set, getElem_turnSysI hi, getElem_turnSysI hi]
  by_cases hid : i = d
  · subst hid
    simp only [↓reduceIte, hdb, decide_true, Bool.or_true]
    by_cases hB : B i <;> simp [hB]
  · by_cases hib : i = b
    · subst hib
      rw [ite_eq_right hdb]
      simp only [↓reduceIte]
    · simp only [Ne.symm hid, Ne.symm hib, hib, ↓reduceIte, hid, decide_false, Bool.or_false]

/-- Moving an element after `b` across a block gives a permutation of the line. -/
theorem perm_turnI (P V U' : List ℕ) (b u : ℕ) :
    (P ++ b :: ((u :: V) ++ U')).Perm (P ++ b :: (V ++ (U' ++ [u]))) := perm_turn P V U' b u

/-- **The rest of an image turn**: the bands `U` at the end of the source line are moved, from the last, just after
`b`, each marked when `b` is; the records read consecutive slices ending at the end of the source of `b`. -/
theorem msteps_turnI {T : System Bool} (hT : T.WF) {b : ℕ} (hb : T.img.getLast? = some b) {P : List ℕ} :
    ∀ (U V : List ℕ) (L : ℕ) (B : ℕ → Bool), (P ++ b :: (V ++ U)).Nodup →
      (∀ x, x ∈ P ++ b :: (V ++ U) ↔ x ∈ T.src) → (U.map T.lenOf).sum < L →
      MSteps (turnSysI T b L B (P ++ b :: (V ++ U))) (consecMoves T ((P.map T.lenOf).sum + (L - (U.map T.lenOf).sum)) U)
        (turnSysI T b (L - (U.map T.lenOf).sum) (fun i => B i || decide (i ∈ U)) (P ++ b :: (U ++ V))) := by
  intro U
  induction U using List.reverseRecOn with
  | nil =>
      intro V L B _ _ _
      simp only [List.append_nil, List.nil_append, List.map_nil, List.sum_nil, Nat.sub_zero, List.not_mem_nil,
        decide_false, Bool.or_false, consecMoves]
      exact MSteps.refl _
  | append_singleton U' u ih =>
      intro V L B hnd hmem hsum
      have hsum' : (U'.map T.lenOf).sum + T.lenOf u < L := by simpa using hsum
      have e1 : P ++ b :: (V ++ (U' ++ [u])) = P ++ b :: ((V ++ U') ++ [u]) := by simp
      rw [e1] at hnd
      have hmem1 : ∀ x, x ∈ P ++ b :: ((V ++ U') ++ [u]) ↔ x ∈ T.src := fun x => by rw [← e1]; exact hmem x
      have hstep := mstep_turnI (B := B) hT hb hnd hmem1 (show T.lenOf u < L by omega)
      have hperm := perm_turnI P V U' b u
      rw [e1] at hperm
      have hnd' := hperm.nodup_iff.mpr hnd
      have hmem' : ∀ x, x ∈ P ++ b :: ((u :: V) ++ U') ↔ x ∈ T.src := fun x => hperm.mem_iff.trans (hmem1 x)
      have hrest := ih (u :: V) (L - T.lenOf u) (fun i => B i || decide (i = u)) hnd' hmem' (by omega)
      rw [e1]
      have hfin : turnSysI T b (L - T.lenOf u - (U'.map T.lenOf).sum)
            (fun i => (B i || decide (i = u)) || decide (i ∈ U')) (P ++ b :: (U' ++ u :: V)) =
          turnSysI T b (L - ((U' ++ [u]).map T.lenOf).sum) (fun i => B i || decide (i ∈ U' ++ [u]))
            (P ++ b :: ((U' ++ [u]) ++ V)) := by
        have hfun : (fun i => (B i || decide (i = u)) || decide (i ∈ U')) = fun i => B i || decide (i ∈ U' ++ [u]) := by
          funext i
          by_cases h1 : i = u <;> by_cases h2 : i ∈ U' <;> simp [h1, h2, Bool.or_comm]
        rw [hfun, show L - T.lenOf u - (U'.map T.lenOf).sum = L - ((U' ++ [u]).map T.lenOf).sum by simp; omega]
        simp
      have hrec : consecMoves T ((P.map T.lenOf).sum + (L - ((U' ++ [u]).map T.lenOf).sum)) (U' ++ [u]) =
          consecMoves T ((P.map T.lenOf).sum + (L - T.lenOf u - (U'.map T.lenOf).sum)) U' ++
            [.move (T.lenOf u) ((P.map T.lenOf).sum + (L - T.lenOf u)) false] := by
        rw [consecMoves_snoc,
          show L - ((U' ++ [u]).map T.lenOf).sum = L - T.lenOf u - (U'.map T.lenOf).sum by simp; omega]
        congr 3
        omega
      rw [← hfin, hrec]
      exact MSteps.step _ _ _ _ _ hstep (by simpa using hrest)

/-- **The records of `k` whole image turns**, newest first. -/
def turnRecsI (T : System Bool) (s0 Lb sum : ℕ) (D : List ℕ) : ℕ → List MRecord
  | 0 => []
  | k + 1 => consecMoves T (s0 + (Lb - (k + 1) * sum)) D ++ turnRecsI T s0 Lb sum D k

/-- **Whole image turns**: `k` turns of the last image band `b`, preserving order and longer than `k` times the sum of
the bands after it on the source line, reach `b` shortened by that and those bands marked when `b` is. -/
theorem msteps_turnsI {T : System Bool} (hT : T.WF) {b : ℕ} (hb : T.img.getLast? = some b) (hrb : T.revOf b = false)
    {P D : List ℕ} (hsrc : T.src = P ++ b :: D) :
    ∀ k, k * (D.map T.lenOf).sum < T.lenOf b →
      MSteps T (turnRecsI T (P.map T.lenOf).sum (T.lenOf b) (D.map T.lenOf).sum D k)
        (turnSysI T b (T.lenOf b - k * (D.map T.lenOf).sum) (fun i => decide (0 < k) && decide (i ∈ D)) T.src)
  | 0, _ => by
      simp only [turnRecsI, Nat.zero_mul, Nat.sub_zero, Nat.lt_irrefl, decide_false, Bool.false_and]
      rw [turnSysI_self hrb]
      exact MSteps.refl T
  | k + 1, hk => by
      have ih := msteps_turnsI hT hb hrb hsrc k (by rw [Nat.succ_mul] at hk; omega)
      have hnd : (P ++ b :: ([] ++ D)).Nodup := by rw [List.nil_append, ← hsrc]; exact hT.nodup
      have hmem : ∀ x, x ∈ P ++ b :: ([] ++ D) ↔ x ∈ T.src := fun x => by rw [List.nil_append, ← hsrc]
      have hturn := msteps_turnI hT hb D [] (T.lenOf b - k * (D.map T.lenOf).sum)
        (fun i => decide (0 < k) && decide (i ∈ D)) hnd hmem (by rw [Nat.succ_mul] at hk; omega)
      rw [List.nil_append, ← hsrc, List.append_nil, ← hsrc] at hturn
      have hfin : turnSysI T b (T.lenOf b - k * (D.map T.lenOf).sum - (D.map T.lenOf).sum)
            (fun i => (decide (0 < k) && decide (i ∈ D)) || decide (i ∈ D)) T.src =
          turnSysI T b (T.lenOf b - (k + 1) * (D.map T.lenOf).sum)
            (fun i => decide (0 < k + 1) && decide (i ∈ D)) T.src := by
        have hfun : (fun i => (decide (0 < k) && decide (i ∈ D)) || decide (i ∈ D)) =
            fun i => decide (0 < k + 1) && decide (i ∈ D) := by
          funext i
          by_cases h : i ∈ D <;> simp [h]
        rw [hfun, Nat.succ_mul, Nat.sub_sub]
      rw [← hfin]
      have hst : (P.map T.lenOf).sum + (T.lenOf b - k * (D.map T.lenOf).sum - (D.map T.lenOf).sum) =
          (P.map T.lenOf).sum + (T.lenOf b - (k + 1) * (D.map T.lenOf).sum) := by
        rw [Nat.succ_mul, Nat.sub_sub]
      rw [hst] at hturn
      exact ih.trans hturn

/-- **Moves reading consecutive slices inside a word append them.** -/
theorem foldl_consecMoves (T : System Bool) (V : List ℕ) (cnt : ℕ) : ∀ (D : List ℕ) (st : ℕ) (Y : List ℕ),
    st + (D.map T.lenOf).sum ≤ V.length →
    (consecMoves T st D).foldl mexpand (V ++ Y, cnt) = (V ++ Y ++ (V.drop st).take (D.map T.lenOf).sum, cnt)
  | [], st, Y, _ => by simp [consecMoves]
  | d :: D, st, Y, h => by
      simp only [List.map_cons, List.sum_cons] at h
      rw [consecMoves, List.foldl_cons]
      have e : mexpand (V ++ Y, cnt) (MRecord.move (T.lenOf d) st false) =
          (V ++ (Y ++ (V.drop st).take (T.lenOf d)), cnt) := by
        show ((V ++ Y) ++ sliceOf (V ++ Y) (st, T.lenOf d, false), cnt) = _
        rw [sliceOf_append (by simp only; omega), List.append_assoc]
        rfl
      rw [e, foldl_consecMoves T V cnt D (st + T.lenOf d) _ (by omega), List.map_cons, List.sum_cons,
        List.take_add, List.drop_drop]
      simp

/-- **The records of whole image turns append repeated copies of the last values.** -/
theorem foldl_turnRecsI (T : System Bool) (s0 Lb : ℕ) (D : List ℕ) (cnt : ℕ) :
    ∀ (k : ℕ) (V : List ℕ), k * (D.map T.lenOf).sum ≤ Lb →
      V.length = s0 + (Lb - k * (D.map T.lenOf).sum) + (D.map T.lenOf).sum →
      (turnRecsI T s0 Lb (D.map T.lenOf).sum D k).foldl mexpand (V, cnt) =
        (V ++ (List.replicate k (V.drop (V.length - (D.map T.lenOf).sum))).flatten, cnt)
  | 0, V, _, _ => by simp [turnRecsI]
  | k + 1, V, hk, hV => by
      have hkk : (k + 1) * (D.map T.lenOf).sum = k * (D.map T.lenOf).sum + (D.map T.lenOf).sum := Nat.succ_mul _ _
      rw [turnRecsI, List.foldl_append]
      have h1 := foldl_consecMoves T V cnt D (s0 + (Lb - (k + 1) * (D.map T.lenOf).sum)) [] (by omega)
      rw [List.append_nil] at h1
      rw [h1]
      have hX : V.drop (s0 + (Lb - (k + 1) * (D.map T.lenOf).sum)) = V.drop (V.length - (D.map T.lenOf).sum) := by
        congr 1
        omega
      have htake : (V.drop (s0 + (Lb - (k + 1) * (D.map T.lenOf).sum))).take (D.map T.lenOf).sum =
          V.drop (V.length - (D.map T.lenOf).sum) := by
        rw [hX, List.take_of_length_le (by simp; omega)]
      rw [htake]
      have hlen : (V.drop (V.length - (D.map T.lenOf).sum)).length = (D.map T.lenOf).sum := by simp; omega
      rw [foldl_turnRecsI T s0 Lb D cnt k _ (by omega) (by simp only [List.length_append]; rw [hlen]; omega)]
      have hdrop : (V ++ V.drop (V.length - (D.map T.lenOf).sum)).drop
          ((V ++ V.drop (V.length - (D.map T.lenOf).sum)).length - (D.map T.lenOf).sum) =
            V.drop (V.length - (D.map T.lenOf).sum) := by
        rw [List.length_append, hlen, Nat.add_sub_cancel, List.drop_left]
      rw [hdrop, List.replicate_succ, List.flatten_cons, List.append_assoc]

/-- **The size of a system during an image turn**, with its source line. -/
theorem size_turnSysI {T : System Bool} (hT : T.WF) {b : ℕ} (hbS : b ∈ T.src) (L : ℕ) (B : ℕ → Bool) :
    (turnSysI T b L B T.src).size + T.lenOf b = T.size + L := by
  have hbl : b < T.bands.length := System.lt_length_of_lenOf_pos T (hT.pos b hbS)
  obtain ⟨l₁, l₂, e, hb1, hb2⟩ := exists_split_of_mem hT.nodup hbS
  have hlen : ∀ j, (turnSysI T b L B T.src).lenOf j = if j = b then L else T.lenOf j := lenOf_turnSysI hbl
  have hsrc' : (turnSysI T b L B T.src).src = l₁ ++ b :: l₂ := e
  unfold System.size
  generalize turnSysI T b L B T.src = S' at hlen hsrc' ⊢
  have h1 : (l₁.map S'.lenOf).sum = (l₁.map T.lenOf).sum := by
    refine sum_map_congr _ fun j hj => ?_
    have hjb : j ≠ b := fun h => hb1 (h ▸ hj)
    rw [hlen, ite_eq_right hjb]
  have h2 : (l₂.map S'.lenOf).sum = (l₂.map T.lenOf).sum := by
    refine sum_map_congr _ fun j hj => ?_
    have hjb : j ≠ b := fun h => hb2 (h ▸ hj)
    rw [hlen, ite_eq_right hjb]
  rw [hsrc', e, List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_cons, List.map_cons,
    List.sum_cons, List.sum_cons, h1, h2, hlen, ite_eq_left rfl]
  omega

end SymPlGH.Algorithm.Bands
