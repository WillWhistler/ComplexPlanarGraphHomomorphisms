module

public import SymPlGH.Algorithm.Bands.CodedTurns
public import SymPlGH.Algorithm.Bands.NegTurns

/-!
# Runs of a reversing winner of the coded reduction

Section 14, the runs of `NegTurns.lean` with codes in a monoid: while the
last source band `a`, reversing order, is longer than the last image band, each step moves that band just before `a`,
reverses it, multiplies its code by that of `a` on the left, and shortens `a` by it (`csteps_negturn`). On the other
line the moved band is multiplied by the code of `b` on the right, and the records read slices ending at the start of
the winner's source under the code of `b` (`csteps_negturnI`, `negMovesIC`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {M : Type} [Monoid M]

/-! ## Source runs of a reversing winner -/

/-- **The system during a source run of the reversing band `a`**: `a` of length `L`, the bands of `B` reversed and
marked when `a` is, the image line `img`. -/
def turnSysNC (T : System M) (a L : ℕ) (B : ℕ → Bool) (img : List ℕ) : System M :=
  (T.bands.mapIdx fun i bnd =>
    if i = a then (L, true, T.codeOf a) else if B i then (bnd.1, !bnd.2.1, T.codeOf a * bnd.2.2) else bnd, T.src, img)

section TurnSysN

variable {T : System M} {a L : ℕ} {B : ℕ → Bool} {img : List ℕ}

/-- The coded negative turn keeps the number of bands. -/
theorem length_turnSysNC : (turnSysNC T a L B img).bands.length = T.bands.length := by
  unfold turnSysNC
  simp [System.bands]

set_option backward.proofsInPublic true in
/-- The bands of the coded negative turn of the system. -/
theorem getElem_turnSysNC {i : ℕ} (hi : i < T.bands.length) :
    (turnSysNC T a L B img).bands[i]'(by rw [length_turnSysNC]; exact hi) =
      if i = a then (L, true, T.codeOf a) else if B i then (T.lenOf i, !T.revOf i, T.codeOf a * T.codeOf i)
      else (T.lenOf i, T.revOf i, T.codeOf i) := by
  unfold turnSysNC
  simp only [System.bands, List.getElem_mapIdx]
  rw [getElem_bandC T hi]

/-- The coded negative turn sets the length of band `a` to `L` and keeps the other lengths. -/
theorem lenOf_turnSysNC (ha : a < T.bands.length) (i : ℕ) :
    (turnSysNC T a L B img).lenOf i = if i = a then L else T.lenOf i := by
  by_cases hi : i < T.bands.length
  · rw [lenOf_eq_getElemC _ (by rw [length_turnSysNC]; exact hi), getElem_turnSysNC hi]
    split_ifs <;> rfl
  · have hia : i ≠ a := fun h => hi (h ▸ ha)
    rw [ite_eq_right hia]
    unfold System.lenOf
    rw [List.getElem?_eq_none (by rw [length_turnSysNC]; omega), List.getElem?_eq_none (by omega)]

/-- The reversal flags after the coded negative turn: band `a` becomes reversed, the bands selected
    by `B` have their flag flipped, and the others keep it. -/
theorem revOf_turnSysNC {i : ℕ} (hi : i < T.bands.length) :
    (turnSysNC T a L B img).revOf i = if i = a then true else if B i then !T.revOf i else T.revOf i := by
  rw [revOf_eq_getElemC _ (by rw [length_turnSysNC]; exact hi), getElem_turnSysNC hi]
  split_ifs <;> rfl

/-- The coded negative turn keeps the code of band `a`, replaces the code of each other band `i`
    with `B i` by `codeOf a * codeOf i`, and keeps the rest. -/
theorem codeOf_turnSysNC {i : ℕ} (hi : i < T.bands.length) :
    (turnSysNC T a L B img).codeOf i =
      if i = a then T.codeOf a else if B i then T.codeOf a * T.codeOf i else T.codeOf i := by
  rw [codeOf_eq_getElemC _ (by rw [length_turnSysNC]; exact hi), getElem_turnSysNC hi]
  split_ifs <;> rfl

end TurnSysN

/-- A coded reversing turn of band `a` by its full length with the trivial data leaves the system
    unchanged. -/
theorem turnSysNC_self {T : System M} {a : ℕ} (hra : T.revOf a = true) :
    turnSysNC T a (T.lenOf a) (fun _ => false) T.img = T := by
  refine Prod.ext ?_ rfl
  refine List.ext_getElem length_turnSysNC fun i h1 h2 => ?_
  rw [getElem_turnSysNC h2, getElem_bandC T h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hi
  · subst hi
    rw [hra]
  · rfl

/-- The record of a band moved before a reversing winner, read under its own code. -/
def turnRecN (T : System M) (c : ℕ) : CRecord M := .move (T.lenOf c) (T.srcStart c) (T.revOf c) (T.codeOf c)

/-- For a well-formed system whose last source band is `a`, the coded negative turn keeps the
    source start of every other source band. -/
theorem srcStart_turnSysNC {T : System M} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) {L : ℕ}
    {B : ℕ → Bool} {img : List ℕ} {c : ℕ} (hc : c ∈ T.src) (hca : c ≠ a) :
    (turnSysNC T a L B img).srcStart c = T.srcStart c := by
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
  rw [show (turnSysNC T a L B img).src = T.src from rfl, e, startOn_left _ [a] hc_l, startOn_left _ [a] hc_l]
  refine startOn_congr_all _ (fun j hj => ?_) c
  have hja : j ≠ a := fun h => haL (h ▸ hj)
  rw [lenOf_turnSysNC hal, ite_eq_right hja]

/-- **One step of a source run of a reversing winner**: the last image band `c`, shorter than `a`, is moved just
before `a`, reversed and marked when `a` is, and `a` is shortened by it. -/
theorem cstep_negturn {T : System M} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) {L : ℕ} {B : ℕ → Bool}
    {P X : List ℕ} {c : ℕ} (hnd : (P ++ a :: (X ++ [c])).Nodup) (hmem : ∀ x, x ∈ P ++ a :: (X ++ [c]) ↔ x ∈ T.src)
    (hBc : B c = false) (hlt : T.lenOf c < L) :
    cstep (turnSysNC T a L B (P ++ a :: (X ++ [c]))) =
      some (turnSysNC T a (L - T.lenOf c) (fun i => B i || decide (i = c)) (P ++ c :: a :: X), turnRecN T c) := by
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
  unfold cstep
  rw [show (turnSysNC T a L B (P ++ a :: (X ++ [c]))).src = T.src from rfl, ha,
    show (turnSysNC T a L B (P ++ a :: (X ++ [c]))).img = P ++ a :: (X ++ [c]) from rfl, himgL]
  simp only
  rw [ite_eq_right hca.symm, lenOf_turnSysNC hal, lenOf_turnSysNC hal, ite_eq_right hca, ite_eq_left rfl,
    ite_eq_left hlt, revOf_turnSysNC hal, ite_eq_left rfl, revOf_turnSysNC hcl, ite_eq_right hca, hBc, hdl,
    insertBefore_eq X haP, srcStart_turnSysNC hT ha hcS hca, codeOf_turnSysNC hal, codeOf_turnSysNC hcl]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_xor, hca, hBc]
  refine congrArg some (Prod.ext (Prod.ext ?_ rfl) rfl)
  refine List.ext_getElem (by simp [length_turnSysNC]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by rw [length_turnSysNC] at h2; exact h2
  rw [List.getElem_set, List.getElem_set, getElem_turnSysNC hi, getElem_turnSysNC hi]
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
theorem csteps_negturn {T : System M} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) :
    ∀ (U P V : List ℕ) (L : ℕ) (B : ℕ → Bool), (∀ u ∈ U, B u = false) → (P ++ a :: (V ++ U)).Nodup →
      (∀ x, x ∈ P ++ a :: (V ++ U) ↔ x ∈ T.src) → (U.map T.lenOf).sum < L →
      CSteps (turnSysNC T a L B (P ++ a :: (V ++ U))) (U.map (turnRecN T))
        (turnSysNC T a (L - (U.map T.lenOf).sum) (fun i => B i || decide (i ∈ U)) (P ++ U.reverse ++ a :: V)) := by
  intro U
  induction U using List.reverseRecOn with
  | nil =>
      intro P V L B _ _ _ _
      simp only [List.append_nil, List.reverse_nil, List.map_nil, List.sum_nil, Nat.sub_zero,
        List.not_mem_nil, decide_false, Bool.or_false]
      exact CSteps.refl _
  | append_singleton U' u ih =>
      intro P V L B hB hnd hmem hsum
      have hsum' : (U'.map T.lenOf).sum + T.lenOf u < L := by simpa using hsum
      have e1 : P ++ a :: (V ++ (U' ++ [u])) = P ++ a :: ((V ++ U') ++ [u]) := by simp
      rw [e1] at hnd
      have hmem1 : ∀ x, x ∈ P ++ a :: ((V ++ U') ++ [u]) ↔ x ∈ T.src := fun x => by rw [← e1]; exact hmem x
      have hstep := cstep_negturn (B := B) hT ha hnd hmem1 (hB u (by simp)) (show T.lenOf u < L by omega)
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
      have hfin : turnSysNC T a (L - T.lenOf u - (U'.map T.lenOf).sum)
            (fun i => (B i || decide (i = u)) || decide (i ∈ U')) ((P ++ [u]) ++ U'.reverse ++ a :: V) =
          turnSysNC T a (L - ((U' ++ [u]).map T.lenOf).sum) (fun i => B i || decide (i ∈ U' ++ [u]))
            (P ++ (U' ++ [u]).reverse ++ a :: V) := by
        have hfun : (fun i => (B i || decide (i = u)) || decide (i ∈ U')) = fun i => B i || decide (i ∈ U' ++ [u]) := by
          funext i
          by_cases h1 : i = u <;> by_cases h2 : i ∈ U' <;> simp [h1, h2, Bool.or_comm]
        rw [hfun, show L - T.lenOf u - (U'.map T.lenOf).sum = L - ((U' ++ [u]).map T.lenOf).sum by simp; omega]
        simp
      rw [← hfin, List.map_append, List.map_singleton]
      exact CSteps.step _ _ _ _ _ hstep hrest

/-! ## Image runs of a reversing winner -/

/-- **The system during an image run of the reversing band `b`**: `b` of length `L`, the bands of `B` reversed and
marked when `b` is, the source line `src`. -/
def turnSysNIC (T : System M) (b L : ℕ) (B : ℕ → Bool) (src : List ℕ) : System M :=
  (T.bands.mapIdx fun i bnd =>
    if i = b then (L, true, T.codeOf b) else if B i then (bnd.1, !bnd.2.1, bnd.2.2 * T.codeOf b) else bnd, src, T.img)

section TurnSysNI

variable {T : System M} {b L : ℕ} {B : ℕ → Bool} {src : List ℕ}

/-- The coded negative image turn keeps the number of bands. -/
theorem length_turnSysNIC : (turnSysNIC T b L B src).bands.length = T.bands.length := by
  unfold turnSysNIC
  simp [System.bands]

set_option backward.proofsInPublic true in
/-- The bands of the coded negative image turn of the system. -/
theorem getElem_turnSysNIC {i : ℕ} (hi : i < T.bands.length) :
    (turnSysNIC T b L B src).bands[i]'(by rw [length_turnSysNIC]; exact hi) =
      if i = b then (L, true, T.codeOf b) else if B i then (T.lenOf i, !T.revOf i, T.codeOf i * T.codeOf b)
      else (T.lenOf i, T.revOf i, T.codeOf i) := by
  unfold turnSysNIC
  simp only [System.bands, List.getElem_mapIdx]
  rw [getElem_bandC T hi]

/-- The coded negative image turn sets the length of band `b` to `L` and keeps the other lengths. -/
theorem lenOf_turnSysNIC (hb : b < T.bands.length) (i : ℕ) :
    (turnSysNIC T b L B src).lenOf i = if i = b then L else T.lenOf i := by
  by_cases hi : i < T.bands.length
  · rw [lenOf_eq_getElemC _ (by rw [length_turnSysNIC]; exact hi), getElem_turnSysNIC hi]
    split_ifs <;> rfl
  · have hib : i ≠ b := fun h => hi (h ▸ hb)
    rw [ite_eq_right hib]
    unfold System.lenOf
    rw [List.getElem?_eq_none (by rw [length_turnSysNIC]; omega), List.getElem?_eq_none (by omega)]

/-- The reversal flags after the coded negative image turn: band `b` becomes reversed, the bands
    selected by `B` have their flag flipped, and the others keep it. -/
theorem revOf_turnSysNIC {i : ℕ} (hi : i < T.bands.length) :
    (turnSysNIC T b L B src).revOf i = if i = b then true else if B i then !T.revOf i else T.revOf i := by
  rw [revOf_eq_getElemC _ (by rw [length_turnSysNIC]; exact hi), getElem_turnSysNIC hi]
  split_ifs <;> rfl

/-- The coded negative image turn keeps the code of band `b`, replaces the code of each other band
    `i` with `B i` by `codeOf i * codeOf b`, and keeps the rest. -/
theorem codeOf_turnSysNIC {i : ℕ} (hi : i < T.bands.length) :
    (turnSysNIC T b L B src).codeOf i =
      if i = b then T.codeOf b else if B i then T.codeOf i * T.codeOf b else T.codeOf i := by
  rw [codeOf_eq_getElemC _ (by rw [length_turnSysNIC]; exact hi), getElem_turnSysNIC hi]
  split_ifs <;> rfl

end TurnSysNI

/-- A coded reversing inverse turn of band `b` by its full length with the trivial data leaves the
    system unchanged. -/
theorem turnSysNIC_self {T : System M} {b : ℕ} (hrb : T.revOf b = true) :
    turnSysNIC T b (T.lenOf b) (fun _ => false) T.src = T := by
  refine Prod.ext ?_ rfl
  refine List.ext_getElem length_turnSysNIC fun i h1 h2 => ?_
  rw [getElem_turnSysNIC h2, getElem_bandC T h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hi
  · subst hi
    rw [hrb]
  · rfl

/-- **The moves of an image run of a reversing winner**, newest first: each reads, reversed, the slice starting at the
sum of `s0` and the lengths of the bands after it. -/
def negMovesIC (T : System M) (b s0 : ℕ) : List ℕ → List (CRecord M)
  | [] => []
  | u :: U => .move (T.lenOf u) (s0 + (U.map T.lenOf).sum) true (T.codeOf b) :: negMovesIC T b s0 U

/-- The coded negative image moves of `U ++ [u]` from `s0` are those of `U` from `s0 + T.lenOf u`,
    followed by the move of length `T.lenOf u` at `s0` with flag `true` and the code of `b`. -/
theorem negMovesIC_snoc (T : System M) (b u : ℕ) : ∀ (U : List ℕ) (s0 : ℕ),
    negMovesIC T b s0 (U ++ [u]) = negMovesIC T b (s0 + T.lenOf u) U ++ [.move (T.lenOf u) s0 true (T.codeOf b)]
  | [], s0 => by simp [negMovesIC]
  | x :: U, s0 => by
      rw [List.cons_append, negMovesIC, negMovesIC_snoc T b u U s0, negMovesIC, List.cons_append]
      have h : s0 + ((U ++ [u]).map T.lenOf).sum = s0 + T.lenOf u + (U.map T.lenOf).sum := by simp; omega
      rw [h]

/-- **One step of an image run of a reversing winner**: the last source band `d`, shorter than `b`, is moved just
before `b`, reversed and marked when `b` is, and `b` is shortened by it; the record reads the slice at the start of the
source of `b`, reversed. -/
theorem cstep_negturnI {T : System M} (hT : T.WF) {b : ℕ} (hb : T.img.getLast? = some b) {L : ℕ} {B : ℕ → Bool}
    {P X : List ℕ} {d : ℕ} (hnd : (P ++ b :: (X ++ [d])).Nodup) (hmem : ∀ x, x ∈ P ++ b :: (X ++ [d]) ↔ x ∈ T.src)
    (hBd : B d = false) (hlt : T.lenOf d < L) :
    cstep (turnSysNIC T b L B (P ++ b :: (X ++ [d]))) =
      some (turnSysNIC T b (L - T.lenOf d) (fun i => B i || decide (i = d)) (P ++ d :: b :: X),
        .move (T.lenOf d) ((P.map T.lenOf).sum) true (T.codeOf b)) := by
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
  have hst : (turnSysNIC T b L B (P ++ b :: (X ++ [d]))).srcStart b = (P.map T.lenOf).sum := by
    unfold System.srcStart
    rw [show (turnSysNIC T b L B (P ++ b :: (X ++ [d]))).src = P ++ b :: (X ++ [d]) from rfl, startOn_mid _ _ hbP]
    refine sum_map_congr _ fun j hj => ?_
    have hjb : j ≠ b := fun h => hbP (h ▸ hj)
    rw [lenOf_turnSysNIC hbl, ite_eq_right hjb]
  unfold cstep
  rw [show (turnSysNIC T b L B (P ++ b :: (X ++ [d]))).src = P ++ b :: (X ++ [d]) from rfl, hsrcL,
    show (turnSysNIC T b L B (P ++ b :: (X ++ [d]))).img = T.img from rfl, hb]
  simp only
  rw [ite_eq_right hdb, lenOf_turnSysNIC hbl, lenOf_turnSysNIC hbl, ite_eq_right hdb, ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_left hlt, revOf_turnSysNIC hbl, ite_eq_left rfl, revOf_turnSysNIC hdl,
    ite_eq_right hdb, hBd, hdrop, insertBefore_eq X hbP, hst, codeOf_turnSysNIC hbl, codeOf_turnSysNIC hdl]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_true, hdb, hBd, Nat.add_zero]
  refine congrArg some (Prod.ext (Prod.ext ?_ rfl) rfl)
  refine List.ext_getElem (by simp [length_turnSysNIC]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by rw [length_turnSysNIC] at h2; exact h2
  rw [List.getElem_set, List.getElem_set, getElem_turnSysNIC hi, getElem_turnSysNIC hi]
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
theorem csteps_negturnI {T : System M} (hT : T.WF) {b : ℕ} (hb : T.img.getLast? = some b) :
    ∀ (U P V : List ℕ) (L : ℕ) (B : ℕ → Bool), (∀ u ∈ U, B u = false) → (P ++ b :: (V ++ U)).Nodup →
      (∀ x, x ∈ P ++ b :: (V ++ U) ↔ x ∈ T.src) → (U.map T.lenOf).sum < L →
      CSteps (turnSysNIC T b L B (P ++ b :: (V ++ U))) (negMovesIC T b (P.map T.lenOf).sum U)
        (turnSysNIC T b (L - (U.map T.lenOf).sum) (fun i => B i || decide (i ∈ U)) (P ++ U.reverse ++ b :: V)) := by
  intro U
  induction U using List.reverseRecOn with
  | nil =>
      intro P V L B _ _ _ _
      simp only [List.append_nil, List.reverse_nil, List.map_nil, List.sum_nil, Nat.sub_zero,
        List.not_mem_nil, decide_false, Bool.or_false, negMovesIC]
      exact CSteps.refl _
  | append_singleton U' u ih =>
      intro P V L B hB hnd hmem hsum
      have hsum' : (U'.map T.lenOf).sum + T.lenOf u < L := by simpa using hsum
      have e1 : P ++ b :: (V ++ (U' ++ [u])) = P ++ b :: ((V ++ U') ++ [u]) := by simp
      rw [e1] at hnd
      have hmem1 : ∀ x, x ∈ P ++ b :: ((V ++ U') ++ [u]) ↔ x ∈ T.src := fun x => by rw [← e1]; exact hmem x
      have hstep := cstep_negturnI (B := B) hT hb hnd hmem1 (hB u (by simp)) (show T.lenOf u < L by omega)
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
      have hfin : turnSysNIC T b (L - T.lenOf u - (U'.map T.lenOf).sum)
            (fun i => (B i || decide (i = u)) || decide (i ∈ U')) ((P ++ [u]) ++ U'.reverse ++ b :: V) =
          turnSysNIC T b (L - ((U' ++ [u]).map T.lenOf).sum) (fun i => B i || decide (i ∈ U' ++ [u]))
            (P ++ (U' ++ [u]).reverse ++ b :: V) := by
        have hfun : (fun i => (B i || decide (i = u)) || decide (i ∈ U')) = fun i => B i || decide (i ∈ U' ++ [u]) := by
          funext i
          by_cases h1 : i = u <;> by_cases h2 : i ∈ U' <;> simp [h1, h2, Bool.or_comm]
        rw [hfun, show L - T.lenOf u - (U'.map T.lenOf).sum = L - ((U' ++ [u]).map T.lenOf).sum by simp; omega]
        simp
      have hrec : negMovesIC T b (P.map T.lenOf).sum (U' ++ [u]) =
          negMovesIC T b ((P ++ [u]).map T.lenOf).sum U' ++
            [.move (T.lenOf u) (P.map T.lenOf).sum true (T.codeOf b)] := by
        rw [negMovesIC_snoc]
        simp
      rw [← hfin, hrec]
      exact CSteps.step _ _ _ _ _ hstep hrest

end SymPlGH.Algorithm.Bands
