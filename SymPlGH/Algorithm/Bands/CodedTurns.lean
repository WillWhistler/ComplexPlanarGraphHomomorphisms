module

public import SymPlGH.Algorithm.Bands.CodedStep
public import SymPlGH.Algorithm.Bands.Turns

/-!
# Whole turns of the coded reduction

Section 14, a complete turn repeated `k` times reconstructed at once: the turns of `Turns.lean` with
codes in a monoid. While the last source band `a`, preserving order, is longer than the bands `C` after it on the image
line together, one turn moves every band of `C` just after `a` and multiplies its code by that of `a` on the left
(`csteps_turn`); `k` whole turns reach the bands of `C` coded by the `k`-th power of the code of `a` times their own,
their records reading the slices of the bands of `C` under these powers (`csteps_turns`). On the other line (image
turns) a moved band is multiplied by the code of the winner `b` on the right, and the records read consecutive slices
under the code of `b` (`csteps_turnsI`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {M : Type} [Monoid M]

/-! ## Finite sequences of steps -/

/-- **Steps of the coded reduction** from one system to another, with their records, newest first. -/
inductive CSteps : System M → List (CRecord M) → System M → Prop
  | refl (S : System M) : CSteps S [] S
  | step (S S' S'' : System M) (r : CRecord M) (rs : List (CRecord M)) :
      cstep S = some (S', r) → CSteps S' rs S'' → CSteps S (rs ++ [r]) S''

/-- Coded reduction step sequences compose, with the record lists concatenated. -/
theorem CSteps.trans {S S' S'' : System M} {rs rs' : List (CRecord M)} (h : CSteps S rs S')
    (h' : CSteps S' rs' S'') : CSteps S (rs' ++ rs) S'' := by
  induction h with
  | refl S => simpa using h'
  | step S S₁ S₂ r rs₁ h1 _ ih =>
      have := CSteps.step S S₁ S'' r (rs' ++ rs₁) h1 (ih h')
      simpa [List.append_assoc] using this

/-! ## The system during a source turn -/

/-- **The coded system during a source turn of the band `a`**: `a` of length `L` and keeping its order, every other band
`i` coded by the `cnt i`-th power of the code of `a` times its own, the image line `img`. -/
def turnSysC (T : System M) (a L : ℕ) (cnt : ℕ → ℕ) (img : List ℕ) : System M :=
  (T.bands.mapIdx fun i bnd => if i = a then (L, false, T.codeOf a) else (bnd.1, bnd.2.1, T.codeOf a ^ cnt i * bnd.2.2),
    T.src, img)

/-- A band of a coded system is its length, sign and code. -/
theorem getElem_bandC (T : System M) {i : ℕ} (hi : i < T.bands.length) :
    T.bands[i] = (T.lenOf i, T.revOf i, T.codeOf i) := by
  unfold System.lenOf System.revOf System.codeOf System.fnOf
  rw [List.getElem?_eq_getElem hi]
  rfl

/-- The length of a band is the first component of its entry. -/
theorem lenOf_eq_getElemC (T : System M) {i : ℕ} (hi : i < T.bands.length) : T.lenOf i = (T.bands[i]).1 := by
  rw [getElem_bandC T hi]

/-- The orientation of a band is the second component of its entry. -/
theorem revOf_eq_getElemC (T : System M) {i : ℕ} (hi : i < T.bands.length) : T.revOf i = (T.bands[i]).2.1 := by
  rw [getElem_bandC T hi]

/-- The code of a band is the third component of its entry. -/
theorem codeOf_eq_getElemC (T : System M) {i : ℕ} (hi : i < T.bands.length) : T.codeOf i = (T.bands[i]).2.2 := by
  rw [getElem_bandC T hi]

section TurnSysC

variable {T : System M} {a L : ℕ} {cnt : ℕ → ℕ} {img : List ℕ}

/-- The coded turn keeps the number of bands. -/
theorem length_turnSysC : (turnSysC T a L cnt img).bands.length = T.bands.length := by
  unfold turnSysC
  simp [System.bands]

set_option backward.proofsInPublic true in
/-- After the coded turn, band `a` is the entry `(L, false, T.codeOf a)`, and every other band `i`
    keeps its length and orientation and has code `T.codeOf a ^ cnt i * T.codeOf i`. -/
theorem getElem_turnSysC {i : ℕ} (hi : i < T.bands.length) :
    (turnSysC T a L cnt img).bands[i]'(by rw [length_turnSysC]; exact hi) =
      if i = a then (L, false, T.codeOf a) else (T.lenOf i, T.revOf i, T.codeOf a ^ cnt i * T.codeOf i) := by
  unfold turnSysC
  simp only [System.bands, List.getElem_mapIdx]
  rw [getElem_bandC T hi]

/-- The coded turn sets the length of band `a` to `L` and keeps the other lengths. -/
theorem lenOf_turnSysC (ha : a < T.bands.length) (i : ℕ) :
    (turnSysC T a L cnt img).lenOf i = if i = a then L else T.lenOf i := by
  by_cases hi : i < T.bands.length
  · rw [lenOf_eq_getElemC _ (by rw [length_turnSysC]; exact hi), getElem_turnSysC hi]
    split_ifs <;> rfl
  · have hia : i ≠ a := fun h => hi (h ▸ ha)
    rw [ite_eq_right hia]
    unfold System.lenOf
    rw [List.getElem?_eq_none (by rw [length_turnSysC]; omega), List.getElem?_eq_none (by omega)]

/-- The coded turn makes band `a` unreversed and keeps the other reversal flags. -/
theorem revOf_turnSysC (ha : a < T.bands.length) (i : ℕ) :
    (turnSysC T a L cnt img).revOf i = if i = a then false else T.revOf i := by
  by_cases hi : i < T.bands.length
  · rw [revOf_eq_getElemC _ (by rw [length_turnSysC]; exact hi), getElem_turnSysC hi]
    split_ifs <;> rfl
  · have hia : i ≠ a := fun h => hi (h ▸ ha)
    rw [ite_eq_right hia]
    unfold System.revOf
    rw [List.getElem?_eq_none (by rw [length_turnSysC]; omega), List.getElem?_eq_none (by omega)]

/-- After the coded turn of band `a`, band `a` keeps its code and every other band `i` has code
    `T.codeOf a ^ cnt i * T.codeOf i`. -/
theorem codeOf_turnSysC {i : ℕ} (hi : i < T.bands.length) :
    (turnSysC T a L cnt img).codeOf i = if i = a then T.codeOf a else T.codeOf a ^ cnt i * T.codeOf i := by
  rw [codeOf_eq_getElemC _ (by rw [length_turnSysC]; exact hi), getElem_turnSysC hi]
  split_ifs <;> rfl

end TurnSysC

/-- The system is its own turn system at the start. -/
theorem turnSysC_self {T : System M} {a : ℕ} (hra : T.revOf a = false) :
    turnSysC T a (T.lenOf a) (fun _ => 0) T.img = T := by
  refine Prod.ext ?_ rfl
  refine List.ext_getElem length_turnSysC fun i h1 h2 => ?_
  rw [getElem_turnSysC h2, getElem_bandC T h2]
  split_ifs with hi
  · subst hi
    rw [hra]
  · rw [pow_zero, one_mul]

/-- The start of a band before the last band of the source line does not depend on the length of the last band. -/
theorem srcStart_turnSysC {T : System M} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) {L : ℕ}
    {cnt : ℕ → ℕ} {img : List ℕ} {c : ℕ} (hc : c ∈ T.src) (hca : c ≠ a) :
    (turnSysC T a L cnt img).srcStart c = T.srcStart c := by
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
  rw [show (turnSysC T a L cnt img).src = T.src from rfl, e, startOn_left _ [a] hc_l, startOn_left _ [a] hc_l]
  refine startOn_congr_all _ (fun j hj => ?_) c
  have hja : j ≠ a := fun h => haL (h ▸ hj)
  rw [lenOf_turnSysC hal, ite_eq_right hja]

/-! ## Source turns -/

/-- The record of a band moved after the winner `a` of a source turn, read under its code multiplied `j` times by the
code of `a`. -/
def turnRecC (T : System M) (a j c : ℕ) : CRecord M :=
  .move (T.lenOf c) (T.srcStart c) (T.revOf c) (T.codeOf a ^ j * T.codeOf c)

/-- **One step of a source turn**: the last image band `c`, shorter than `a`, is moved just after `a`, its code
multiplied by that of `a`, and `a` is shortened by it. -/
theorem cstep_turn {T : System M} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) {L : ℕ} {cnt : ℕ → ℕ}
    {P X : List ℕ} {c : ℕ} (hnd : (P ++ a :: (X ++ [c])).Nodup) (hmem : ∀ x, x ∈ P ++ a :: (X ++ [c]) ↔ x ∈ T.src)
    (hlt : T.lenOf c < L) :
    cstep (turnSysC T a L cnt (P ++ a :: (X ++ [c]))) =
      some (turnSysC T a (L - T.lenOf c) (fun i => cnt i + if i = c then 1 else 0) (P ++ a :: c :: X),
        turnRecC T a (cnt c) c) := by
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
  rw [show (turnSysC T a L cnt (P ++ a :: (X ++ [c]))).src = T.src from rfl, ha,
    show (turnSysC T a L cnt (P ++ a :: (X ++ [c]))).img = P ++ a :: (X ++ [c]) from rfl, himgL]
  simp only
  rw [ite_eq_right hca.symm, lenOf_turnSysC hal, lenOf_turnSysC hal, ite_eq_right hca, ite_eq_left rfl,
    ite_eq_left hlt, revOf_turnSysC hal, ite_eq_left rfl, revOf_turnSysC hal, ite_eq_right hca]
  rw [hdl, insertAfter_eq X haP, srcStart_turnSysC hT ha hcS hca, codeOf_turnSysC hal, codeOf_turnSysC hcl]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, hca, turnRecC]
  refine congrArg some (Prod.ext (Prod.ext ?_ rfl) rfl)
  refine List.ext_getElem (by simp [length_turnSysC]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by rw [length_turnSysC] at h2; exact h2
  rw [List.getElem_set, List.getElem_set, getElem_turnSysC hi, getElem_turnSysC hi]
  by_cases hic : i = c
  · subst hic
    simp only [↓reduceIte, hca, pow_succ', mul_assoc]
  · by_cases hia : i = a
    · subst hia
      rw [ite_eq_right hca]
      simp only [↓reduceIte]
    · simp only [Ne.symm hic, Ne.symm hia, hia, ↓reduceIte, hic, Nat.add_zero]

/-- **The rest of a source turn**: the bands `U` at the end of the image line are moved, from the last, just after
`a`, each coded by the code of `a` once more. -/
theorem csteps_turn {T : System M} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) {P : List ℕ} :
    ∀ (U V : List ℕ) (L : ℕ) (cnt : ℕ → ℕ), (P ++ a :: (V ++ U)).Nodup →
      (∀ x, x ∈ P ++ a :: (V ++ U) ↔ x ∈ T.src) → (U.map T.lenOf).sum < L →
      CSteps (turnSysC T a L cnt (P ++ a :: (V ++ U))) (U.map fun c => turnRecC T a (cnt c) c)
        (turnSysC T a (L - (U.map T.lenOf).sum) (fun i => cnt i + if i ∈ U then 1 else 0) (P ++ a :: (U ++ V))) := by
  intro U
  induction U using List.reverseRecOn with
  | nil =>
      intro V L cnt _ _ _
      simp only [List.append_nil, List.nil_append, List.map_nil, List.sum_nil, Nat.sub_zero, List.not_mem_nil,
        ↓reduceIte, Nat.add_zero]
      exact CSteps.refl _
  | append_singleton U' u ih =>
      intro V L cnt hnd hmem hsum
      have hsum' : (U'.map T.lenOf).sum + T.lenOf u < L := by simpa using hsum
      have e1 : P ++ a :: (V ++ (U' ++ [u])) = P ++ a :: ((V ++ U') ++ [u]) := by simp
      rw [e1] at hnd
      have hmem1 : ∀ x, x ∈ P ++ a :: ((V ++ U') ++ [u]) ↔ x ∈ T.src := fun x => by rw [← e1]; exact hmem x
      have hstep := cstep_turn (cnt := cnt) hT ha hnd hmem1 (show T.lenOf u < L by omega)
      have hperm := perm_turn P V U' a u
      rw [e1] at hperm
      have hnd' := hperm.nodup_iff.mpr hnd
      have hmem' : ∀ x, x ∈ P ++ a :: ((u :: V) ++ U') ↔ x ∈ T.src := fun x => hperm.mem_iff.trans (hmem1 x)
      have hrest := ih (u :: V) (L - T.lenOf u) (fun i => cnt i + if i = u then 1 else 0) hnd' hmem' (by omega)
      have huU : u ∉ U' := by
        have := (List.nodup_append.mp hnd).2.1
        rw [List.nodup_cons, List.nodup_append] at this
        intro h
        exact this.2.2.2 u (List.mem_append_right V h) u (List.mem_singleton_self u) rfl
      rw [e1]
      have hfin : turnSysC T a (L - T.lenOf u - (U'.map T.lenOf).sum)
            (fun i => (cnt i + if i = u then 1 else 0) + if i ∈ U' then 1 else 0) (P ++ a :: (U' ++ u :: V)) =
          turnSysC T a (L - ((U' ++ [u]).map T.lenOf).sum) (fun i => cnt i + if i ∈ U' ++ [u] then 1 else 0)
            (P ++ a :: ((U' ++ [u]) ++ V)) := by
        have hfun : (fun i => (cnt i + if i = u then 1 else 0) + if i ∈ U' then 1 else 0) =
            fun i => cnt i + if i ∈ U' ++ [u] then 1 else 0 := by
          funext i
          by_cases h1 : i = u
          · subst h1
            simp [huU]
          · by_cases h2 : i ∈ U' <;> simp [h1, h2]
        rw [hfun, show L - T.lenOf u - (U'.map T.lenOf).sum = L - ((U' ++ [u]).map T.lenOf).sum by simp; omega]
        simp
      have hrecs : (U'.map fun c => turnRecC T a ((fun i => cnt i + if i = u then 1 else 0) c) c) =
          U'.map fun c => turnRecC T a (cnt c) c :=
        List.map_congr_left fun c hc => by
          have hcu : c ≠ u := fun h => huU (h ▸ hc)
          simp [hcu]
      rw [← hfin, List.map_append, List.map_singleton]
      rw [hrecs] at hrest
      exact CSteps.step _ _ _ _ _ hstep (by simpa using hrest)

/-- **The records of `k` whole source turns**, newest first: the turn `j` reads the slices of the bands of `C` under
their codes multiplied `j` times by the code of the winner. -/
def turnRecsC (T : System M) (a : ℕ) (C : List ℕ) : ℕ → List (CRecord M)
  | 0 => []
  | k + 1 => (C.map fun c => turnRecC T a k c) ++ turnRecsC T a C k

/-- **Whole source turns**: `k` turns of the last source band `a`, preserving order and longer than `k` times the sum
of the bands after it on the image line, reach `a` shortened by that and those bands coded by the `k`-th power of the
code of `a` times their own. -/
theorem csteps_turns {T : System M} (hT : T.WF) {a : ℕ} (ha : T.src.getLast? = some a) (hra : T.revOf a = false)
    {P C : List ℕ} (himg : T.img = P ++ a :: C) :
    ∀ k, k * (C.map T.lenOf).sum < T.lenOf a →
      CSteps T (turnRecsC T a C k)
        (turnSysC T a (T.lenOf a - k * (C.map T.lenOf).sum) (fun i => if i ∈ C then k else 0) T.img)
  | 0, _ => by
      simp only [turnRecsC, Nat.zero_mul, Nat.sub_zero, ite_self]
      rw [turnSysC_self hra]
      exact CSteps.refl T
  | k + 1, hk => by
      have ih := csteps_turns hT ha hra himg k (by rw [Nat.succ_mul] at hk; omega)
      have hnd : (P ++ a :: ([] ++ C)).Nodup := by rw [List.nil_append, ← himg]; exact hT.img_nodup
      have hmem : ∀ x, x ∈ P ++ a :: ([] ++ C) ↔ x ∈ T.src := fun x => by
        rw [List.nil_append, ← himg]; exact hT.mem_img
      have hturn := csteps_turn hT ha C [] (T.lenOf a - k * (C.map T.lenOf).sum)
        (fun i => if i ∈ C then k else 0) hnd hmem (by rw [Nat.succ_mul] at hk; omega)
      rw [List.nil_append, ← himg, List.append_nil, ← himg] at hturn
      have hfin : turnSysC T a (T.lenOf a - k * (C.map T.lenOf).sum - (C.map T.lenOf).sum)
            (fun i => (if i ∈ C then k else 0) + if i ∈ C then 1 else 0) T.img =
          turnSysC T a (T.lenOf a - (k + 1) * (C.map T.lenOf).sum) (fun i => if i ∈ C then k + 1 else 0) T.img := by
        have hfun : (fun i => (if i ∈ C then k else 0) + if i ∈ C then 1 else 0) =
            fun i => if i ∈ C then k + 1 else 0 := by
          funext i
          by_cases h : i ∈ C <;> simp [h]
        rw [hfun, Nat.succ_mul, Nat.sub_sub]
      have hrecs : (C.map fun c => turnRecC T a ((fun i => if i ∈ C then k else 0) c) c) =
          C.map fun c => turnRecC T a k c :=
        List.map_congr_left fun c hc => by simp [hc]
      rw [← hfin, turnRecsC]
      rw [hrecs] at hturn
      exact ih.trans hturn

/-! ## Image turns -/

/-- **The coded system during an image turn of the band `b`**: `b` of length `L` and keeping its order, every other
band `i` coded by its own code times the `cnt i`-th power of the code of `b`, the source line `src`. -/
def turnSysCI (T : System M) (b L : ℕ) (cnt : ℕ → ℕ) (src : List ℕ) : System M :=
  (T.bands.mapIdx fun i bnd => if i = b then (L, false, T.codeOf b) else (bnd.1, bnd.2.1, bnd.2.2 * T.codeOf b ^ cnt i),
    src, T.img)

section TurnSysCI

variable {T : System M} {b L : ℕ} {cnt : ℕ → ℕ} {src : List ℕ}

/-- The coded image turn keeps the number of bands. -/
theorem length_turnSysCI : (turnSysCI T b L cnt src).bands.length = T.bands.length := by
  unfold turnSysCI
  simp [System.bands]

set_option backward.proofsInPublic true in
/-- After the coded image turn, band `b` is the entry `(L, false, T.codeOf b)`, and every other
    band `i` keeps its length and orientation and has code `T.codeOf i * T.codeOf b ^ cnt i`. -/
theorem getElem_turnSysCI {i : ℕ} (hi : i < T.bands.length) :
    (turnSysCI T b L cnt src).bands[i]'(by rw [length_turnSysCI]; exact hi) =
      if i = b then (L, false, T.codeOf b) else (T.lenOf i, T.revOf i, T.codeOf i * T.codeOf b ^ cnt i) := by
  unfold turnSysCI
  simp only [System.bands, List.getElem_mapIdx]
  rw [getElem_bandC T hi]

/-- The coded image turn sets the length of band `b` to `L` and keeps the other lengths. -/
theorem lenOf_turnSysCI (hb : b < T.bands.length) (i : ℕ) :
    (turnSysCI T b L cnt src).lenOf i = if i = b then L else T.lenOf i := by
  by_cases hi : i < T.bands.length
  · rw [lenOf_eq_getElemC _ (by rw [length_turnSysCI]; exact hi), getElem_turnSysCI hi]
    split_ifs <;> rfl
  · have hib : i ≠ b := fun h => hi (h ▸ hb)
    rw [ite_eq_right hib]
    unfold System.lenOf
    rw [List.getElem?_eq_none (by rw [length_turnSysCI]; omega), List.getElem?_eq_none (by omega)]

/-- The coded image turn makes band `b` unreversed and keeps the other reversal flags. -/
theorem revOf_turnSysCI (hb : b < T.bands.length) (i : ℕ) :
    (turnSysCI T b L cnt src).revOf i = if i = b then false else T.revOf i := by
  by_cases hi : i < T.bands.length
  · rw [revOf_eq_getElemC _ (by rw [length_turnSysCI]; exact hi), getElem_turnSysCI hi]
    split_ifs <;> rfl
  · have hib : i ≠ b := fun h => hi (h ▸ hb)
    rw [ite_eq_right hib]
    unfold System.revOf
    rw [List.getElem?_eq_none (by rw [length_turnSysCI]; omega), List.getElem?_eq_none (by omega)]

/-- The codes after the coded image turn of the system. -/
theorem codeOf_turnSysCI {i : ℕ} (hi : i < T.bands.length) :
    (turnSysCI T b L cnt src).codeOf i = if i = b then T.codeOf b else T.codeOf i * T.codeOf b ^ cnt i := by
  rw [codeOf_eq_getElemC _ (by rw [length_turnSysCI]; exact hi), getElem_turnSysCI hi]
  split_ifs <;> rfl

end TurnSysCI

/-- The coded image turn of an unreversed band with its own length, zero counts and the original
    source is the identity. -/
theorem turnSysCI_self {T : System M} {b : ℕ} (hrb : T.revOf b = false) :
    turnSysCI T b (T.lenOf b) (fun _ => 0) T.src = T := by
  refine Prod.ext ?_ rfl
  refine List.ext_getElem length_turnSysCI fun i h1 h2 => ?_
  rw [getElem_turnSysCI h2, getElem_bandC T h2]
  split_ifs with hi
  · subst hi
    rw [hrb]
  · rw [pow_zero, mul_one]

/-- **Moves reading consecutive slices** from `st` under the code of the winner `b`, the bands of a list in order. -/
def consecMovesC (T : System M) (b : ℕ) : ℕ → List ℕ → List (CRecord M)
  | _, [] => []
  | st, d :: D => .move (T.lenOf d) st false (T.codeOf b) :: consecMovesC T b (st + T.lenOf d) D

/-- The coded consecutive moves of `D ++ [d]` from `st` are those of `D`, followed by the move of
    length `T.lenOf d` at `st` plus the total length of `D`, with flag `false` and the code of `b`. -/
theorem consecMovesC_snoc (T : System M) (b d : ℕ) : ∀ (D : List ℕ) (st : ℕ),
    consecMovesC T b st (D ++ [d]) =
      consecMovesC T b st D ++ [.move (T.lenOf d) (st + (D.map T.lenOf).sum) false (T.codeOf b)]
  | [], st => by simp [consecMovesC]
  | x :: D, st => by
      simp only [List.cons_append, consecMovesC, List.map_cons, List.sum_cons,
        consecMovesC_snoc T b d D (st + T.lenOf x), List.cons_append, Nat.add_assoc]

/-- **One step of an image turn**: the last source band `d`, shorter than `b`, is moved just after `b`, its code
multiplied by that of `b` on the right, and `b` is shortened by it; the record reads the end of the source of `b` under
the code of `b`. -/
theorem cstep_turnI {T : System M} (hT : T.WF) {b : ℕ} (hb : T.img.getLast? = some b) {L : ℕ} {cnt : ℕ → ℕ}
    {P X : List ℕ} {d : ℕ} (hnd : (P ++ b :: (X ++ [d])).Nodup) (hmem : ∀ x, x ∈ P ++ b :: (X ++ [d]) ↔ x ∈ T.src)
    (hlt : T.lenOf d < L) :
    cstep (turnSysCI T b L cnt (P ++ b :: (X ++ [d]))) =
      some (turnSysCI T b (L - T.lenOf d) (fun i => cnt i + if i = d then 1 else 0) (P ++ b :: d :: X),
        .move (T.lenOf d) ((P.map T.lenOf).sum + (L - T.lenOf d)) false (T.codeOf b)) := by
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
  have hst : (turnSysCI T b L cnt (P ++ b :: (X ++ [d]))).srcStart b = (P.map T.lenOf).sum := by
    unfold System.srcStart
    rw [show (turnSysCI T b L cnt (P ++ b :: (X ++ [d]))).src = P ++ b :: (X ++ [d]) from rfl, startOn_mid _ _ hbP]
    refine sum_map_congr _ fun j hj => ?_
    have hjb : j ≠ b := fun h => hbP (h ▸ hj)
    rw [lenOf_turnSysCI hbl, ite_eq_right hjb]
  unfold cstep
  rw [show (turnSysCI T b L cnt (P ++ b :: (X ++ [d]))).src = P ++ b :: (X ++ [d]) from rfl, hsrcL,
    show (turnSysCI T b L cnt (P ++ b :: (X ++ [d]))).img = T.img from rfl, hb]
  simp only
  rw [ite_eq_right hdb, lenOf_turnSysCI hbl, lenOf_turnSysCI hbl, ite_eq_right hdb, ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_left hlt, revOf_turnSysCI hbl, ite_eq_left rfl, revOf_turnSysCI hbl,
    ite_eq_right hdb, hdrop, insertAfter_eq X hbP, hst, codeOf_turnSysCI hbl, codeOf_turnSysCI hdl]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, hdb]
  refine congrArg some (Prod.ext (Prod.ext ?_ rfl) rfl)
  refine List.ext_getElem (by simp [length_turnSysCI]) fun i h1 h2 => ?_
  have hi : i < T.bands.length := by rw [length_turnSysCI] at h2; exact h2
  rw [List.getElem_set, List.getElem_set, getElem_turnSysCI hi, getElem_turnSysCI hi]
  by_cases hid : i = d
  · subst hid
    simp only [↓reduceIte, hdb, pow_succ, mul_assoc]
  · by_cases hib : i = b
    · subst hib
      rw [ite_eq_right hdb]
      simp only [↓reduceIte]
    · simp only [Ne.symm hid, Ne.symm hib, hib, ↓reduceIte, hid, Nat.add_zero]

/-- **The rest of an image turn**: the bands `U` at the end of the source line are moved, from the last, just after
`b`, each coded by the code of `b` once more on the right; the records read consecutive slices ending at the end of
the source of `b`. -/
theorem csteps_turnI {T : System M} (hT : T.WF) {b : ℕ} (hb : T.img.getLast? = some b) {P : List ℕ} :
    ∀ (U V : List ℕ) (L : ℕ) (cnt : ℕ → ℕ), (P ++ b :: (V ++ U)).Nodup →
      (∀ x, x ∈ P ++ b :: (V ++ U) ↔ x ∈ T.src) → (U.map T.lenOf).sum < L →
      CSteps (turnSysCI T b L cnt (P ++ b :: (V ++ U)))
        (consecMovesC T b ((P.map T.lenOf).sum + (L - (U.map T.lenOf).sum)) U)
        (turnSysCI T b (L - (U.map T.lenOf).sum) (fun i => cnt i + if i ∈ U then 1 else 0) (P ++ b :: (U ++ V))) := by
  intro U
  induction U using List.reverseRecOn with
  | nil =>
      intro V L cnt _ _ _
      simp only [List.append_nil, List.nil_append, List.map_nil, List.sum_nil, Nat.sub_zero, List.not_mem_nil,
        ↓reduceIte, Nat.add_zero, consecMovesC]
      exact CSteps.refl _
  | append_singleton U' u ih =>
      intro V L cnt hnd hmem hsum
      have hsum' : (U'.map T.lenOf).sum + T.lenOf u < L := by simpa using hsum
      have e1 : P ++ b :: (V ++ (U' ++ [u])) = P ++ b :: ((V ++ U') ++ [u]) := by simp
      rw [e1] at hnd
      have hmem1 : ∀ x, x ∈ P ++ b :: ((V ++ U') ++ [u]) ↔ x ∈ T.src := fun x => by rw [← e1]; exact hmem x
      have hstep := cstep_turnI (cnt := cnt) hT hb hnd hmem1 (show T.lenOf u < L by omega)
      have hperm := perm_turnI P V U' b u
      rw [e1] at hperm
      have hnd' := hperm.nodup_iff.mpr hnd
      have hmem' : ∀ x, x ∈ P ++ b :: ((u :: V) ++ U') ↔ x ∈ T.src := fun x => hperm.mem_iff.trans (hmem1 x)
      have hrest := ih (u :: V) (L - T.lenOf u) (fun i => cnt i + if i = u then 1 else 0) hnd' hmem' (by omega)
      have huU : u ∉ U' := by
        have := (List.nodup_append.mp hnd).2.1
        rw [List.nodup_cons, List.nodup_append] at this
        intro h
        exact this.2.2.2 u (List.mem_append_right V h) u (List.mem_singleton_self u) rfl
      rw [e1]
      have hfin : turnSysCI T b (L - T.lenOf u - (U'.map T.lenOf).sum)
            (fun i => (cnt i + if i = u then 1 else 0) + if i ∈ U' then 1 else 0) (P ++ b :: (U' ++ u :: V)) =
          turnSysCI T b (L - ((U' ++ [u]).map T.lenOf).sum) (fun i => cnt i + if i ∈ U' ++ [u] then 1 else 0)
            (P ++ b :: ((U' ++ [u]) ++ V)) := by
        have hfun : (fun i => (cnt i + if i = u then 1 else 0) + if i ∈ U' then 1 else 0) =
            fun i => cnt i + if i ∈ U' ++ [u] then 1 else 0 := by
          funext i
          by_cases h1 : i = u
          · subst h1
            simp [huU]
          · by_cases h2 : i ∈ U' <;> simp [h1, h2]
        rw [hfun, show L - T.lenOf u - (U'.map T.lenOf).sum = L - ((U' ++ [u]).map T.lenOf).sum by simp; omega]
        simp
      have hrec : consecMovesC T b ((P.map T.lenOf).sum + (L - ((U' ++ [u]).map T.lenOf).sum)) (U' ++ [u]) =
          consecMovesC T b ((P.map T.lenOf).sum + (L - T.lenOf u - (U'.map T.lenOf).sum)) U' ++
            [.move (T.lenOf u) ((P.map T.lenOf).sum + (L - T.lenOf u)) false (T.codeOf b)] := by
        rw [consecMovesC_snoc,
          show L - ((U' ++ [u]).map T.lenOf).sum = L - T.lenOf u - (U'.map T.lenOf).sum by simp; omega]
        congr 3
        omega
      rw [← hfin, hrec]
      exact CSteps.step _ _ _ _ _ hstep (by simpa using hrest)

/-- **The records of `k` whole image turns**, newest first. -/
def turnRecsCI (T : System M) (b s0 Lb sum : ℕ) (D : List ℕ) : ℕ → List (CRecord M)
  | 0 => []
  | k + 1 => consecMovesC T b (s0 + (Lb - (k + 1) * sum)) D ++ turnRecsCI T b s0 Lb sum D k

/-- **Whole image turns**: `k` turns of the last image band `b`, preserving order and longer than `k` times the sum of
the bands after it on the source line, reach `b` shortened by that and those bands coded by their own code times the
`k`-th power of the code of `b`. -/
theorem csteps_turnsI {T : System M} (hT : T.WF) {b : ℕ} (hb : T.img.getLast? = some b) (hrb : T.revOf b = false)
    {P D : List ℕ} (hsrc : T.src = P ++ b :: D) :
    ∀ k, k * (D.map T.lenOf).sum < T.lenOf b →
      CSteps T (turnRecsCI T b (P.map T.lenOf).sum (T.lenOf b) (D.map T.lenOf).sum D k)
        (turnSysCI T b (T.lenOf b - k * (D.map T.lenOf).sum) (fun i => if i ∈ D then k else 0) T.src)
  | 0, _ => by
      simp only [turnRecsCI, Nat.zero_mul, Nat.sub_zero, ite_self]
      rw [turnSysCI_self hrb]
      exact CSteps.refl T
  | k + 1, hk => by
      have ih := csteps_turnsI hT hb hrb hsrc k (by rw [Nat.succ_mul] at hk; omega)
      have hnd : (P ++ b :: ([] ++ D)).Nodup := by rw [List.nil_append, ← hsrc]; exact hT.nodup
      have hmem : ∀ x, x ∈ P ++ b :: ([] ++ D) ↔ x ∈ T.src := fun x => by rw [List.nil_append, ← hsrc]
      have hturn := csteps_turnI hT hb D [] (T.lenOf b - k * (D.map T.lenOf).sum)
        (fun i => if i ∈ D then k else 0) hnd hmem (by rw [Nat.succ_mul] at hk; omega)
      rw [List.nil_append, ← hsrc, List.append_nil, ← hsrc] at hturn
      have hfin : turnSysCI T b (T.lenOf b - k * (D.map T.lenOf).sum - (D.map T.lenOf).sum)
            (fun i => (if i ∈ D then k else 0) + if i ∈ D then 1 else 0) T.src =
          turnSysCI T b (T.lenOf b - (k + 1) * (D.map T.lenOf).sum) (fun i => if i ∈ D then k + 1 else 0) T.src := by
        have hfun : (fun i => (if i ∈ D then k else 0) + if i ∈ D then 1 else 0) =
            fun i => if i ∈ D then k + 1 else 0 := by
          funext i
          by_cases h : i ∈ D <;> simp [h]
        rw [hfun, Nat.succ_mul, Nat.sub_sub]
      rw [← hfin]
      have hst : (P.map T.lenOf).sum + (T.lenOf b - k * (D.map T.lenOf).sum - (D.map T.lenOf).sum) =
          (P.map T.lenOf).sum + (T.lenOf b - (k + 1) * (D.map T.lenOf).sum) := by
        rw [Nat.succ_mul, Nat.sub_sub]
      rw [hst] at hturn
      exact ih.trans hturn

end SymPlGH.Algorithm.Bands
