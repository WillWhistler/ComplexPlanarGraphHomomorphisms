module

public import SymPlGH.Even.Direct.CircleOrbitModels
public import SymPlGH.Algorithm.Bands.FirstOcc
public import SymPlGH.Algorithm.Bands.Matching

/-!
# The numbers of the doubled ends off the rails of a recipe

Lemma 14.37 with the interval calculation on the doubled ends: the physical
rails are deleted first. The letters of a recipe off the rails are numbered in the order of its words and of the
letters in each word (`Expr.retained`); the letters of one word off the rails get consecutive numbers, from the number
of letters off the rails in the earlier words (`Expr.retBefore`). An end `(x, b)` gets the number of `x`, plus `R` for
`b = true`, `R` the number of letters off the rails (`Expr.endCoord`); a state `(e, u)` of the doubled ends adds `2R`
for `u = true` (`Expr.stateCoord`).

* `Expr.idxOf_retained`: the number of a letter off the rails at `(w, j)` is `retBefore w j`;
* `Expr.stateCoord_lt`, `Expr.stateCoord_inj`, `Expr.exists_stateCoord`: the states off the rails are numbered
  `0, …, 4R − 1` one to one;
* `Expr.exists_retained_of_retBefore`: the numbers between `retBefore w a` and `retBefore w b` are the numbers of the
  letters off the rails of the word at `w` between `a` and `b`;
* `Expr.capLetters_coords`: the read cap letters are numbered by blocks, one per cap word (`Expr.capBlocks`), and the
  letter of a number is read back by `Expr.retainedAt`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

/-! ## Counting along prefixes -/

section Prefix

variable {α : Type} (P : α → Bool)

/-- Counting over a prefix one longer adds the count of the new entry. -/
theorem countProgram_take_succ_of_lt (L : List α) {j : ℕ} (hj : j < L.length) :
    (L.take (j + 1)).countP P = (L.take j).countP P + if P L[j] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.countP_append]
  simp only [Option.toList_some, List.countP_cons, List.countP_nil, Nat.zero_add]

/-- Counting over a prefix is monotone in its length. -/
theorem countProgram_take_mono (L : List α) {a b : ℕ} (h : a ≤ b) : (L.take a).countP P ≤ (L.take b).countP P :=
  (List.take_sublist_take_left h).countP_le

/-- **Selection along a prefix**: a count between the counts at `a` and at `b` is the count before a place in
`[a, b)` satisfying the predicate. -/
theorem exists_countP_take (L : List α) {a k : ℕ} : ∀ b, (L.take a).countP P ≤ k → k < (L.take b).countP P →
    ∃ j, a ≤ j ∧ j < b ∧ ∃ hj : j < L.length, P L[j] = true ∧ (L.take j).countP P = k
  | 0, _, h2 => by simp at h2
  | b + 1, h1, h2 => by
      by_cases hk : k < (L.take b).countP P
      · obtain ⟨j, hj1, hj2, hj⟩ := exists_countP_take L b h1 hk
        exact ⟨j, hj1, by omega, hj⟩
      · have hb : b < L.length := by
          by_contra hb
          rw [List.take_of_length_le (by omega : L.length ≤ b + 1), ← List.take_of_length_le (by omega : L.length ≤ b)]
            at h2
          exact hk h2
        rw [countProgram_take_succ_of_lt P L hb] at h2
        have hPb : P L[b] = true := by
          by_contra hP
          simp only [hP, ↓reduceIte, Nat.add_zero] at h2
          exact hk h2
        simp only [hPb, ↓reduceIte] at h2
        refine ⟨b, ?_, by omega, hb, hPb, by omega⟩
        by_contra hab
        have := countProgram_take_mono P L (show b + 1 ≤ a by omega)
        rw [countProgram_take_succ_of_lt P L hb] at this
        simp only [hPb, ↓reduceIte] at this
        omega

/-- The place of an element of a filtered range is the count before it. -/
theorem idxOf_filter_range {Q : ℕ → Bool} {j : ℕ} (hQ : Q j = true) :
    ∀ n, j < n → ((List.range n).filter Q).idxOf j = (List.range j).countP Q
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      rw [List.range_succ, List.filter_append]
      by_cases hjn : j < n
      · rw [List.idxOf_append_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hjn, hQ⟩)]
        exact idxOf_filter_range hQ n hjn
      · have hj : j = n := by omega
        subst hj
        have hnot : j ∉ (List.range j).filter Q := fun hm => by
          have := List.mem_range.mp (List.mem_filter.mp hm).1
          omega
        rw [List.idxOf_append_of_notMem hnot, List.filter_cons_of_pos hQ, List.filter_nil, List.idxOf_cons_self,
          List.countP_eq_length_filter]
        rfl

/-- The index of an image under an injective map is the index of the original. -/
theorem idxOf_map_of_injective {β γ : Type} [BEq β] [LawfulBEq β] [BEq γ] [LawfulBEq γ] {f : β → γ}
    (hf : Function.Injective f) (a : β) : ∀ l : List β, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
      rw [List.map_cons, List.idxOf_cons, List.idxOf_cons]
      by_cases h : b = a
      · subst h
        simp
      · have h' : (f b == f a) = false := by simpa using fun e => h (hf e)
        have h'' : (b == a) = false := by simpa using h
        rw [h', h'']
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [idxOf_map_of_injective hf a l]

/-- A member of a list without repetitions is at the place of its index. -/
theorem idxOf_getElem_of_nodup {β : Type} [BEq β] [LawfulBEq β] {l : List β} (hnd : l.Nodup) {i : ℕ}
    (hi : i < l.length) : l.idxOf l[i] = i := by
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  exact (hnd.getElem_inj_iff (hi := hlt) (hj := hi)).mp (List.getElem_idxOf hlt)

end Prefix

namespace Expr

variable (ws : WordProgram) (rail : Letter → Bool)

/-! ## The letters off the rails -/

/-- **The letters of a recipe off the rails**, in the order of its words and of the letters in each word. -/
def retained (r : SymPlGH.Record.Direct.Expr) : List (ℕ × ℕ) :=
  (positions ws r).filter fun x => !rail (letterOf ws x)

/-- The letters off the rails of the word at an address. -/
def offLetters (w : ℕ) : List (ℕ × ℕ) := (posWord ws w).filter fun x => !rail (letterOf ws x)

/-- The number of letters off the rails in the words before the first occurrence of an address. -/
def baseOf : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: as, w => if a = w then 0 else (ws.word a).countP (fun c => !rail c) + baseOf as w

/-- **The number of letters off the rails of a recipe before the place `(w, j)`.** -/
def retBefore (r : SymPlGH.Record.Direct.Expr) (w j : ℕ) : ℕ :=
  baseOf ws rail r.addresses w + ((ws.word w).take j).countP fun c => !rail c

/-- **The number of an end off the rails**: the number of its letter, plus the number of letters off the rails at the
second end. -/
def endCoord (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : ℕ :=
  (if e.2 then (retained ws rail r).length else 0) + (retained ws rail r).idxOf e.1

/-- **The number of a state of the doubled ends off the rails**: that of its end, plus twice the number of letters
off the rails for the kind `true`. -/
def stateCoord (r : SymPlGH.Record.Direct.Expr) (s : ((ℕ × ℕ) × Bool) × Bool) : ℕ :=
  (if s.2 then 2 * (retained ws rail r).length else 0) + endCoord ws rail r s.1

/-- The letter off the rails with a number (of either kind of state with the end `false`). -/
def retainedAt (r : SymPlGH.Record.Direct.Expr) (c : ℕ) : ℕ × ℕ :=
  (retained ws rail r).getD (if c < 2 * (retained ws rail r).length then c else c - 2 * (retained ws rail r).length)
    (0, 0)

variable {ws rail}

/-- The letter at a position in range is the entry of the word. -/
theorem letterOf_eq {w j : ℕ} (hj : j < (ws.word w).length) : letterOf ws (w, j) = (ws.word w)[j] := by
  unfold letterOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- Counting off-rail letters over the range of `j` is counting over the prefix of the word. -/
theorem countProgram_range_letterOf (w : ℕ) {j : ℕ} (hj : j ≤ (ws.word w).length) :
    (List.range j).countP (fun i => !rail (letterOf ws (w, i))) = ((ws.word w).take j).countP fun c => !rail c := by
  have htake : (ws.word w).take j = (List.range j).map fun i => letterOf ws (w, i) := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    rw [letterOf_eq (by simp at h1; omega)]
  rw [htake, List.countP_map]
  rfl

/-- The off-rail letters of an address are its positions whose letter is off the rails. -/
theorem offLetters_eq (w : ℕ) :
    offLetters ws rail w = ((List.range (ws.word w).length).filter fun i => !rail (letterOf ws (w, i))).map
      fun i => (w, i) := by
  unfold offLetters posWord
  rw [List.filter_map]
  rfl

/-- A position is an off-rail letter of `w` exactly when it is in range at `w` and its letter is off
the rails. -/
theorem mem_offLetters {w : ℕ} {x : ℕ × ℕ} :
    x ∈ offLetters ws rail w ↔ x.1 = w ∧ x.2 < (ws.word w).length ∧ rail (letterOf ws x) = false := by
  unfold offLetters
  rw [List.mem_filter, mem_posWord]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, and_assoc]

/-- The number of off-rail letters of an address is the count of off-rail letters of its word. -/
theorem length_offLetters (w : ℕ) : (offLetters ws rail w).length = (ws.word w).countP fun c => !rail c := by
  rw [offLetters_eq, List.length_map, ← List.countP_eq_length_filter, countProgram_range_letterOf w le_rfl,
    List.take_of_length_le le_rfl]

/-- The off-rail letters of an address have no repeats. -/
theorem nodup_offLetters (w : ℕ) : (offLetters ws rail w).Nodup := (nodup_posWord ws w).filter _

/-- **The place of a letter off the rails among those of its word** is the number of letters off the rails before
it. -/
theorem idxOf_offLetters {w j : ℕ} (hj : j < (ws.word w).length) (hr : rail (letterOf ws (w, j)) = false) :
    (offLetters ws rail w).idxOf (w, j) = ((ws.word w).take j).countP fun c => !rail c := by
  rw [offLetters_eq, idxOf_map_of_injective (f := fun i => (w, i)) (fun a b h => by simpa using h),
    idxOf_filter_range (by simp [hr]) _ hj, countProgram_range_letterOf w (Nat.le_of_lt hj)]

/-- The retained letters are the off-rail letters of the addresses. -/
theorem retained_eq (r : SymPlGH.Record.Direct.Expr) :
    retained ws rail r = r.addresses.flatMap (offLetters ws rail) := by
  unfold retained positions offLetters
  rw [List.filter_flatMap]

/-- A position is retained exactly when it is a position of the recipe with an off-rail letter. -/
theorem mem_retained {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} :
    x ∈ retained ws rail r ↔ x ∈ positions ws r ∧ rail (letterOf ws x) = false := by
  unfold retained
  rw [List.mem_filter]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true]

/-- An end is off the rails exactly when its position is retained. -/
theorem offRailEnd_iff {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool} :
    OffRailEnd ws rail r e ↔ e.1 ∈ retained ws rail r := mem_retained.symm

/-- **The letters off the rails split at the word at an address.** -/
theorem flatMap_offLetters_split : ∀ (as : List ℕ) {w : ℕ}, w ∈ as →
    ∃ R1 R2, as.flatMap (offLetters ws rail) = R1 ++ offLetters ws rail w ++ R2 ∧
      R1.length = baseOf ws rail as w ∧ ∀ x ∈ R1, x.1 ≠ w
  | [], _, hw => absurd hw List.not_mem_nil
  | a :: as, w, hw => by
      rw [List.flatMap_cons]
      by_cases ha : a = w
      · subst ha
        exact ⟨[], as.flatMap (offLetters ws rail), by simp, by simp [baseOf], by simp⟩
      · have hw' : w ∈ as := by
          rcases List.mem_cons.mp hw with h | h
          · exact absurd h.symm ha
          · exact h
        obtain ⟨R1, R2, h1, h2, h3⟩ := flatMap_offLetters_split as hw'
        refine ⟨offLetters ws rail a ++ R1, R2, by rw [h1]; simp only [List.append_assoc], ?_, ?_⟩
        · rw [List.length_append, h2, length_offLetters, baseOf, ite_eq_right ha]
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · rw [(mem_offLetters.mp hx).1]
            exact ha
          · exact h3 x hx

/-- **The number of a letter off the rails at `(w, j)` is `retBefore w j`.** -/
theorem idxOf_retained {r : SymPlGH.Record.Direct.Expr} {w j : ℕ} (hw : w ∈ r.addresses)
    (hj : j < (ws.word w).length) (hr : rail (letterOf ws (w, j)) = false) :
    (retained ws rail r).idxOf (w, j) = retBefore ws rail r w j := by
  obtain ⟨R1, R2, h1, h2, h3⟩ := flatMap_offLetters_split (ws := ws) (rail := rail) r.addresses hw
  have hmem : (w, j) ∈ offLetters ws rail w := mem_offLetters.mpr ⟨rfl, hj, hr⟩
  rw [retained_eq, h1, List.append_assoc, List.idxOf_append_of_notMem (fun h => h3 _ h rfl),
    List.idxOf_append_of_mem hmem, idxOf_offLetters hj hr, h2]
  rfl

/-- The retained letters of a recipe with distinct addresses have no repeats. -/
theorem nodup_retained {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) : (retained ws rail r).Nodup := by
  rw [retained_eq]
  refine List.nodup_flatMap.mpr ⟨fun w _ => nodup_offLetters w, ?_⟩
  refine hnd.imp fun {a b} hab => ?_
  intro x hxa hxb
  exact hab ((mem_offLetters.mp hxa).1.symm.trans (mem_offLetters.mp hxb).1)

/-- The index of a retained letter is below the retained count. -/
theorem idxOf_lt_of_mem {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (hx : x ∈ retained ws rail r) :
    (retained ws rail r).idxOf x < (retained ws rail r).length := List.idxOf_lt_length_iff.mpr hx

/-! ## Numbers of the ends and of the states -/

/-- The coordinate of a retained end is below twice the retained count. -/
theorem endCoord_lt {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool} (he : e.1 ∈ retained ws rail r) :
    endCoord ws rail r e < 2 * (retained ws rail r).length := by
  have := idxOf_lt_of_mem he
  unfold endCoord
  split_ifs <;> omega

/-- The coordinate is injective on retained ends. -/
theorem endCoord_inj {r : SymPlGH.Record.Direct.Expr} {e e' : (ℕ × ℕ) × Bool} (he : e.1 ∈ retained ws rail r)
    (he' : e'.1 ∈ retained ws rail r) (h : endCoord ws rail r e = endCoord ws rail r e') : e = e' := by
  have h1 := idxOf_lt_of_mem he
  have h2 := idxOf_lt_of_mem he'
  obtain ⟨x, b⟩ := e
  obtain ⟨x', b'⟩ := e'
  unfold endCoord at h
  simp only at h he he' h1 h2
  have hb : b = b' := by
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
  subst hb
  have hidx : (retained ws rail r).idxOf x = (retained ws rail r).idxOf x' := by omega
  have := List.getElem_idxOf h1
  rw [← this, ← List.getElem_idxOf h2]
  simp only [hidx]

/-- The end with a number below `2R`. -/
theorem exists_endCoord {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {c : ℕ}
    (hc : c < 2 * (retained ws rail r).length) :
    ∃ e : (ℕ × ℕ) × Bool, e.1 ∈ retained ws rail r ∧ endCoord ws rail r e = c := by
  have hnd' := nodup_retained (ws := ws) (rail := rail) hnd
  by_cases hlt : c < (retained ws rail r).length
  · refine ⟨((retained ws rail r)[c], false), List.getElem_mem hlt, ?_⟩
    unfold endCoord
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact idxOf_getElem_of_nodup hnd' hlt
  · have hlt' : c - (retained ws rail r).length < (retained ws rail r).length := by omega
    refine ⟨((retained ws rail r)[c - (retained ws rail r).length], true), List.getElem_mem hlt', ?_⟩
    unfold endCoord
    simp only [↓reduceIte]
    rw [idxOf_getElem_of_nodup hnd' hlt']
    omega

/-- The other end of a letter has the number shifted by `R`. -/
theorem endCoord_flip {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool} (he : e.1 ∈ retained ws rail r) :
    endCoord ws rail r (e.1, !e.2) = swapHalf (retained ws rail r).length (endCoord ws rail r e) := by
  have := idxOf_lt_of_mem he
  obtain ⟨x, b⟩ := e
  unfold endCoord swapHalf
  cases b
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
    rw [ite_eq_left this]
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [ite_eq_right (by omega)]
    omega

/-- The state coordinate of a retained state is below four times the retained count. -/
theorem stateCoord_lt {r : SymPlGH.Record.Direct.Expr} {s : ((ℕ × ℕ) × Bool) × Bool}
    (hs : s.1.1 ∈ retained ws rail r) : stateCoord ws rail r s < 4 * (retained ws rail r).length := by
  have := endCoord_lt hs
  unfold stateCoord
  split_ifs <;> omega

/-- The state coordinate is injective on retained states. -/
theorem stateCoord_inj {r : SymPlGH.Record.Direct.Expr} {s s' : ((ℕ × ℕ) × Bool) × Bool}
    (hs : s.1.1 ∈ retained ws rail r) (hs' : s'.1.1 ∈ retained ws rail r)
    (h : stateCoord ws rail r s = stateCoord ws rail r s') : s = s' := by
  have h1 := endCoord_lt hs
  have h2 := endCoord_lt hs'
  obtain ⟨e, u⟩ := s
  obtain ⟨e', u'⟩ := s'
  unfold stateCoord at h
  simp only at h hs hs' h1 h2
  have hu : u = u' := by
    cases u <;> cases u' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
  subst hu
  have he : endCoord ws rail r e = endCoord ws rail r e' := by omega
  rw [endCoord_inj hs hs' he]

/-- Every coordinate below four times the retained count is the coordinate of a retained state. -/
theorem exists_stateCoord {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {c : ℕ}
    (hc : c < 4 * (retained ws rail r).length) :
    ∃ s : ((ℕ × ℕ) × Bool) × Bool, s.1.1 ∈ retained ws rail r ∧ stateCoord ws rail r s = c := by
  by_cases hlt : c < 2 * (retained ws rail r).length
  · obtain ⟨e, he, hec⟩ := exists_endCoord hnd hlt
    refine ⟨(e, false), he, ?_⟩
    unfold stateCoord
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact hec
  · obtain ⟨e, he, hec⟩ := exists_endCoord (ws := ws) (rail := rail) hnd
      (show c - 2 * (retained ws rail r).length < 2 * (retained ws rail r).length by omega)
    refine ⟨(e, true), he, ?_⟩
    unfold stateCoord
    simp only [↓reduceIte]
    omega

/-! ## Intervals of a word -/

/-- The retained count before a position is monotone. -/
theorem retBefore_mono (r : SymPlGH.Record.Direct.Expr) (w : ℕ) {a b : ℕ} (h : a ≤ b) :
    retBefore ws rail r w a ≤ retBefore ws rail r w b := by
  unfold retBefore
  have := countProgram_take_mono (fun c => !rail c) (ws.word w) h
  omega

/-- The retained count before the next position adds one at an off-rail letter. -/
theorem retBefore_succ (r : SymPlGH.Record.Direct.Expr) {w j : ℕ} (hj : j < (ws.word w).length)
    (hr : rail (letterOf ws (w, j)) = false) : retBefore ws rail r w (j + 1) = retBefore ws rail r w j + 1 := by
  unfold retBefore
  rw [countProgram_take_succ_of_lt _ _ hj, ← letterOf_eq hj, hr]
  simp only [Bool.not_false, ↓reduceIte]
  omega

/-- **The number of a letter off the rails in an interval of a word lies in the interval of numbers.** -/
theorem retBefore_mem_interval (r : SymPlGH.Record.Direct.Expr) {w a b j : ℕ} (ha : a ≤ j) (hb : j < b)
    (hj : j < (ws.word w).length) (hr : rail (letterOf ws (w, j)) = false) :
    retBefore ws rail r w a ≤ retBefore ws rail r w j ∧ retBefore ws rail r w j < retBefore ws rail r w b := by
  refine ⟨retBefore_mono r w ha, ?_⟩
  have := retBefore_mono (ws := ws) (rail := rail) r w (show j + 1 ≤ b by omega)
  rw [retBefore_succ r hj hr] at this
  omega

/-- **The numbers of an interval are the numbers of the letters off the rails of the interval.** -/
theorem exists_retained_of_retBefore {r : SymPlGH.Record.Direct.Expr} {w a b c : ℕ} (hw : w ∈ r.addresses)
    (hc1 : retBefore ws rail r w a ≤ c) (hc2 : c < retBefore ws rail r w b) :
    ∃ j, a ≤ j ∧ j < b ∧ j < (ws.word w).length ∧ rail (letterOf ws (w, j)) = false ∧
      (w, j) ∈ retained ws rail r ∧ (retained ws rail r).idxOf (w, j) = c := by
  unfold retBefore at hc1 hc2
  obtain ⟨j, hj1, hj2, hjl, hP, hk⟩ := exists_countP_take (fun c => !rail c) (ws.word w)
    (a := a) (k := c - baseOf ws rail r.addresses w) b (by omega) (by omega)
  have hr : rail (letterOf ws (w, j)) = false := by
    rw [letterOf_eq hjl]
    simpa using hP
  refine ⟨j, hj1, hj2, hjl, hr, ?_, ?_⟩
  · rw [retained_eq]
    exact List.mem_flatMap.mpr ⟨w, hw, mem_offLetters.mpr ⟨rfl, hjl, hr⟩⟩
  · rw [idxOf_retained hw hjl hr]
    unfold retBefore
    omega

/-! ## The read cap letters -/

/-- **The blocks of the read cap letters** among the states of the end `false`, of kind `u`: one block per cap word,
increasing. -/
def capBlocks (r : SymPlGH.Record.Direct.Expr) (u : Bool) : List (ℕ × ℕ × Bool) :=
  (capAddrs r).map fun w =>
    ((if u then 2 * (retained ws rail r).length else 0) + baseOf ws rail r.addresses w,
      (ws.word w).countP (fun c => !rail c), true)

/-- The cap letters are the off-rail letters of the cap addresses. -/
theorem capLetters_eq (r : SymPlGH.Record.Direct.Expr) :
    capLetters ws rail r = (capAddrs r).flatMap (offLetters ws rail) := by
  unfold capLetters offLetters
  rw [List.filter_flatMap]

/-- **The numbers of the read cap letters are the coordinates of the cap blocks.** -/
theorem capLetters_coords (r : SymPlGH.Record.Direct.Expr) (u : Bool) :
    (capLetters ws rail r).map (fun x => stateCoord ws rail r ((x, false), u)) =
      blockCoords (capBlocks (ws := ws) (rail := rail) r u) := by
  rw [capLetters_eq, capBlocks, blockCoords, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun w hw => ?_
  have hwr : w ∈ r.addresses := capAddrs_sub r w hw
  simp only [↓reduceIte]
  refine List.ext_getElem (by simp [length_offLetters]) fun k h1 h2 => ?_
  simp only [List.length_map] at h1
  rw [List.getElem_map, List.getElem_range']
  set x := (offLetters ws rail w)[k] with hx
  have hxm : x ∈ offLetters ws rail w := List.getElem_mem h1
  obtain ⟨hx1, hx2, hx3⟩ := mem_offLetters.mp hxm
  have hxe : x = (w, x.2) := Prod.ext hx1 rfl
  have hidx : (offLetters ws rail w).idxOf x = k := idxOf_getElem_of_nodup (nodup_offLetters w) h1
  rw [hxe, idxOf_offLetters hx2 (by rw [← hxe]; exact hx3)] at hidx
  unfold stateCoord endCoord
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  rw [hxe, idxOf_retained hwr hx2 (by rw [← hxe]; exact hx3)]
  unfold retBefore
  rw [hidx]
  cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> omega

/-- **The letter of a number of a read cap letter.** -/
theorem retainedAt_stateCoord {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (hx : x ∈ retained ws rail r) (u : Bool) :
    retainedAt ws rail r (stateCoord ws rail r ((x, false), u)) = x := by
  have hlt := idxOf_lt_of_mem hx
  unfold retainedAt stateCoord endCoord
  cases u
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_idxOf hlt
  · simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
    rw [ite_eq_right (by omega), show 2 * (retained ws rail r).length + (retained ws rail r).idxOf x -
      2 * (retained ws rail r).length = (retained ws rail r).idxOf x by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_idxOf hlt

end Expr

end SymPlGH.Record.Direct
