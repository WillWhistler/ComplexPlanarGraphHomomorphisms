module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerCollect
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerTemplateProgram
public import SymPlGH.Core.ListSumAffine

/-!
# Programs for sorting the lines by adjacent swaps

Theorem 17.23 with Lemma 17.8: costed programs for `swapLines`, `sortSwaps` and
the swap groups of `compiledGroups`, each a fold applying the swaps literally.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Geometry Strand

/-! ## One swap -/

section Swap

variable {α : Type} (enc : BitEncoding α) (d : α)

/-- Swapping positions `i` and `i + 1` of a list, explicitly. -/
theorem swapLines_eq (l : List α) (i : ℕ) :
    swapLines l i = if i + 1 < l.length then
      l.take i ++ l[i + 1]?.getD d :: l[i]?.getD d :: l.drop (i + 2) else l := by
  by_cases h : i + 1 < l.length
  · have e : l.drop i = l[i] :: l[i + 1] :: l.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
    simp only [swapLines, e, h, ↓reduceIte, List.getElem?_eq_getElem h,
      List.getElem?_eq_getElem (show i < l.length by omega), Option.getD_some]
  · have e : ∀ a b rest, l.drop i ≠ a :: b :: rest := by
      intro a b rest hd
      have := congrArg List.length hd
      simp at this
      omega
    simp only [swapLines, h, ↓reduceIte]

/-- Swapping two lines gives a permutation of the list. -/
theorem swapLines_perm (d : α) (l : List α) (i : ℕ) : (swapLines l i).Perm l := by
  rw [swapLines_eq d]
  split_ifs with h
  · have e : l = l.take i ++ l[i] :: l[i + 1] :: l.drop (i + 2) := by
      conv_lhs => rw [← List.take_append_drop i l]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
    conv_rhs => rw [e]
    simp only [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (show i < l.length by omega),
      Option.getD_some]
    exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  · exact List.Perm.refl _

/-- Permuted lists have the same encoded size. -/
theorem listSize_perm {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (listBitEncoding enc).size l₁ = (listBitEncoding enc).size l₂ := by
  rw [listBitEncoding_size, listBitEncoding_size, tokenCount_eq, tokenCount_eq,
    (h.map _).sum_eq]

/-- `swapLines`. -/
def swapLinesProgram : Program (List α × ℕ) (List α) (prodBitEncoding (listBitEncoding enc) natBitEncoding)
    (listBitEncoding enc) := by
  let l := projectFirst (listBitEncoding enc) natBitEncoding
  let q := projectSecond (listBitEncoding enc) natBitEncoding
  let ok := lessThan.comp ((successor.comp q).fanout ((lengthFramedList enc).comp l))
  let a := (selectFramedListGetD enc d).comp (q.fanout l)
  let b := (selectFramedListGetD enc d).comp ((successor.comp q).fanout l)
  let rest := (dropVariableFramedList enc).comp ((successor.comp (successor.comp q)).fanout l)
  let res := (appendFramedList enc).comp (((takeFramedList enc).comp (q.fanout l)).fanout
    ((consFramedList enc).comp (b.fanout ((consFramedList enc).comp (a.fanout rest)))))
  exact (selectByBool (listBitEncoding enc)).comp (ok.fanout (res.fanout l))

/-- The swap program swaps positions `i` and `i + 1`. -/
theorem swapLinesProgram_run (l : List α) (i : ℕ) : (swapLinesProgram enc d).run (l, i) = swapLines l i := by
  rw [swapLines_eq d]
  simp only [swapLinesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lessThan_run, successor_run, lengthFramedList_run, selectFramedListGetD_run, dropVariableFramedList_run,
    takeFramedList_run, consFramedList_run, appendFramedList_run, selectByBool_run]
  split_ifs <;> simp_all

/-- A sequence of swaps gives a permutation of the list. -/
theorem swapLines_foldl_perm (d : α) (qs : List ℕ) (l : List α) : (qs.foldl swapLines l).Perm l := by
  induction qs generalizing l with
  | nil => exact List.Perm.refl _
  | cons q qs ih => exact (ih _).trans (swapLines_perm d l q)

/-- Iterating the swap program folds the swaps. -/
theorem swapLinesProgram_iterate (initial : List α) (consumed : List ℕ) :
    stateAfter (swapLinesProgram enc d).run initial consumed = consumed.foldl swapLines initial := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons s rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [swapLinesProgram_run]; exact ih _

/-- The intermediate states of the swaps have bounded size. -/
theorem swapLines_prefixBound :
    IntermediateStateSizeBound (listBitEncoding enc) natBitEncoding (swapLinesProgram enc d).run
      (monomialMajorant 1 1) := by
  intro initial entries consumed remaining _
  rw [swapLinesProgram_iterate, listSize_perm enc (swapLines_foldl_perm d consumed initial),
    monomialMajorant_eval, pow_one, one_mul, show (inputEncoding (listBitEncoding enc) natBitEncoding).size
      (initial, entries) = 2 * (listBitEncoding enc).size initial + 1 + natsBits.size entries from
        prodBitEncoding_size _ _ _]
  omega

/-- Apply a list of swaps. -/
def swapsProgram : Program (List α × List ℕ) (List α)
    (prodBitEncoding (listBitEncoding enc) natsBits) (listBitEncoding enc) :=
  threadedListFold (listBitEncoding enc) natBitEncoding (swapLinesProgram enc d) 1 1 (swapLines_prefixBound enc d)

/-- The swaps program applies the swaps in order. -/
theorem swapsProgram_run (l : List α) (qs : List ℕ) : (swapsProgram enc d).run (l, qs) = qs.foldl swapLines l := by
  simp only [swapsProgram, threadedListFold_run, foldWords_eq_stateAfter, swapLinesProgram_iterate]

end Swap

/-! ## The swap positions -/

section SortSwaps

variable {α : Type} [DecidableEq α] (enc : BitEncoding α) (d : α)

/-- The state of the sorting fold: the start of the unsorted part, the current list, the swaps. -/
abbrev SortState (α : Type) := ℕ × List α × List ℕ

/-- Bits of the sorting state. -/
abbrev sortStateBits : BitEncoding (SortState α) :=
  prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding enc) natsBits)

/-- One target entry of `sortSwaps`. -/
def sortStep (st : SortState α) (t : α) : SortState α :=
  let sw := bubbleDown st.1 (st.1 + (st.2.1.drop st.1).idxOf t)
  (st.1 + 1, sw.foldl swapLines st.2.1, st.2.2 ++ sw)

/-- Folding the sort step records the bubble-down swaps. -/
theorem sortStep_foldl : ∀ (ts : List α) (o : ℕ) (cur : List α) (acc : List ℕ),
    (ts.foldl sortStep (o, cur, acc)).2.2 = acc ++ sortSwaps o cur ts
  | [], _, _, _ => by simp [sortSwaps]
  | t :: ts, o, cur, acc => by
    rw [List.foldl_cons, show sortStep (o, cur, acc) t = _ from rfl, sortStep_foldl ts]
    simp [sortSwaps, sortStep]

/-- The client of the sorting fold. -/
def sortClient : Program (SortState α × α) (SortState α) (prodBitEncoding (sortStateBits enc) enc)
    (sortStateBits enc) := by
  let st := projectFirst (sortStateBits enc) enc
  let t := projectSecond (sortStateBits enc) enc
  let o := (projectFirst natBitEncoding _).comp st
  let r := (projectSecond natBitEncoding _).comp st
  let cur := (projectFirst (listBitEncoding enc) natsBits).comp r
  let acc := (projectSecond (listBitEncoding enc) natsBits).comp r
  let i := add.comp (o.fanout ((firstIndexFramedList enc).comp (t.fanout
    ((dropVariableFramedList enc).comp (o.fanout cur)))))
  let ixs := (takeFramedList natBitEncoding).comp ((subtract.comp (i.fanout o)).fanout
    ((indicesProgram enc).comp cur))
  let down : Program (ℕ × ℕ) ℕ (prodBitEncoding natBitEncoding natBitEncoding) natBitEncoding :=
    subtract.comp ((subtract.comp ((projectFirst natBitEncoding natBitEncoding).fanout
      (constant _ natBitEncoding 1))).fanout (projectSecond natBitEncoding natBitEncoding))
  let sw := (retainedWordRow down).comp (i.fanout ixs)
  exact (successor.comp o).fanout (((swapsProgram enc d).comp (cur.fanout sw)).fanout
    ((appendFramedList natBitEncoding).comp (acc.fanout sw)))

/-- The bubble-down swaps from `i` to `o` as a reversed range. -/
theorem bubbleDown_eq_take (o i n : ℕ) (h : i - o ≤ n) :
    ((List.range n).take (i - o)).map (fun j => i - 1 - j) = bubbleDown o i := by
  rw [List.take_range, Nat.min_eq_left h]; rfl

/-- The position found after dropping is within the list. -/
theorem idxOf_drop_le (o : ℕ) (cur : List α) (t : α) : o + (cur.drop o).idxOf t - o ≤ cur.length := by
  have := List.idxOf_le_length (a := t) (l := cur.drop o)
  simp only [List.length_drop] at this
  omega

/-- The sort client performs one sort step. -/
theorem sortClient_run (st : SortState α) (t : α) : (sortClient enc d).run (st, t) = sortStep st t := by
  obtain ⟨o, cur, acc⟩ := st
  simp only [sortClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    add_run, firstIndexFramedList_run, dropVariableFramedList_run, takeFramedList_run, subtract_run,
    indicesProgram_run, retainedWordRow_run, constant_run, swapsProgram_run, appendFramedList_run,
    successor_run, sortStep]
  rw [List.map_take]
  rw [show (List.map (fun j => o + List.idxOf t (List.drop o cur) - 1 - j) (List.range cur.length)).take
      (o + List.idxOf t (List.drop o cur) - o) =
      ((List.range cur.length).take (o + List.idxOf t (List.drop o cur) - o)).map
        (fun j => o + List.idxOf t (List.drop o cur) - 1 - j) from (List.map_take ..).symm,
    bubbleDown_eq_take _ _ _ (idxOf_drop_le o cur t)]

/-- Iterating the sort client folds the sort step. -/
theorem sortClient_iterate (initial : SortState α) (consumed : List α) :
    stateAfter (sortClient enc d).run initial consumed = consumed.foldl sortStep initial := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons s rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [sortClient_run]; exact ih _

/-- The counts of the sorting state after `k` entries from `(o₀, cur₀, acc₀)`. -/
structure SortGrowth (o₀ : ℕ) (cur₀ : List α) (acc₀ : List ℕ) (k : ℕ) (st : SortState α) : Prop where
  start : st.1 = o₀ + k
  perm : st.2.1.Perm cur₀
  swaps : ∃ new, st.2.2 = acc₀ ++ new ∧ new.length ≤ k * cur₀.length ∧ ∀ x ∈ new, x ≤ o₀ + k + cur₀.length

/-- A sort step grows the state boundedly. -/
theorem sortGrowth_step (d : α) {o₀ : ℕ} {cur₀ : List α} {acc₀ : List ℕ} {k : ℕ} {st : SortState α}
    (h : SortGrowth o₀ cur₀ acc₀ k st) (t : α) : SortGrowth o₀ cur₀ acc₀ (k + 1) (sortStep st t) := by
  obtain ⟨h1, h2, new, hnew, hlen, hval⟩ := h
  obtain ⟨o, cur, acc⟩ := st
  simp only at h1 h2 hnew
  have hl := h2.length_eq
  have hb := idxOf_drop_le o cur t
  refine ⟨by simp only [sortStep, h1]; omega, (swapLines_foldl_perm d _ cur).trans h2, new ++ bubbleDown o
    (o + (cur.drop o).idxOf t), by simp [sortStep, hnew], ?_, ?_⟩
  · simp only [List.length_append, bubbleDown, List.length_map, List.length_range]
    rw [Nat.add_mul, one_mul]; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := hval x hx; omega
    · simp only [bubbleDown, List.mem_map, List.mem_range] at hx
      obtain ⟨j, _, rfl⟩ := hx
      omega

/-- Folding the sort step grows the state boundedly. -/
theorem sortGrowth_foldl (d : α) (o₀ : ℕ) (cur₀ : List α) (acc₀ : List ℕ) :
    ∀ (ts : List α) (st : SortState α) (k : ℕ), SortGrowth o₀ cur₀ acc₀ k st →
      SortGrowth o₀ cur₀ acc₀ (k + ts.length) (ts.foldl sortStep st)
  | [], _, _, h => h
  | t :: rest, st, k, h => by
    have := sortGrowth_foldl d o₀ cur₀ acc₀ rest _ _ (sortGrowth_step d h t)
    simp only [List.foldl_cons, List.length_cons]
    rwa [show k + (rest.length + 1) = k + 1 + rest.length by omega]

/-- The intermediate sort states have polynomially bounded size. -/
theorem sort_prefixBound :
    IntermediateStateSizeBound (sortStateBits enc) enc (sortClient enc d).run (monomialMajorant 64 3) := by
  intro initial entries consumed remaining hsplit
  obtain ⟨o₀, cur₀, acc₀⟩ := initial
  rw [sortClient_iterate]
  obtain ⟨h1, h2, new, hnew, hlen, hval⟩ :=
    sortGrowth_foldl d o₀ cur₀ acc₀ consumed (o₀, cur₀, acc₀) 0
      ⟨rfl, List.Perm.refl _, [], by simp, by simp, by simp⟩
  rw [zero_add] at h1 hlen hval
  set r := consumed.foldl sortStep (o₀, cur₀, acc₀)
  set S := (inputEncoding (sortStateBits enc) enc).size ((o₀, cur₀, acc₀), entries)
  set k := consumed.length
  have hS : S = 2 * (2 * natBitEncoding.size o₀ + 1 + (2 * (listBitEncoding enc).size cur₀ + 1 +
      natsBits.size acc₀)) + 1 + (listBitEncoding enc).size entries := by
    simp only [S, prodBitEncoding_size]
  clear_value S
  have hk : k ≤ (listBitEncoding enc).size entries := by
    have h1 := length_le_listSize enc entries
    have h2 : k ≤ entries.length := by rw [hsplit]; simp [k]
    omega
  have hc : cur₀.length ≤ (listBitEncoding enc).size cur₀ := length_le_listSize enc cur₀
  have hsk : natBitEncoding.size k ≤ k := by
    rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hsc : natBitEncoding.size cur₀.length ≤ cur₀.length := by
    rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hB : ∀ x ∈ new, natBitEncoding.size x ≤ natBitEncoding.size o₀ + k + cur₀.length + 2 := by
    intro x hx
    have a1 := natBitEncoding_size_mono (hval x hx)
    have a2 := natBitEncoding_size_add_le (o₀ + k) cur₀.length
    have a3 := natBitEncoding_size_add_le o₀ k
    omega
  have hnewS : natsBits.size new ≤ 2 * (new.length * (natBitEncoding.size o₀ + k + cur₀.length + 2 + 1) + 1) :=
    listSize_le_const natBitEncoding new _ hB
  have happ : natsBits.size (acc₀ ++ new) + 2 = natsBits.size acc₀ + natsBits.size new :=
    listBitEncoding_size_append natBitEncoding acc₀ new
  have ho : natBitEncoding.size r.1 ≤ natBitEncoding.size o₀ + k + 1 := by
    rw [h1]; have := natBitEncoding_size_add_le o₀ k; omega
  have hcur : (listBitEncoding enc).size r.2.1 = (listBitEncoding enc).size cur₀ := listSize_perm enc h2
  have hr : (sortStateBits enc).size r = 2 * natBitEncoding.size r.1 + 1 +
      (2 * (listBitEncoding enc).size r.2.1 + 1 + natsBits.size r.2.2) := by
    simp only [sortStateBits, prodBitEncoding_size]
  rw [monomialMajorant_eval, hr, hcur, hnew]
  have p1 : new.length * (natBitEncoding.size o₀ + k + cur₀.length + 2 + 1) ≤
      (k * cur₀.length) * (S + 3) := Nat.mul_le_mul hlen (by omega)
  have p2 : k * cur₀.length ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have p3 : (k * cur₀.length) * (S + 3) ≤ (S * S) * (S + 3) := Nat.mul_le_mul_right _ p2
  have p4 : 2 * ((S * S) * (S + 3)) + 3 * S + 3 ≤ 64 * (S + 1) ^ 3 := by nlinarith
  omega

/-- **`sortSwaps 0`**: the swap positions sorting `cur` into `target`. -/
def sortSwapsProgram : Program (List α × List α) (List ℕ)
    (prodBitEncoding (listBitEncoding enc) (listBitEncoding enc)) natsBits := by
  let I := prodBitEncoding (listBitEncoding enc) (listBitEncoding enc)
  let fold := threadedListFold (sortStateBits enc) enc (sortClient enc d) 64 3 (sort_prefixBound enc d)
  let init : Program (List α × List α) (SortState α) I (sortStateBits enc) :=
    (constant I natBitEncoding 0).fanout ((projectFirst (listBitEncoding enc) (listBitEncoding enc)).fanout
      (constant I natsBits []))
  exact ((projectSecond (listBitEncoding enc) natsBits).comp (projectSecond natBitEncoding _)).comp
    (fold.comp (init.fanout (projectSecond (listBitEncoding enc) (listBitEncoding enc))))

/-- The swap sorting program computes the adjacent swaps sorting `cur` into `target`. -/
theorem sortSwapsProgram_run (cur target : List α) :
    (sortSwapsProgram enc d).run (cur, target) = sortSwaps 0 cur target := by
  simp only [sortSwapsProgram, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run,
    projectSecond_run, threadedListFold_run, foldWords_eq_stateAfter, sortClient_iterate]
  rw [sortStep_foldl]
  rfl

end SortSwaps

/-! ## The swap groups -/

/-- The size of any element of a finite type is at most the largest size. -/
theorem finiteSize_le {α : Type} [Fintype α] (enc : BitEncoding α) (a : α) :
    enc.size a ≤ Finset.univ.sup enc.size :=
  Finset.le_sup (f := enc.size) (Finset.mem_univ a)

/-- The sum of the sizes of the elements of a list is at most the size of the list. -/
theorem sum_size_le_listSize {α : Type} (enc : BitEncoding α) (l : List α) :
    (l.map enc.size).sum ≤ (listBitEncoding enc).size l := by
  rw [listBitEncoding_size, tokenCount_eq]
  have : (l.map enc.size).sum ≤ (l.map fun x => enc.size x + 1).sum :=
    List.sum_le_sum (fun x _ => Nat.le_succ _)
  omega

section SwapGroups

variable {N : ℕ} {W : Type} (hN : 0 < N) {M : ℕ} (roleCode : CompiledRole N W ≃ Fin M)

/-- The default line letter. -/
def lineDefault : LineLetter N := (⟨0, hN⟩, false)

/-- The swap groups from a current word along a list of swaps. -/
def swapGroupsFrom : List (LineLetter N) → List ℕ → List (Group N W)
  | _, [] => []
  | cur, q :: qs => Group.plain q (.swap (cur.getD q (lineDefault hN)) (cur.getD (q + 1) (lineDefault hN))) ::
      swapGroupsFrom (swapLines cur q) qs

/-- Unfolding of the swap groups along a list of swap positions. -/
theorem swapGroupsFrom_eq : ∀ (qs : List ℕ) (created : List (LineLetter N)),
    (qs.zipIdx.map fun p =>
      let cur := (qs.take p.2).foldl swapLines created
      Group.plain p.1 (CompiledRole.swap (W := W) (cur.getD p.1 (⟨0, hN⟩, false))
        (cur.getD (p.1 + 1) (⟨0, hN⟩, false)))) = swapGroupsFrom hN created qs
  | [], _ => rfl
  | q :: qs, created => by
    rw [List.zipIdx_cons, List.zipIdx_succ, List.map_cons, List.map_map, swapGroupsFrom]
    congr 1
    rw [← swapGroupsFrom_eq qs (swapLines created q)]
    apply List.map_congr_left
    rintro ⟨a, i⟩ _
    simp

/-- The state of the swap-group fold: the current word and the group codes. -/
abbrev SwapGroupState (N M : ℕ) := List (LineLetter N) × List (GroupCode M)

/-- Bits of the swap-group state. -/
abbrev swapGroupBits (N M : ℕ) : BitEncoding (SwapGroupState N M) :=
  prodBitEncoding (wordBits N) (listBitEncoding (groupCodeBits M))

/-- One swap: its group code, then the swap. -/
def swapGroupStep (st : SwapGroupState N M) (q : ℕ) : SwapGroupState N M :=
  (swapLines st.1 q, st.2 ++ [encodeGroup roleCode (Group.plain q
    (.swap (st.1.getD q (lineDefault hN)) (st.1.getD (q + 1) (lineDefault hN))))])

/-- Folding the swap group step creates the swap groups. -/
theorem swapGroupStep_foldl : ∀ (qs : List ℕ) (cur : List (LineLetter N)) (acc : List (GroupCode M)),
    (qs.foldl (swapGroupStep hN roleCode) (cur, acc)).2 =
      acc ++ (swapGroupsFrom hN cur qs).map (encodeGroup roleCode)
  | [], _, _ => by simp [swapGroupsFrom]
  | q :: qs, cur, acc => by
    rw [List.foldl_cons, swapGroupStep_foldl qs]
    simp [swapGroupsFrom, swapGroupStep]

/-- The client of the swap-group fold. -/
def swapGroupClient : Program (SwapGroupState N M × ℕ) (SwapGroupState N M)
    (prodBitEncoding (swapGroupBits N M) natBitEncoding) (swapGroupBits N M) := by
  let st := projectFirst (swapGroupBits N M) natBitEncoding
  let q := projectSecond (swapGroupBits N M) natBitEncoding
  let cur := (projectFirst (wordBits N) _).comp st
  let acc := (projectSecond (wordBits N) (listBitEncoding (groupCodeBits M))).comp st
  let a := (selectFramedListGetD (lineBits N) (lineDefault hN)).comp (q.fanout cur)
  let b := (selectFramedListGetD (lineBits N) (lineDefault hN)).comp ((successor.comp q).fanout cur)
  let r := (ofFiniteDomain (prodBitEncoding (lineBits N) (lineBits N)) (finBitEncoding M)
    (fun ab : LineLetter N × LineLetter N => roleCode (.swap ab.1 ab.2))).comp (a.fanout b)
  let code := (constant _ boolBitEncoding false).fanout (q.fanout r)
  exact ((swapLinesProgram (lineBits N) (lineDefault hN)).comp (cur.fanout q)).fanout
    ((appendFramedList (groupCodeBits M)).comp (acc.fanout ((singletonFramedList (groupCodeBits M)).comp code)))

/-- The swap group client performs one swap group step. -/
theorem swapGroupClient_run (st : SwapGroupState N M) (q : ℕ) :
    (swapGroupClient hN roleCode).run (st, q) = swapGroupStep hN roleCode st q := by
  obtain ⟨cur, acc⟩ := st
  simp [swapGroupClient, swapGroupStep, swapLinesProgram_run, encodeGroup, List.getD_eq_getElem?_getD]

/-- Iterating the swap group client folds the swap group step. -/
theorem swapGroupClient_iterate (initial : SwapGroupState N M) (consumed : List ℕ) :
    stateAfter (swapGroupClient hN roleCode).run initial consumed =
      consumed.foldl (swapGroupStep hN roleCode) initial := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons s rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [swapGroupClient_run]; exact ih _

/-- Folding the swap group step grows the state boundedly. -/
theorem swapGroupStep_growth : ∀ (qs : List ℕ) (cur : List (LineLetter N)) (acc : List (GroupCode M)),
    (qs.foldl (swapGroupStep hN roleCode) (cur, acc)).1.Perm cur ∧
      ∃ new, (qs.foldl (swapGroupStep hN roleCode) (cur, acc)).2 = acc ++ new ∧ new.map (·.2.1) = qs
  | [], _, _ => ⟨List.Perm.refl _, [], by simp, rfl⟩
  | q :: qs, cur, acc => by
    obtain ⟨h1, new, h2, h3⟩ := swapGroupStep_growth qs (swapLines cur q)
      (acc ++ [encodeGroup roleCode (Group.plain q
        (.swap (cur.getD q (lineDefault hN)) (cur.getD (q + 1) (lineDefault hN))))])
    refine ⟨h1.trans (swapLines_perm (lineDefault hN) cur q), encodeGroup roleCode (Group.plain q
      (.swap (cur.getD q (lineDefault hN)) (cur.getD (q + 1) (lineDefault hN)))) :: new, ?_, ?_⟩
    · rw [List.foldl_cons]; exact h2.trans (by simp)
    · simp [h3, encodeGroup]

/-- The sum of `2 f c + C` over a list. -/
theorem sum_map_affine {β : Type} (f : β → ℕ) (C : ℕ) : ∀ l : List β,
    (l.map fun c => 2 * f c + C).sum = 2 * (l.map f).sum + C * l.length :=
  fun l => SymPlGH.Core.sum_map_mul_add l f 2 C

/-- The constant of the swap-group envelope. -/
def swapGroupConst (M : ℕ) : ℕ :=
  4 * (2 * Finset.univ.sup boolBitEncoding.size + Finset.univ.sup (finBitEncoding M).size + 8)

/-- The intermediate swap group states have polynomially bounded size. -/
theorem swapGroup_prefixBound :
    IntermediateStateSizeBound (swapGroupBits N M) natBitEncoding (swapGroupClient hN roleCode).run
      (monomialMajorant (swapGroupConst M) 1) := by
  intro initial entries consumed remaining hsplit
  obtain ⟨cur, acc⟩ := initial
  rw [swapGroupClient_iterate]
  obtain ⟨h1, new, h2, h3⟩ := swapGroupStep_growth hN roleCode consumed cur acc
  set K := Finset.univ.sup (finBitEncoding M).size
  set Kb := Finset.univ.sup boolBitEncoding.size
  set C := 2 * Kb + K + 2
  have hcode : ∀ c ∈ new, (groupCodeBits M).size c ≤ 2 * natBitEncoding.size c.2.1 + C := by
    intro c _
    obtain ⟨b, q, r⟩ := c
    simp only [groupCodeBits, prodBitEncoding_size]
    have := finiteSize_le (finBitEncoding M) r
    have := finiteSize_le boolBitEncoding b
    omega
  have hnew := listSize_le (groupCodeBits M) new _ hcode
  rw [sum_map_affine] at hnew
  have hsum : (new.map fun c => natBitEncoding.size c.2.1).sum ≤ natsBits.size entries := by
    have e : (new.map fun c => natBitEncoding.size c.2.1) = consumed.map natBitEncoding.size := by
      rw [← h3, List.map_map]; rfl
    rw [e]
    have a1 : (consumed.map natBitEncoding.size).sum ≤ natsBits.size consumed :=
      sum_size_le_listSize natBitEncoding consumed
    have a2 : natsBits.size (consumed ++ remaining) + 2 = natsBits.size consumed + natsBits.size remaining :=
      listBitEncoding_size_append natBitEncoding consumed remaining
    have a3 : 2 ≤ natsBits.size remaining := by
      change 2 ≤ (listBitEncoding natBitEncoding).size remaining
      rw [listBitEncoding_size, tokenCount_eq]; omega
    rw [hsplit]
    omega
  have hlen : new.length ≤ natsBits.size entries := by
    have e : new.length = consumed.length := by rw [← h3, List.length_map]
    have := length_le_listSize natBitEncoding entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    change _ ≤ natsBits.size entries at *
    omega
  have happ := listBitEncoding_size_append (groupCodeBits M) acc new
  have hcur : (wordBits N).size (consumed.foldl (swapGroupStep hN roleCode) (cur, acc)).1 =
      (wordBits N).size cur := listSize_perm (lineBits N) h1
  rw [monomialMajorant_eval, pow_one, show (inputEncoding (swapGroupBits N M) natBitEncoding).size
    ((cur, acc), entries) = 2 * (2 * (wordBits N).size cur + 1 + (listBitEncoding (groupCodeBits M)).size acc) + 1 +
      natsBits.size entries from by simp only [swapGroupBits, prodBitEncoding_size]]
  simp only [swapGroupBits, prodBitEncoding_size, h2]
  change 2 * (wordBits N).size _ + 1 + _ ≤ _
  rw [hcur]
  have hC : C * new.length ≤ C * natsBits.size entries := Nat.mul_le_mul_left _ hlen
  have hK : 2 * C + 7 ≤ swapGroupConst M := by simp only [swapGroupConst, C, Kb, K]; omega
  set S := 2 * (2 * (wordBits N).size cur + 1 + (listBitEncoding (groupCodeBits M)).size acc) + 1 +
      natsBits.size entries
  have hCS : C * natsBits.size entries ≤ C * (S + 1) := Nat.mul_le_mul_left _ (by omega)
  have hfin : (2 * C + 7) * (S + 1) ≤ swapGroupConst M * (S + 1) := Nat.mul_le_mul_right _ hK
  have ex : (2 * C + 7) * (S + 1) = 2 * (C * (S + 1)) + 7 * (S + 1) := by ring
  have hS : S = 2 * (2 * (wordBits N).size cur + 1 + (listBitEncoding (groupCodeBits M)).size acc) + 1 +
      natsBits.size entries := rfl
  clear_value S
  omega

/-- **The swap groups** of a current word along a list of swaps, as group codes. -/
def swapGroupsProgram : Program (List (LineLetter N) × List ℕ) (List (GroupCode M))
    (prodBitEncoding (wordBits N) natsBits) (listBitEncoding (groupCodeBits M)) := by
  let I := prodBitEncoding (wordBits N) natsBits
  let fold := threadedListFold (swapGroupBits N M) natBitEncoding (swapGroupClient hN roleCode) _ 1
    (swapGroup_prefixBound hN roleCode)
  exact (projectSecond (wordBits N) _).comp (fold.comp ((((projectFirst (wordBits N) natsBits).fanout
    (constant I (listBitEncoding (groupCodeBits M)) []))).fanout (projectSecond (wordBits N) natsBits)))

/-- The swap group program prints the encoded swap groups. -/
theorem swapGroupsProgram_run (cur : List (LineLetter N)) (qs : List ℕ) :
    (swapGroupsProgram hN roleCode).run (cur, qs) = (swapGroupsFrom hN cur qs).map (encodeGroup roleCode) := by
  simp only [swapGroupsProgram, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run,
    projectSecond_run, threadedListFold_run, foldWords_eq_stateAfter, swapGroupClient_iterate]
  rw [swapGroupStep_foldl]
  rfl

end SwapGroups

end SymPlGH.Evaluation.Ordinary.TypedRecord
