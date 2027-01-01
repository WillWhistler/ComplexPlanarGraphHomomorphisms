module

public import SymPlGH.Even.Direct.CompactSLP
public import SymPlGH.Even.Direct.Cut.CutStartLetters

/-!
# The sources of the compressed program in closed form

Lemma 14.23 (the strings are stored by reference: every stored word has an immutable
address; the program has polynomial size and is computed in polynomial time).

The port word of a list of ports (`portCat`) writes the dual nodes of the ports read at their `true` end, in order, and
then the concatenations, the last port first (`portCat_closed`); the letters written one by one (`pushLetters`) are a
letter node and a concatenation per letter (`pushLetters_closed`). Every address in these nodes is a sum of the length
of the program before them, the position of the entry and the number of earlier ports read at their `true` end, so
they are written by a map over the entries. The copies of an interval of first letters of strands are read up to a
budget of letters (`repFreshB`), which changes nothing when the budget covers the intervals (`repFreshB_eq`); a fresh
letter is the letter of the drawing labelled by the fresh ribbon and the address of the copy of the letter
(`freshLetter_virt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The port words -/

/-- The number of ports read at their `true` end before the `i`-th. -/
abbrev portRank := @SymPlGH.Record.Direct.CoreProg.dualsBefore

/-- The number of ports read at their `true` end. -/
abbrev portDualCount := @SymPlGH.Record.Direct.CoreProg.dualCount

/-- The dual nodes of the ports read at their `true` end, in order. -/
def portDuals (wa : ℕ → ℕ) (qs : List (ℕ × Bool)) : List DecoNode :=
  (qs.filter fun q => q.2).map fun q => .dual (wa q.1)

/-- **The concatenation of the `i`-th port**, the dual nodes written from `L`: the word of the port (its dual node, or
its word) followed by the concatenation of the next port, or by `z` after the last port. -/
def portCatNode (wa : ℕ → ℕ) (z L : ℕ) (qs : List (ℕ × Bool)) (i : ℕ) (q : ℕ × Bool) : DecoNode :=
  .cat (if q.2 then L + portRank qs i else wa q.1)
    (if i + 1 = qs.length then z else L + portDualCount qs + qs.length - 2 - i)

/-- The concatenations of the port word, the last port first. -/
def portCats (wa : ℕ → ℕ) (z L : ℕ) (qs : List (ℕ × Bool)) : List DecoNode :=
  (qs.mapIdx (portCatNode wa z L qs)).reverse

/-- The address of the port word, the dual nodes written from `L`. -/
def portAddr (z L : ℕ) (qs : List (ℕ × Bool)) : ℕ := if qs = [] then z else L + portDualCount qs + qs.length - 1

/-- The port rank at zero is zero. -/
theorem portRank_zero (qs : List (ℕ × Bool)) : portRank qs 0 = 0 := by simp [portRank, CoreProg.dualsBefore]

/-- The port rank after a port counts whether that port is dual. -/
theorem portRank_cons_succ (e : ℕ) (b : Bool) (qs : List (ℕ × Bool)) (i : ℕ) :
    portRank ((e, b) :: qs) (i + 1) = (if b then 1 else 0) + portRank qs i := by
  unfold portRank CoreProg.dualsBefore
  rw [List.take_succ_cons, List.filter_cons]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · simp only [↓reduceIte, List.length_cons]
    omega

/-- The dual count of a list headed by a port counts whether that port is dual. -/
theorem portDualCount_cons (e : ℕ) (b : Bool) (qs : List (ℕ × Bool)) :
    portDualCount ((e, b) :: qs) = (if b then 1 else 0) + portDualCount qs := by
  unfold portDualCount CoreProg.dualCount
  rw [List.filter_cons]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · simp only [↓reduceIte, List.length_cons]
    omega

/-- There is one port concatenation for each port. -/
theorem length_portCats (wa : ℕ → ℕ) (z L : ℕ) (qs : List (ℕ × Bool)) : (portCats wa z L qs).length = qs.length := by
  simp [portCats]

/-- There is one port dual for each dual port. -/
theorem length_portDuals (wa : ℕ → ℕ) (qs : List (ℕ × Bool)) : (portDuals wa qs).length = portDualCount qs := by
  simp [portDuals, portDualCount, CoreProg.dualCount]

/-- The concatenation of the first port of a list. -/
theorem portCatNode_zero (wa : ℕ → ℕ) (z L e : ℕ) (b : Bool) (qs : List (ℕ × Bool)) :
    portCatNode wa z L ((e, b) :: qs) 0 (e, b) =
      .cat (if b then L else wa e) (portAddr z (if b then L + 1 else L) qs) := by
  unfold portCatNode portAddr
  rw [portRank_zero, portDualCount_cons, List.length_cons]
  cases qs with
  | nil => cases b <;> simp
  | cons q qs =>
      rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (0 + 1 = (q :: qs).length + 1) by simp)),
        ite_eq_right_of_eq_false _ _ (eq_false (List.cons_ne_nil q qs))]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        congr 1
        omega
      · simp only [↓reduceIte, List.length_cons, Nat.add_zero]
        congr 1
        omega

/-- The concatenation of a later port of a list is that of the port in the rest of the list. -/
theorem portCatNode_succ (wa : ℕ → ℕ) (z L e : ℕ) (b : Bool) (qs : List (ℕ × Bool)) :
    (fun i => portCatNode wa z L ((e, b) :: qs) (i + 1)) = portCatNode wa z (if b then L + 1 else L) qs := by
  funext i q
  unfold portCatNode
  rw [portRank_cons_succ, portDualCount_cons, List.length_cons]
  have h1 : (if q.2 then L + ((if b then 1 else 0) + portRank qs i) else wa q.1) =
      (if q.2 then (if b then L + 1 else L) + portRank qs i else wa q.1) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · simp only [↓reduceIte, Nat.add_assoc]
  have h2 : (if i + 1 + 1 = qs.length + 1 then z
      else L + ((if b then 1 else 0) + portDualCount qs) + (qs.length + 1) - 2 - (i + 1)) =
      (if i + 1 = qs.length then z else (if b then L + 1 else L) + portDualCount qs + qs.length - 2 - i) := by
    by_cases hc : i + 1 = qs.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (show i + 1 + 1 = qs.length + 1 by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (i + 1 + 1 = qs.length + 1) by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false hc)]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte]
        omega
  rw [h1, h2]

/-- **The concatenations of the port word of one more port**: those of the other ports, then the first port. -/
theorem portCats_cons (wa : ℕ → ℕ) (z L e : ℕ) (b : Bool) (qs : List (ℕ × Bool)) :
    portCats wa z L ((e, b) :: qs) = portCats wa z (if b then L + 1 else L) qs ++
      [.cat (if b then L else wa e) (portAddr z (if b then L + 1 else L) qs)] := by
  unfold portCats
  rw [List.mapIdx_cons, List.reverse_cons, portCatNode_succ, portCatNode_zero]

/-- **The port word of a list of ports in closed form**: the dual nodes of the ports read at their `true` end, then the
concatenations, the last port first. -/
theorem portCat_closed (wa : ℕ → ℕ) (z : ℕ) : ∀ (qs : List (ℕ × Bool)) (ps : DecoProgram),
    portCat wa z ps qs = (ps ++ portDuals wa qs ++ portCats wa z ps.length qs, portAddr z ps.length qs)
  | [], ps => by simp [portCat, portDuals, portCats, portAddr]
  | (e, b) :: qs, ps => by
      cases b with
      | true =>
          have hunf : portCat wa z ps ((e, true) :: qs) =
              DecoProgram.push (portCat wa z (ps ++ [DecoNode.dual (wa e)]) qs).1
                (.cat ps.length (portCat wa z (ps ++ [DecoNode.dual (wa e)]) qs).2) := rfl
          have hd : portDuals wa ((e, true) :: qs) = DecoNode.dual (wa e) :: portDuals wa qs := by
            simp only [portDuals, List.filter_cons, ↓reduceIte, List.map_cons]
          have hL : (ps ++ [DecoNode.dual (wa e)]).length = ps.length + 1 := by simp
          rw [hunf, portCat_closed wa z qs, portCats_cons, hd, hL]
          refine Prod.ext ?_ ?_
          · simp [DecoProgram.push]
          · show (ps ++ [DecoNode.dual (wa e)] ++ portDuals wa qs ++ portCats wa z (ps.length + 1) qs).length =
              portAddr z ps.length ((e, true) :: qs)
            rw [portAddr, ite_eq_right_of_eq_false _ _ (eq_false (List.cons_ne_nil _ _)), portDualCount_cons]
            simp only [List.length_append, List.length_nil, length_portDuals, length_portCats, ↓reduceIte,
              List.length_cons]
            omega
      | false =>
          have hunf : portCat wa z ps ((e, false) :: qs) =
              DecoProgram.push (portCat wa z ps qs).1 (.cat (wa e) (portCat wa z ps qs).2) := rfl
          have hd : portDuals wa ((e, false) :: qs) = portDuals wa qs := by
            simp only [portDuals, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
          rw [hunf, portCat_closed wa z qs, portCats_cons, hd]
          refine Prod.ext ?_ ?_
          · simp [DecoProgram.push]
          · show (ps ++ portDuals wa qs ++ portCats wa z ps.length qs).length = portAddr z ps.length ((e, false) :: qs)
            rw [portAddr, ite_eq_right_of_eq_false _ _ (eq_false (List.cons_ne_nil _ _)), portDualCount_cons]
            simp only [List.length_append, length_portDuals, length_portCats, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]
            omega

/-! ## The letters written one by one -/

/-- The letter node and the concatenation of the `i`-th letter written after `L`, the first concatenated to `z`. -/
def letterPair (z L : ℕ) (i : ℕ) (t : Letter × StrandStart) : List DecoNode :=
  [DecoNode.letter t, .cat (if i = 0 then z else L + 2 * i - 1) (L + 2 * i)]

/-- The nodes of letters written one by one after `L`: a letter node and a concatenation per letter. -/
def letterNodes (z L : ℕ) (ls : List (Letter × StrandStart)) : List DecoNode := (ls.mapIdx (letterPair z L)).flatten

/-- The address of the word of letters written one by one after `L`. -/
def lettersAddr (z L : ℕ) (ls : List (Letter × StrandStart)) : ℕ := if ls = [] then z else L + 2 * ls.length - 1

/-- The letter nodes of a list headed by a letter are a letter node and a concatenation, followed by
the rest. -/
theorem letterNodes_cons (z L : ℕ) (t : Letter × StrandStart) (ls : List (Letter × StrandStart)) :
    letterNodes z L (t :: ls) = [DecoNode.letter t, .cat z L] ++ letterNodes (L + 1) (L + 2) ls := by
  have h0 : letterPair z L 0 t = [DecoNode.letter t, .cat z L] := by simp [letterPair]
  have hf : (fun i => letterPair z L (i + 1)) = letterPair (L + 1) (L + 2) := by
    funext i u
    have h1 : (if i + 1 = 0 then z else L + 2 * (i + 1) - 1) = (if i = 0 then L + 1 else L + 2 + 2 * i - 1) := by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (i + 1 = 0) by omega))]
      by_cases hi : i = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
        omega
    have h2 : L + 2 * (i + 1) = L + 2 + 2 * i := by omega
    unfold letterPair
    rw [h1, h2]
  unfold letterNodes
  rw [List.mapIdx_cons, List.flatten_cons, h0, hf]

/-- **Letters written one by one in closed form.** -/
theorem pushLetters_closed : ∀ (ls : List (Letter × StrandStart)) (ps : DecoProgram) (z : ℕ),
    pushLetters ps z ls = (ps ++ letterNodes z ps.length ls, lettersAddr z ps.length ls)
  | [], ps, z => by simp [pushLetters, letterNodes, lettersAddr]
  | t :: ls, ps, z => by
      have hstep : pushLetters ps z (t :: ls) =
          pushLetters (ps ++ [DecoNode.letter t, .cat z ps.length]) (ps.length + 1) ls := by
        unfold pushLetters
        rw [List.foldl_cons]
        simp [DecoProgram.push]
      rw [hstep, pushLetters_closed ls, letterNodes_cons]
      have hl : (ps ++ [DecoNode.letter t, DecoNode.cat z ps.length]).length = ps.length + 2 := by simp
      rw [hl]
      refine Prod.ext (by simp) ?_
      simp only [lettersAddr, List.length_cons, reduceCtorEq, ↓reduceIte]
      split_ifs with h
      · subst h
        simp
      · omega

/-! ## The fresh letters up to a budget -/

/-- **The copies of the intervals of first letters of strands up to a budget**: at most as many letters of an interval
as the budget has entries. -/
def repFreshB (B : List Unit) (p : MacroState) (reps : List (ℕ × ℕ × ℕ)) : List (Letter × StrandStart) :=
  reps.flatMap fun r => (List.range (min r.2.2 B.length)).map fun j => freshLetter p r.1 (r.2.1 + j)

/-- **A budget covering the intervals reads all their letters.** -/
theorem repFreshB_eq {B : List Unit} {p : MacroState} {reps : List (ℕ × ℕ × ℕ)}
    (hB : (reps.map fun r => r.2.2).sum ≤ B.length) : repFreshB B p reps = repFresh p reps := by
  unfold repFreshB repFresh
  refine List.flatMap_congr fun r hr => ?_
  have hle : r.2.2 ≤ (reps.map fun r => r.2.2).sum := List.le_sum_of_mem (List.mem_map_of_mem hr)
  rw [min_eq_left (hle.trans hB)]

/-- **A fresh letter is the letter of the drawing labelled by the fresh ribbon and the address of the copy of the
letter**, for a letter of a recipe word. -/
theorem freshLetter_virt (p : MacroState) {w s : ℕ} (hw : w ∈ recipeAddrs p) (hs : s < (p.1.1.word w).length) :
    freshLetter p w s = ((p.1.1.word w).getD s (0, false), (freshRibbon p, CutGraph.virtAddr p (w, s))) := by
  have hn : ¬ ((chainOccs p w).getD s (0, false)).1 < (ribbonProgram p).length := Nat.not_lt.mpr (chainOccs_ge p hw hs)
  unfold freshLetter nodeLabel CutGraph.virtAddr
  simp only [hn, ↓reduceIte]

end KeyRuns

end SymPlGH.Record.Direct
