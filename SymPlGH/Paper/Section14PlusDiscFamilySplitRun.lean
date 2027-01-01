module

public import SymPlGH.Paper.Section14PlusDiscFamilySplitCursor

/-! Exact stopping time bound for the split of a symbolic string. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


private theorem two_children (W : WordProgram) (q : ℕ × Bool) :
    (childPorts W q).length ≤ 2 := by
  unfold childPorts
  cases W.getD q.1 .empty <;> cases q.2 <;>
    simp only [partIf, Bool.false_eq_true, ↓reduceIte] <;> (try split_ifs) <;> simp

private theorem inside_split (W : WordProgram) (q : ℕ × Bool) (n : ℕ) (h : n < pLen W q) :
    q.1 < W.length := by
  by_contra hc
  have he : W.word q.1 = [] := by
    unfold WordProgram.word
    rw [List.getD_eq_default]
    rw [WordProgram.reads_length]
    omega
  simp [pLen, portWordAt, he, WordNode.dualWord] at h

theorem splitTick_cons (W : WordProgram) (n : ℕ) (q : ℕ × Bool)
    (l acc : List (ℕ × Bool)) :
    splitTick W (wordLens W) (n, q :: l, acc) =
      if pLen W q ≤ n then (n - pLen W q, l, acc ++ [q])
      else if n = 0 then (n, q :: l, acc) else (n, childPorts W q ++ l, acc) := by
  have hlen : (wordLens W).getD q.1 0 = pLen W q := by
    rw [← word_length]
    cases h : q.2 <;> simp [h, pLen, portWordAt, WordNode.dualWord]
  simp only [splitTick, hlen]

/-- Split the active list while leaving the tail in place. A nonempty
tail is allowed when the cut lies strictly inside the active list.
Each descent adds at most two children and uses one level of fuel. -/
theorem splitTick_exact (W : WordProgram) (k f : ℕ) (w tail acc : List (ℕ × Bool)) (n : ℕ)
    (hb : ∀ q ∈ w, 0 < pLen W q → q.1 < f)
    (ht : n < (spellP W w).length ∨ tail = [])
    (hk : w.length + 2 * f ≤ k) :
    splitResult ((splitTick W (wordLens W))^[k] (n, w ++ tail, acc)) =
      (acc ++ (splitL W (splitF W f) w n).1, (splitL W (splitF W f) w n).2 ++ tail) := by
  induction k using Nat.strong_induction_on generalizing f w tail acc n with
  | _ k ih =>
  cases w with
  | nil =>
    have ht' : tail = [] := by simpa [spellP] using ht
    subst tail
    rw [Function.iterate_fixed (by rfl)]
    simp [splitResult, splitL]
  | cons q w =>
    rw [List.length_cons] at hk
    obtain ⟨k,rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    rw [List.cons_append, splitL]
    by_cases h : n < pLen W q
    · have hq := hb q List.mem_cons_self (by omega)
      obtain ⟨f,rfl⟩ : ∃ j, f = j + 1 := ⟨f-1, by omega⟩
      rw [ite_eq_left h, splitF, ite_eq_right (Nat.not_le.mpr h)]
      by_cases h0 : n = 0
      · have hfix : splitTick W (wordLens W) (n,q :: (w ++ tail),acc) = (n,q :: (w ++ tail),acc) := by
          rw [splitTick_cons, ite_eq_right (Nat.not_le.mpr h), ite_eq_left h0]
        rw [ite_eq_left h0, Function.iterate_fixed hfix]
        simp [splitResult]
      · have hi := inside_split W q n h
        have hc : ∀ c ∈ childPorts W q, 0 < pLen W c → c.1 < f :=
          fun c hc _ => lt_of_lt_of_le (childPorts_lt q hi (by omega) c hc) (by omega)
        have ht' : n < (spellP W (childPorts W q)).length := by
          rw [spellP_childPorts q hi]
          exact h
        rw [ite_eq_right h0, Function.iterate_succ_apply, splitTick_cons,
          ite_eq_right (Nat.not_le.mpr h), ite_eq_right h0,
          ih k (by omega) f _ (w ++ tail) acc n hc (Or.inl ht') (by have := two_children W q; omega)]
        simp only [List.append_assoc]
    · have htail : n - pLen W q < (spellP W w).length ∨ tail = [] := by
        rcases ht with ht | ht
        · left
          rw [show spellP W (q::w) = portWordAt W q ++ spellP W w from List.flatMap_cons,
            List.length_append] at ht
          unfold pLen at h ⊢
          omega
        · exact Or.inr ht
      rw [ite_eq_right h, Function.iterate_succ_apply, splitTick_cons,
        ite_eq_left (Nat.le_of_not_lt h), ih k (by omega) f w tail (acc ++ [q]) (n-pLen W q)
          (fun x hx => hb x (List.mem_cons_of_mem _ hx)) htail (by omega)]
      simp only [List.append_assoc, List.singleton_append]

/-- For the whole input, the length of the port list and two steps per
program node suffice, even when the cut exceeds the total length. -/
theorem splitTick_sSplit (W : WordProgram) (w : List (ℕ × Bool)) (n : ℕ) :
    splitResult ((splitTick W (wordLens W))^[w.length + 2 * W.length] (n,w,[])) =
      sSplit W w n := by
  simpa only [List.append_nil, List.nil_append, Prod.mk.eta, sSplit] using
    splitTick_exact W (w.length + 2 * W.length) W.length w [] [] n
      (fun q _ h => inside_split W q 0 h) (Or.inr rfl) le_rfl

/-- The two pieces together use at most one new port per level. -/
theorem splitL_length_le (W : WordProgram) (f : ℕ) (w : List (ℕ × Bool)) (n : ℕ) :
    (splitL W (splitF W f) w n).1.length + (splitL W (splitF W f) w n).2.length ≤ w.length + f := by
  induction f using Nat.strong_induction_on generalizing n w with
  | _ f ih =>
  induction w generalizing n with
  | nil => simp [splitL]
  | cons q w inner =>
    rw [splitL]
    split
    · cases f with
      | zero => simp [splitF, Nat.add_comm]
      | succ f =>
        rw [splitF]
        have h := ih f (Nat.lt_succ_self f) (childPorts W q) n
        have h2 := two_children W q
        split_ifs <;> simp only [List.length_nil, List.length_cons, List.length_append] <;> omega
    · have h := inner (n - pLen W q)
      simp only [List.length_cons]
      omega

end SymPlGH.Paper.Section14Record
