module

public import SymPlGH.Paper.Section14RecordProgramOpsNormCross

/-!
# Bounds kept by the rules of the normal form (proof of Lemma 14.23, `Trees`)

Along the fold of the normal form from a program `ws₀` and a fresh key `k₀`, with the numbers of the tree at most
`M`, after `n` rules: the numbers of the trees other than the counts of further legs (`RTree.Payload`) are at most
`K + 3n` (`K = M + k₀ + |ws₀| + 3`); the program is `ws₀` followed by at most `3n` nodes of numbers at most
`K + 3n`; the fresh key is at most `k₀ + n`; the numbers of the steps are at most `K + 3n` or, for the lengths of
strings, at most `2^(|ws₀| + 3n)` (`wordLens_le`). With the measure `2 |code| + |steps|` the rules add at most `10`
(`normGood`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (wordLens nodeLen)

/-! ## Lengths of strings -/

theorem wordLens_foldl_le : ∀ (ws : WordProgram) (acc : List ℕ), (∀ x ∈ acc, x ≤ 2 ^ acc.length) →
    ∀ x ∈ ws.foldl (fun acc w => acc ++ [nodeLen acc w]) acc, x ≤ 2 ^ (acc.length + ws.length)
  | [], acc, h => by simpa using h
  | w :: ws, acc, h => by
      have hg : ∀ i, acc.getD i 0 ≤ 2 ^ acc.length := by
        intro i
        rw [List.getD_eq_getElem?_getD]
        rcases e : acc[i]? with _ | y
        · simp
        · exact h y (List.mem_of_getElem? e)
      have hn : nodeLen acc w ≤ 2 ^ (acc.length + 1) := by
        rw [pow_succ]
        have h1 : 1 ≤ 2 ^ acc.length := Nat.one_le_two_pow
        cases w with
        | empty => simp [nodeLen]
        | letter a b => simp only [nodeLen]; omega
        | cat x y => simp only [nodeLen]; have := hg x; have := hg y; omega
        | dual x => simp only [nodeLen]; have := hg x; omega
      have h' : ∀ x ∈ acc ++ [nodeLen acc w], x ≤ 2 ^ (acc ++ [nodeLen acc w]).length := by
        intro x hx
        simp only [List.length_append, List.length_singleton]
        rcases List.mem_append.1 hx with hx | hx
        · exact (h x hx).trans (Nat.pow_le_pow_right (by omega) (by omega))
        · rw [List.mem_singleton] at hx; omega
      have := wordLens_foldl_le ws (acc ++ [nodeLen acc w]) h'
      simp only [List.foldl_cons, List.length_cons, List.length_append, List.length_singleton] at this ⊢
      intro x hx
      have := this x hx
      simp only [List.length_nil] at this
      rwa [show acc.length + (0 + 1) + ws.length = acc.length + (ws.length + 1) by omega] at this

/-- **The length of every string of a program is at most `2^|ws|`.** -/
theorem wordLens_le (ws : WordProgram) (i : ℕ) : (wordLens ws).getD i 0 ≤ 2 ^ ws.length := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : (wordLens ws)[i]? with _ | y
  · simp
  · have := wordLens_foldl_le ws [] (by simp) y (List.mem_of_getElem? e)
    simpa using this

/-! ## The numbers of a tree -/

mutual
/-- **The numbers of a tree other than the counts of further legs are at most `P`.** -/
def RTree.Payload (P : ℕ) : RTree → Prop
  | .equality cs => RForest.Payload P cs
  | .crossing key p _ c => key ≤ P ∧ p ≤ P ∧ RTree.Payload P c
  | .readout key k p d => key ≤ P ∧ k ≤ P ∧ p ≤ P ∧ d ≤ P
  | .corner c => c ≤ P

/-- The numbers of the trees of a forest other than the counts of further legs are at most `P`. -/
def RForest.Payload (P : ℕ) : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.Payload P t ∧ RForest.Payload P rest
end

mutual
theorem RTree.Payload.mono {P Q : ℕ} (h : P ≤ Q) : ∀ {t : RTree}, t.Payload P → t.Payload Q
  | .equality cs, ht => RForest.Payload.mono h (t := cs) ht
  | .crossing _ _ _ c, ht => ⟨ht.1.trans h, ht.2.1.trans h, RTree.Payload.mono h (t := c) ht.2.2⟩
  | .readout _ _ _ _, ht => ⟨ht.1.trans h, ht.2.1.trans h, ht.2.2.1.trans h, ht.2.2.2.trans h⟩
  | .corner _, ht => le_trans (by exact ht) h

theorem RForest.Payload.mono {P Q : ℕ} (h : P ≤ Q) : ∀ {t : RForest}, t.Payload P → t.Payload Q
  | .nil, _ => trivial
  | .cons t rest, ht => ⟨RTree.Payload.mono h (t := t) ht.1, RForest.Payload.mono h (t := rest) ht.2⟩
end

theorem RForest.length_le_code : ∀ cs : RForest, cs.length ≤ cs.code.length
  | .nil => le_refl _
  | .cons t rest => by
      have := RForest.length_le_code rest
      have : 1 ≤ t.code.length := by cases t <;> simp [RTree.code]
      simp [RForest.length, RForest.code]; omega

mutual
/-- **Every token of a tree is a number of it, a count of further legs or a tag.** -/
theorem RTree.Payload.tokens {P : ℕ} : ∀ {t : RTree}, t.Payload P → ∀ y ∈ t.code, y ≤ P + t.code.length + 3
  | .equality cs, ht, y, hy => by
      simp only [RTree.code, List.mem_cons] at hy
      have := RForest.length_le_code cs
      rcases hy with rfl | rfl | hy
      · omega
      · simp [RTree.code]; omega
      · have := RForest.Payload.tokens (t := cs) ht y hy
        simp [RTree.code]; omega
  | .crossing key p inv c, ht, y, hy => by
      simp only [RTree.code, List.mem_cons] at hy
      have := ht.1; have := ht.2.1
      rcases hy with rfl | rfl | rfl | rfl | hy
      · omega
      · omega
      · omega
      · cases inv <;> simp <;> omega
      · have := RTree.Payload.tokens (t := c) ht.2.2 y hy
        simp [RTree.code]; omega
  | .readout key k p d, ht, y, hy => by
      simp only [RTree.code, List.mem_cons, List.not_mem_nil, or_false] at hy
      have := ht.1; have := ht.2.1; have := ht.2.2.1; have := ht.2.2.2
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
  | .corner c, ht, y, hy => by
      simp only [RTree.code, List.mem_cons, List.not_mem_nil, or_false] at hy
      have : c ≤ P := ht
      rcases hy with rfl | rfl <;> omega

theorem RForest.Payload.tokens {P : ℕ} : ∀ {t : RForest}, t.Payload P → ∀ y ∈ t.code, y ≤ P + t.code.length + 3
  | .nil, _, y, hy => by simp [RForest.code] at hy
  | .cons t rest, ht, y, hy => by
      simp only [RForest.code, List.mem_append] at hy
      rcases hy with hy | hy
      · have := RTree.Payload.tokens (t := t) ht.1 y hy
        simp [RForest.code]; omega
      · have := RForest.Payload.tokens (t := rest) ht.2 y hy
        simp [RForest.code]; omega
end

theorem RForest.payload_ofTrees {P : ℕ} : ∀ {ts : List RTree}, (∀ t ∈ ts, t.Payload P) →
    (RForest.ofTrees ts).Payload P
  | [], _ => trivial
  | t :: ts, h => ⟨h t (List.mem_cons_self ..), RForest.payload_ofTrees fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem collapse_payload {P : ℕ} {l : List RTree} (h : ∀ t ∈ l, t.Payload P) : (RTree.collapse l).Payload P := by
  rcases l with _ | ⟨t, _ | ⟨u, ts⟩⟩
  · trivial
  · exact h t (List.mem_singleton_self t)
  · exact RForest.payload_ofTrees h

theorem collapse_code_length (l : List RTree) :
    (RTree.collapse l).code.length ≤ (l.map fun t => t.code.length).sum + 2 := by
  rw [collapse_code]
  rcases l with _ | ⟨t, _ | ⟨u, ts⟩⟩
  · simp
  · simp
  · simp [List.length_flatten, Function.comp_def]

end SymPlGH.Paper.Section14Record
