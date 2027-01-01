module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScan
public import SymPlGH.Evaluation.Ordinary.Record.StrandFold
public import SymPlGH.Complexity.Structured.FramedListDropPrefix

/-!
# Programs for the walk of a plane tree code

Theorem 17.23: costed programs for the walk analysis of `CompilerScan` (the vertex
before every step, `walkVertices`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Geometry Strand

/-- Bits of a walk step. -/
abbrev stepCodeBits : BitEncoding WalkStep := prodBitEncoding natBitEncoding natBitEncoding

/-- Bits of a list of naturals. -/
abbrev natsBits : BitEncoding (List ℕ) := listBitEncoding natBitEncoding

/-- The state of the walk fold: stack, next fresh vertex, vertices so far. -/
abbrev WalkState := List ℕ × ℕ × List ℕ

/-- Bits of the walk state. -/
abbrev walkStateBits : BitEncoding WalkState :=
  prodBitEncoding natsBits (prodBitEncoding natBitEncoding natsBits)

/-- One step of the walk fold. -/
def walkStep (st : WalkState) (s : WalkStep) : WalkState :=
  ((if s.1 = 0 then st.2.1 :: st.1 else if s.1 = 1 then st.1.tail else st.1),
    (if s.1 = 0 then st.2.1 + 1 else st.2.1), st.2.2 ++ [st.1.headD 0])

/-- The client of the walk fold. -/
def walkClient : Program (WalkState × WalkStep) WalkState (prodBitEncoding walkStateBits stepCodeBits)
    walkStateBits := by
  let I := prodBitEncoding walkStateBits stepCodeBits
  let st := projectFirst walkStateBits stepCodeBits
  let s := projectSecond walkStateBits stepCodeBits
  let stack := (projectFirst natsBits _).comp st
  let next := (projectFirst natBitEncoding natsBits).comp ((projectSecond natsBits _).comp st)
  let out := (projectSecond natBitEncoding natsBits).comp ((projectSecond natsBits _).comp st)
  let tag := (projectFirst natBitEncoding natBitEncoding).comp s
  let isDown := equal.comp (tag.fanout (constant I natBitEncoding 0))
  let isUp := equal.comp (tag.fanout (constant I natBitEncoding 1))
  let pushed := (consFramedList natBitEncoding).comp (next.fanout stack)
  let popped := (dropFirstFramedList natBitEncoding).comp stack
  let stack' := (selectByBool natsBits).comp (isDown.fanout (pushed.fanout
    ((selectByBool natsBits).comp (isUp.fanout (popped.fanout stack)))))
  let next' := (selectByBool natBitEncoding).comp (isDown.fanout ((successor.comp next).fanout next))
  let head := (selectFramedListGetD natBitEncoding 0).comp ((constant I natBitEncoding 0).fanout stack)
  let out' := (appendFramedList natBitEncoding).comp (out.fanout
    ((singletonFramedList natBitEncoding).comp head))
  exact stack'.fanout (next'.fanout out')

/-- The walk client performs one walk step. -/
theorem walkClient_run (st : WalkState) (s : WalkStep) : walkClient.run (st, s) = walkStep st s := by
  obtain ⟨stack, next, out⟩ := st
  obtain ⟨t, e⟩ := s
  have hh : stack[0]?.getD 0 = stack.headD 0 := by cases stack <;> rfl
  by_cases h0 : t = 0
  · subst h0; simp [walkClient, walkStep, hh]
  · by_cases h1 : t = 1
    · subst h1; simp [walkClient, walkStep, hh, List.drop_one]
    · simp [walkClient, walkStep, h0, h1, hh]

/-- Folding the walk step computes the stack, the next vertex and the visited vertices. -/
theorem walkStep_foldl : ∀ (steps : List WalkStep) (stack : List ℕ) (next : ℕ) (out : List ℕ),
    (steps.foldl walkStep (stack, next, out)).2.2 = out ++ walkVerticesAux stack next steps
  | [], _, _, out => by simp [walkVerticesAux]
  | s :: rest, stack, next, out => by
    obtain ⟨t, e⟩ := s
    simp only [List.foldl_cons, walkStep]
    rw [walkStep_foldl rest]
    rcases t with _ | _ | t <;> simp [walkVerticesAux]

/-! ## The envelope -/

/-- The size of the sum of a list of naturals is at most the size of the list. -/
theorem natSize_listSum_le (L : List ℕ) : natBitEncoding.size L.sum ≤ natsBits.size L := by
  rw [listBitEncoding_size, tokenCount_eq]
  have : natBitEncoding.size L.sum ≤ (L.map fun x => natBitEncoding.size x + 1).sum := by
    induction L with
    | nil => exact Nat.le_of_eq rfl
    | cons x L ih =>
      simp only [List.map_cons, List.sum_cons]
      have := natBitEncoding_size_add_le x L.sum
      omega
  omega

/-- The bounds after `k` walk steps from `(S₀, n₀, O₀)`. -/
structure WalkGrowth (S₀ : List ℕ) (n₀ : ℕ) (O₀ : List ℕ) (k : ℕ) (st : WalkState) : Prop where
  stackLen : st.1.length ≤ S₀.length + k
  stackVal : ∀ x ∈ st.1, x ≤ S₀.sum + n₀ + k
  next : st.2.1 ≤ n₀ + k
  outPrefix : ∃ new, st.2.2 = O₀ ++ new ∧ new.length = k ∧ ∀ x ∈ new, x ≤ S₀.sum + n₀ + k

/-- A walk step grows the state boundedly. -/
theorem walkGrowth_step {S₀ : List ℕ} {n₀ : ℕ} {O₀ : List ℕ} {k : ℕ} {st : WalkState}
    (h : WalkGrowth S₀ n₀ O₀ k st) (s : WalkStep) : WalkGrowth S₀ n₀ O₀ (k + 1) (walkStep st s) := by
  obtain ⟨h1, h2, h3, new, hnew, hlen, hval⟩ := h
  have hhead : st.1.headD 0 ≤ S₀.sum + n₀ + k := by
    cases hs : st.1 with
    | nil => simp
    | cons x _ => exact h2 x (by simp [hs])
  have hhead' : st.1.head?.getD 0 ≤ S₀.sum + n₀ + k := by
    cases hs : st.1 with
    | nil => simp
    | cons x _ => exact h2 x (by simp [hs])
  refine ⟨?_, ?_, ?_, new ++ [st.1.headD 0], ?_, by simp [hlen], ?_⟩
  · simp only [walkStep]; split_ifs <;> (try simp only [List.length_cons, List.length_tail]) <;> omega
  · intro x hx
    simp only [walkStep] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := h2 x hx; omega
    · have := h2 x (List.mem_of_mem_tail hx); omega
    · have := h2 x hx; omega
  · simp only [walkStep]; split_ifs <;> omega
  · simp [walkStep, hnew]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := hval x hx; omega
    · simp at hx; omega

/-- Folding the walk step grows the state boundedly. -/
theorem walkGrowth_foldl (S₀ : List ℕ) (n₀ : ℕ) (O₀ : List ℕ) :
    ∀ (steps : List WalkStep) (st : WalkState) (k : ℕ), WalkGrowth S₀ n₀ O₀ k st →
      WalkGrowth S₀ n₀ O₀ (k + steps.length) (steps.foldl walkStep st)
  | [], _, _, h => h
  | s :: rest, st, k, h => by
    have := walkGrowth_foldl S₀ n₀ O₀ rest _ _ (walkGrowth_step h s)
    simp only [List.foldl_cons, List.length_cons]
    rwa [show k + (rest.length + 1) = k + 1 + rest.length by omega]

/-- The size of a walk state after bounded growth. -/
theorem walkGrowth_size {S₀ : List ℕ} {n₀ : ℕ} {O₀ : List ℕ} {k : ℕ} {st : WalkState}
    (h : WalkGrowth S₀ n₀ O₀ k st) :
    walkStateBits.size st ≤ 64 * (walkStateBits.size (S₀, n₀, O₀) + k + 1) ^ 2 := by
  obtain ⟨h1, h2, h3, new, hnew, hlen, hval⟩ := h
  set N₀ := walkStateBits.size (S₀, n₀, O₀)
  have e₀ : N₀ = 2 * natsBits.size S₀ + 1 + (2 * natBitEncoding.size n₀ + 1 + natsBits.size O₀) := by
    simp only [N₀, prodBitEncoding_size]
  have hS₀ : S₀.length ≤ natsBits.size S₀ := length_le_listSize natBitEncoding S₀
  have hk : natBitEncoding.size k ≤ k := by
    rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hsum := natSize_listSum_le S₀
  have hB : natBitEncoding.size (S₀.sum + n₀ + k) ≤ N₀ + k + 2 := by
    have a1 := natBitEncoding_size_add_le (S₀.sum + n₀) k
    have a2 := natBitEncoding_size_add_le S₀.sum n₀
    omega
  have hval' : ∀ x ∈ st.1, natBitEncoding.size x ≤ N₀ + k + 2 :=
    fun x hx => (natBitEncoding_size_mono (h2 x hx)).trans hB
  have hnew' : ∀ x ∈ new, natBitEncoding.size x ≤ N₀ + k + 2 :=
    fun x hx => (natBitEncoding_size_mono (hval x hx)).trans hB
  have sS := listSize_le_const natBitEncoding st.1 (N₀ + k + 2) hval'
  have sN := listSize_le_const natBitEncoding new (N₀ + k + 2) hnew'
  have hnext : natBitEncoding.size st.2.1 ≤ N₀ + k + 2 := by
    have := natBitEncoding_size_mono (show st.2.1 ≤ n₀ + k by omega)
    have := natBitEncoding_size_add_le n₀ k
    omega
  have happ := listBitEncoding_size_append natBitEncoding O₀ new
  have hst : walkStateBits.size st = 2 * natsBits.size st.1 + 1 +
      (2 * natBitEncoding.size st.2.1 + 1 + natsBits.size st.2.2) := by
    simp only [walkStateBits, prodBitEncoding_size]
  rw [hst, hnew]
  have p1 : st.1.length * (N₀ + k + 2 + 1) ≤ (N₀ + k) * (N₀ + k + 3) := by
    apply Nat.mul_le_mul (by omega) (by omega)
  have p2 : new.length * (N₀ + k + 2 + 1) ≤ k * (N₀ + k + 3) := by
    apply Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- A walk state grows from itself in zero steps. -/
theorem walkGrowth_zero (S₀ : List ℕ) (n₀ : ℕ) (O₀ : List ℕ) : WalkGrowth S₀ n₀ O₀ 0 (S₀, n₀, O₀) :=
  ⟨by simp, fun x hx => by have := List.le_sum_of_mem hx; simp only at this ⊢; omega, by simp,
    [], by simp, rfl, by simp⟩

/-- Iterating the walk client folds the walk step. -/
theorem walkClient_iterate (initial : WalkState) (consumed : List WalkStep) :
    stateAfter walkClient.run initial consumed = consumed.foldl walkStep initial := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons s rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [walkClient_run]; exact ih _

/-- The intermediate states of the walk client have size bounded by a quadratic majorant. -/
theorem walk_prefixBound :
    IntermediateStateSizeBound walkStateBits stepCodeBits walkClient.run (monomialMajorant 64 2) := by
  intro initial entries consumed remaining hsplit
  obtain ⟨S₀, n₀, O₀⟩ := initial
  rw [walkClient_iterate]
  have hg := walkGrowth_foldl S₀ n₀ O₀ consumed _ 0 (walkGrowth_zero S₀ n₀ O₀)
  rw [zero_add] at hg
  have hs := walkGrowth_size hg
  have hk : consumed.length ≤ (listBitEncoding stepCodeBits).size entries := by
    have h1 := length_le_listSize stepCodeBits entries
    have h2 : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  rw [monomialMajorant_eval, show (inputEncoding walkStateBits stepCodeBits).size ((S₀, n₀, O₀), entries) =
    2 * walkStateBits.size (S₀, n₀, O₀) + 1 + (listBitEncoding stepCodeBits).size entries from
      prodBitEncoding_size _ _ _]
  calc walkStateBits.size _ ≤ 64 * (walkStateBits.size (S₀, n₀, O₀) + consumed.length + 1) ^ 2 := hs
    _ ≤ 64 * (2 * walkStateBits.size (S₀, n₀, O₀) + 1 + (listBitEncoding stepCodeBits).size entries + 1) ^ 2 := by
        apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; omega

/-- **The vertex before every step of the walk.** -/
def walkVerticesProgram : Program (List WalkStep) (List ℕ) (listBitEncoding stepCodeBits) natsBits := by
  let I := listBitEncoding stepCodeBits
  let fold := threadedListFold walkStateBits stepCodeBits walkClient 64 2 walk_prefixBound
  exact ((projectSecond natBitEncoding natsBits).comp (projectSecond natsBits _)).comp
    (fold.comp ((constant I walkStateBits ([0], 1, [])).fanout (Program.identity I)))

/-- The walk vertices program computes the vertices of the walk. -/
theorem walkVerticesProgram_run (steps : List WalkStep) :
    walkVerticesProgram.run steps = walkVertices steps := by
  simp only [walkVerticesProgram, Program.comp_run, Program.fanout_run, constant_run,
    Program.identity_run, threadedListFold_run, foldWords_eq_stateAfter, walkClient_iterate,
    projectSecond_run]
  rw [walkStep_foldl]
  rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord
