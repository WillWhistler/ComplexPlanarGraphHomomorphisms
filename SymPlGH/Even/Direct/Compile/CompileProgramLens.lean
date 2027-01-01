module

public import SymPlGH.Even.Direct.Compile.CompileProgramPieceStep

/-!
# The pass of lengths as a program

See Lemma 14.34. The lengths of the expansions of all nodes of a decorated program
(`lensOf`) by one threaded fold (`lensProgram`). A length at most doubles from one node to the next,
so after `j` nodes every length is below `2 ^ (n + j)`, `n` the size of the input, and the state is
quadratic in `n` (`lens_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- **One step of the pass of lengths**, input `(lengths, node)`. -/
def lensStepProgram : Program (List ℕ × DecoNode) (List ℕ) (prodBitEncoding LNB decoNodeBits) LNB :=
  let I := prodBitEncoding LNB decoNodeBits
  let acc : Program _ (List ℕ) I LNB := projectFirst _ _
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := decoCodeProgram.comp (projectSecond _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a1 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let a2 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let g (j : Program _ ℕ I NB) : Program _ ℕ I NB := (selectFramedListGetD NB 0).comp (j.fanout acc)
  let isTag (t : ℕ) : Program _ Bool I BB := eqP tag (constant I NB t)
  let v : Program _ ℕ I NB :=
    ifProgram (isTag 1) (constant I NB 1) (ifProgram (isTag 2) (add.comp ((g a1).fanout (g a2)))
      (ifProgram (isTag 3) (g a1) (ifProgram (isTag 4) (g a2) (constant I NB 0))))
  (appendFramedList NB).comp (acc.fanout ((singletonFramedList NB).comp v))

/-- Running the program `lensStepProgram` on `(acc,x)` returns `lensStep acc x`. -/
theorem lensStepProgram_run (acc : List ℕ) (x : DecoNode) : lensStepProgram.run (acc,x) = lensStep acc x := by
  simp only [lensStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, singletonFramedList_run, ifProgram_run, eqP_run, constant_run, selectFramedListGetD_run,
    decoCodeProgram_run, add_run]
  unfold lensStep
  rcases x with _ | ⟨⟨x,o⟩,⟨y,z⟩⟩ | ⟨l,r⟩ | j | ⟨h,j⟩ <;> simp [decoNodeCode, lenRead, List.getD_eq_getElem?_getD]

/-- A number of bit size at most `m` is below `2 ^ m`. -/
theorem lt_two_pow_of_size {v m : ℕ} (h : natBitEncoding.size v ≤ m) : v < 2 ^ m := by
  rw [natBitEncoding_size_eq_natSize] at h
  exact Nat.size_le.mp h

/-- A number below `2 ^ m` has bit size at most `m`. -/
theorem size_le_of_lt_two_pow {v m : ℕ} (h : v < 2 ^ m) : natBitEncoding.size v ≤ m := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr h

/-- One length step at most doubles the bound on the lengths. -/
theorem lensStep_bound {B : ℕ} (hB : 1 ≤ B) {acc : List ℕ} (h : ∀ v ∈ acc, v < B) (x : DecoNode) :
    ∀ v ∈ lensStep acc x, v < 2 * B := by
  have hg : ∀ j, acc.getD j 0 < B := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases hj : acc[j]? with
    | none => simp; omega
    | some v => exact h v (List.mem_of_getElem? hj)
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · have := h v hv; omega
  · rw [List.mem_singleton.mp hv]
    rcases x with _ | p | ⟨l,r⟩ | j | ⟨g,j⟩ <;> simp only [lenRead]
    · omega
    · omega
    · have := hg l; have := hg r; omega
    · have := hg j; omega
    · have := hg j; omega

/-- Folding the length step over `n` nodes multiplies the bound by `2 ^ n`. -/
theorem lensFold_bound : ∀ (xs : List DecoNode) (acc : List ℕ) (m : ℕ), (∀ v ∈ acc, v < 2 ^ m) →
    (∀ v ∈ xs.foldl lensStep acc, v < 2 ^ (m + xs.length)) ∧ (xs.foldl lensStep acc).length = acc.length + xs.length
  | [], acc, m, h => ⟨by simpa using h,by simp⟩
  | x :: xs, acc, m, h => by
    have h' := lensStep_bound (B := 2 ^ m) (Nat.one_le_two_pow) h x
    have h'' : ∀ v ∈ lensStep acc x, v < 2 ^ (m + 1) := by
      intro v hv; rw [pow_succ]; have := h' v hv; omega
    obtain ⟨g1,g2⟩ := lensFold_bound xs (lensStep acc x) (m + 1) h''
    refine ⟨?_,?_⟩
    · intro v hv
      rw [List.foldl_cons] at hv
      have := g1 v hv
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · rw [List.foldl_cons, g2]
      simp [lensStep]
      omega

/-- The constant of the prefix bound of the pass of lengths. -/
def lensConstant : ℕ := 20

/-- The intermediate states of the length fold are bounded by a monomial in the input size. -/
theorem lens_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound LNB decoNodeBits lensStepProgram.run (monomialMajorant lensConstant 2) := by
  intro acc entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding LNB decoNodeBits).size (acc,entries) =
      2 * LNB.size acc + 1 + (listBitEncoding decoNodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding LNB decoNodeBits).size (acc,entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter lensStepProgram.run acc consumed = consumed.foldl lensStep acc := by
    simp only [TM2ThreadedListFold.stateAfter, lensStepProgram_run]
  rw [run]
  have hacc : ∀ v ∈ acc, v < 2 ^ n := by
    intro v hv
    have : natBitEncoding.size v ≤ LNB.size acc := elementSize_le_listBitEncodingSize NB hv
    exact lt_two_pow_of_size (by omega)
  obtain ⟨g1,g2⟩ := lensFold_bound consumed acc n hacc
  have hl : acc.length + consumed.length ≤ n := by
    have : acc.length ≤ LNB.size acc := length_le_listBitEncodingSize NB acc
    have : entries.length ≤ (listBitEncoding decoNodeBits).size entries := length_le_listBitEncodingSize _ entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hsz : LNB.size (consumed.foldl lensStep acc) ≤ 2 * ((consumed.foldl lensStep acc).length * (2 * n + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun v hv => size_le_of_lt_two_pow ((g1 v hv).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [g2] at hsz
  have k1 : (acc.length + consumed.length) * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul hl (le_refl _)
  have k2 : 2 * (n * (2 * n + 1) + 1) ≤ 20 * (n + 1) ^ 2 := by nlinarith
  calc LNB.size (consumed.foldl lensStep acc) ≤ 20 * (n + 1) ^ 2 := by omega
    _ = (monomialMajorant lensConstant 2).eval n := by rw [monomialMajorant_eval, lensConstant]

/-- **The lengths of the expansions of all nodes**, by one pass. -/
def lensProgram : Program DecoProgram (List ℕ) decoProgramBits LNB :=
  (threadedListFold LNB decoNodeBits lensStepProgram lensConstant 2 lens_prefixBound).comp
    ((constant _ LNB []).fanout (Program.identity _))

/-- Running the program `lensProgram` on `ps` returns `lensOf ps`. -/
theorem lensProgram_run (ps : DecoProgram) : lensProgram.run ps = lensOf ps := by
  simp only [lensProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, TM2ThreadedListFold.foldWords, lensStepProgram_run]
  rfl

end SymPlGH.Record.Direct.CompileProg
