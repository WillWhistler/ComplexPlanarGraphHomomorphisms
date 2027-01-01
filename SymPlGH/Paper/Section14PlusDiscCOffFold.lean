module

public import SymPlGH.Paper.Section14PlusDiscCOffStep

/-!
# The fold of the operations on the stack of frames, within a polynomial (proof of Lemma 14.36)

Every operation adds at most two frames or entries, and one step to the positions of the entries it joins, so after
`k` operations the stack has at most `2 k` frames and entries and every position has at most `k` steps; the numbers of
labels of the frames add up to at most the sum of the numbers read plus `k`, and every coordinate and number of labels
of an entry is at most that of its frame (`CoInv`, `coInv_foldl`). So every stack of the fold has a size at most a cube
of the size of its input (`coState_size_le`), and the fold is a program (`coFoldP`, `coFoldP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)

/-! ## The invariant of the stack -/

/-- The number of frames and entries of a stack. -/
def coCnt (s : List COffFrame) : ℕ := (s.map fun f => f.2.length + 1).sum

/-- The sum of the numbers of labels of the frames of a stack. -/
def coArs (s : List COffFrame) : ℕ := (s.map Prod.fst).sum

/-- The sum of the numbers of a list of operations, each plus one. -/
def coV (c : List COffOp) : ℕ := (c.map fun o => o.2 + 1).sum

/-- **The invariant of the stack after `k` operations**, the numbers of labels of its frames adding up to at most
`V`. -/
structure CoInv (k V : ℕ) (s : List COffFrame) : Prop where
  cnt : coCnt s ≤ 2 * k
  ars : coArs s ≤ V
  ent : ∀ f ∈ s, ∀ e ∈ f.2, e.1.length ≤ k ∧ e.2.1 + e.2.2 ≤ f.1

private theorem coSplit (s : List COffFrame) :
    (s.headD coNil).2.length + 1 + ((s.tail.headD coNil).2.length + 1) + coCnt s.tail.tail ≤ coCnt s + 2 ∧
      coArs s = (s.headD coNil).1 + (s.tail.headD coNil).1 + coArs s.tail.tail ∧
      (∀ f ∈ s.tail.tail, f ∈ s) ∧ (s.headD coNil ∈ s ∨ s.headD coNil = coNil) ∧
      (s.tail.headD coNil ∈ s ∨ s.tail.headD coNil = coNil) := by
  rcases s with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp [coCnt, coArs, coNil]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [coCnt, coNil]
    · simp [coArs, coNil]
    · intro f hf; simp at hf
    · simp
    · simp
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [coCnt]; omega
    · simp [coArs]; omega
    · intro f hf; simp only [List.tail_cons] at hf; simp [hf]
    · simp
    · simp

private theorem coEnt_of {k : ℕ} {s : List COffFrame} (h : ∀ f ∈ s, ∀ e ∈ f.2, e.1.length ≤ k ∧ e.2.1 + e.2.2 ≤ f.1)
    {F : COffFrame} (hF : F ∈ s ∨ F = coNil) : ∀ e ∈ F.2, e.1.length ≤ k ∧ e.2.1 + e.2.2 ≤ F.1 := by
  rcases hF with hF | rfl
  · exact h F hF
  · intro e he; simp [coNil] at he

private theorem coInv_join {k V : ℕ} {s : List COffFrame} (h : CoInv k V s) (sl sr : Step) :
    CoInv (k + 1) (V + 1) (coJoin sl sr (s.headD coNil) (s.tail.headD coNil) :: s.tail.tail) := by
  obtain ⟨hc, ha, hm, hF, hG⟩ := coSplit s
  have eF := coEnt_of h.ent hF
  have eG := coEnt_of h.ent hG
  refine ⟨?_, ?_, ?_⟩
  · have := h.cnt
    simp only [coCnt, List.map_cons, List.sum_cons, coJoin, List.length_cons, List.length_append,
      List.length_map] at hc this ⊢
    omega
  · have := h.ars
    simp only [coArs, List.map_cons, List.sum_cons, coJoin] at ha this ⊢
    omega
  · intro f hf e he
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [coJoin, List.mem_cons, List.mem_append, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · simp [coJoin]
      · have := eF e' he'
        simp only [coShift, coJoin, List.length_cons]; omega
      · have := eG e' he'
        simp only [coShift, coJoin, List.length_cons]; omega
    · have := h.ent f (hm f hf) e he
      omega

/-- **One operation keeps the invariant.** -/
theorem coInv_step {k V : ℕ} {s : List COffFrame} (h : CoInv k V s) (o : COffOp) :
    CoInv (k + 1) (V + (o.2 + 1)) (coStep s o) := by
  obtain ⟨hc, ha, hm, hF, hG⟩ := coSplit s
  unfold coStep
  split_ifs with h0 h1 h2 h3
  · refine ⟨?_, ?_, ?_⟩
    · have := h.cnt; simp only [coCnt, List.map_cons, List.sum_cons, coLeaf, List.length_cons,
        List.length_nil] at this ⊢; omega
    · have := h.ars; simp only [coArs, List.map_cons, List.sum_cons, coLeaf] at this ⊢; omega
    · intro f hf e he
      rcases List.mem_cons.mp hf with rfl | hf
      · simp only [coLeaf, List.mem_cons, List.not_mem_nil, or_false] at he; subst he; simp [coLeaf]
      · have := h.ent f hf e he; omega
  · have := coInv_join h .compL .compR
    exact ⟨this.cnt, by have := this.ars; omega, this.ent⟩
  · have := coInv_join h .tens_l .tens_r
    exact ⟨this.cnt, by have := this.ars; omega, this.ent⟩
  · have eF := coEnt_of h.ent hF
    have eG := coEnt_of h.ent hG
    refine ⟨?_, ?_, ?_⟩
    · have := h.cnt; simp only [coCnt, List.map_cons, List.sum_cons] at hc this ⊢; omega
    · have := h.ars; simp only [coArs, List.map_cons, List.sum_cons] at ha this ⊢; omega
    · intro f hf e he
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | hf
      · have := eG e he; omega
      · have := eF e he; omega
      · have := h.ent f (hm f hf) e he; omega
  · exact ⟨by have := h.cnt; omega, by have := h.ars; omega, fun f hf e he => by
      have := h.ent f hf e he; omega⟩

/-- **The invariant after the operations of a list.** -/
theorem coInv_foldl : ∀ (c : List COffOp) {k V : ℕ} {s : List COffFrame}, CoInv k V s →
    CoInv (k + c.length) (V + coV c) (c.foldl coStep s)
  | [], k, V, s, h => by simpa [coV] using h
  | o :: c, k, V, s, h => by
      have := coInv_foldl c (coInv_step h o)
      simp only [List.foldl_cons, List.length_cons, coV, List.map_cons, List.sum_cons] at this ⊢
      have e1 : k + 1 + c.length = k + (c.length + 1) := by omega
      have e2 : V + (o.2 + 1) + (c.map fun o => o.2 + 1).sum = V + (o.2 + 1 + (c.map fun o => o.2 + 1).sum) := by
        omega
      rw [e1, e2] at this
      exact this

theorem coInv_nil : CoInv 0 0 [] := ⟨by simp [coCnt], by simp [coArs], fun f hf => by simp at hf⟩

/-! ## The size of a stack -/

private theorem coNB (n : ℕ) : NB.size n = natBitEncoding.size n := rfl

private theorem coStepBits_size_le (s : Step) : stepBits.size s ≤ 2 := by
  rw [stepBits, injBits_size]
  have h : stepCode s ≤ 3 := by cases s <;> simp [stepCode]
  refine (natBitEncoding_size_mono h).trans ?_
  rw [natBitEncoding_size_eq_natSize]
  decide

private theorem coPath_size_le {k : ℕ} (p : List Step) (hp : p.length ≤ k) : stepsBits.size p ≤ 6 * k + 2 := by
  change (listBitEncoding stepBits).size p ≤ 6 * k + 2
  have := lsize_le_of_forall stepBits 2 p fun x _ => coStepBits_size_le x
  have h2 : p.length * (2 + 1) ≤ 3 * k := by omega
  omega

private theorem coMem_le_sum {f : COffFrame} {s : List COffFrame} (hf : f ∈ s) : f.1 ≤ coArs s := by
  unfold coArs
  exact List.le_sum_of_mem (List.mem_map_of_mem hf)

private theorem coLen_le_cnt {f : COffFrame} {s : List COffFrame} (hf : f ∈ s) : f.2.length + 1 ≤ coCnt s := by
  unfold coCnt
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨f, hf, rfl⟩)

private theorem coLength_le_cnt (s : List COffFrame) : s.length ≤ coCnt s := by
  induction s with
  | nil => simp
  | cons f s ih => simp only [coCnt, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- **The size of a stack with the invariant**, by the number of operations and the size of the bound of the
numbers. -/
theorem coState_size_of_inv {k V : ℕ} {s : List COffFrame} (h : CoInv k V s) :
    coStateB.size s ≤
      2 * (2 * k * (2 * natBitEncoding.size V + 2 * (2 * k * (12 * k + 3 * natBitEncoding.size V + 7 + 1) + 1) + 1 + 1) + 1) := by
  have hE : ∀ f ∈ s, ∀ e ∈ f.2, coEntB.size e ≤ 12 * k + 3 * natBitEncoding.size V + 7 := by
    intro f hf e he
    obtain ⟨hl, hv⟩ := h.ent f hf e he
    have hfV : f.1 ≤ V := (coMem_le_sum hf).trans h.ars
    have h1 := coPath_size_le e.1 hl
    have h2 : natBitEncoding.size e.2.1 ≤ natBitEncoding.size V := natBitEncoding_size_mono (by omega)
    have h3 : natBitEncoding.size e.2.2 ≤ natBitEncoding.size V := natBitEncoding_size_mono (by omega)
    simp only [coEntB, prodBitEncoding_size, coNB]
    omega
  have hF : ∀ f ∈ s, coFrameB.size f ≤ 2 * natBitEncoding.size V + 2 * (2 * k * (12 * k + 3 * natBitEncoding.size V + 7 + 1) + 1) + 1 := by
    intro f hf
    have hfV : f.1 ≤ V := (coMem_le_sum hf).trans h.ars
    have h1 : natBitEncoding.size f.1 ≤ natBitEncoding.size V := natBitEncoding_size_mono hfV
    have hl := lsize_le_of_forall coEntB (12 * k + 3 * natBitEncoding.size V + 7) f.2 (hE f hf)
    have hn : f.2.length ≤ 2 * k := by have := coLen_le_cnt hf; have := h.cnt; omega
    have hm : f.2.length * (12 * k + 3 * natBitEncoding.size V + 7 + 1) ≤ 2 * k * (12 * k + 3 * natBitEncoding.size V + 7 + 1) :=
      Nat.mul_le_mul_right _ hn
    simp only [coFrameB, prodBitEncoding_size, coNB]
    omega
  have hl := lsize_le_of_forall coFrameB _ s hF
  have hn : s.length ≤ 2 * k := (coLength_le_cnt s).trans h.cnt
  have hm := Nat.mul_le_mul_right (2 * natBitEncoding.size V + 2 * (2 * k * (12 * k + 3 * natBitEncoding.size V + 7 + 1) + 1) + 1 + 1) hn
  simp only [coStateB] at hl ⊢
  omega

private theorem coV_size_le : ∀ c : List COffOp, natBitEncoding.size (coV c) ≤ (c.map fun o => natBitEncoding.size o.2 + 3).sum
  | [] => by simp [coV]
  | o :: c => by
      have ih := coV_size_le c
      have h1 := natBitEncoding_size_add_le (o.2 + 1) (coV c)
      have h2 := natBitEncoding_size_succ_le o.2
      simp only [coV, List.map_cons, List.sum_cons] at ih h1 ⊢
      omega

private theorem coOps_size_ge : ∀ c : List COffOp,
    c.length + (c.map fun o => natBitEncoding.size o.2 + 3).sum ≤ 3 * (listBitEncoding coOpB).size c
  | [] => by simp
  | o :: c => by
      have ih := coOps_size_ge c
      simp only [coOpB] at ih ⊢
      rw [listBitEncoding_size_cons']
      simp only [prodBitEncoding_size, coNB, List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- **Every stack of the fold is at most a cube of the size of its input.** -/
theorem coState_size_le (c L : List COffOp) (hc : c.length ≤ L.length) (hv : coV c ≤ coV L) :
    coStateB.size (c.foldl coStep []) ≤
      1000 * ((prodBitEncoding coStateB (listBitEncoding coOpB)).size ([], L) + 1) ^ 3 := by
  have hi := coInv_foldl c coInv_nil
  simp only [Nat.zero_add] at hi
  have hs := coState_size_of_inv hi
  have hLN : (listBitEncoding coOpB).size L ≤ (prodBitEncoding coStateB (listBitEncoding coOpB)).size ([], L) := by
    simp only [prodBitEncoding_size]; omega
  generalize (prodBitEncoding coStateB (listBitEncoding coOpB)).size ([], L) = N at hLN ⊢
  have hg := coOps_size_ge L
  have hg' := lsize_ge_length coOpB L
  have hk : c.length ≤ N := by omega
  have hS : natBitEncoding.size (coV c) ≤ 3 * N := by
    have := natBitEncoding_size_mono hv
    have := coV_size_le L
    omega
  generalize c.length = k at hk hs
  generalize natBitEncoding.size (coV c) = S at hS hs
  have h1 : 2 * k * (12 * k + 3 * S + 7 + 1) ≤ 2 * (N + 1) * (30 * (N + 1)) := by
    apply Nat.mul_le_mul <;> omega
  have h2 : 2 * k * (2 * S + 2 * (2 * k * (12 * k + 3 * S + 7 + 1) + 1) + 1 + 1) ≤
      2 * (N + 1) * (6 * (N + 1) + 2 * (2 * (N + 1) * (30 * (N + 1)) + 1) + 2) := by
    apply Nat.mul_le_mul <;> omega
  have h3 : 2 * (2 * (N + 1) * (6 * (N + 1) + 2 * (2 * (N + 1) * (30 * (N + 1)) + 1) + 2) + 1) ≤
      1000 * (N + 1) ^ 3 := by
    have : 1 ≤ N + 1 := by omega
    nlinarith [this]
  omega

/-! ## The fold as a program -/

/-- **The fold of the operations on the stack of frames, as a program.** -/
def coFoldP : Program (List COffOp) (List COffFrame) (listBitEncoding coOpB) coStateB :=
  (boundedFold coStateB coOpB coStepP [] 1000 3).comp ((constant _ _ []).fanout (Program.identity _))

theorem coFoldP_run (L : List COffOp) : coFoldP.run L = L.foldl coStep [] := by
  have hfun : (fun s o => coStepP.run (s, o)) = coStep := funext fun s => funext fun o => coStepP_run s o
  simp only [coFoldP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run]
  · rw [hfun]
  intro consumed remaining h
  unfold stateAfter
  rw [hfun]
  have hl : consumed.length ≤ L.length := by rw [h]; simp
  have hv : coV consumed ≤ coV L := by rw [h]; simp [coV]
  exact coState_size_le consumed L hl hv

end SymPlGH.Paper.Section14Record
