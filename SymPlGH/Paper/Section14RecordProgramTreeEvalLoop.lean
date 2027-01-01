module

public import SymPlGH.Paper.Section14RecordProgramTreeEvalMachine
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# The evaluation of a tree by a fold of its steps (proof of Lemma 14.22)

Along the steps of the evaluation every number of the state is a token of the tree, a number of the program, an
entry of the tables or a fixed line, the tokens left and the open nodes together never outnumber the tokens, and at
most one node is peeled per step (`Good`, `good_step`). So the states have polynomially many bits
(`stBits_size_le`), and the steps are folded by `cappedThreadFold` (`evalLoop`, `evalLoop_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

namespace TreeEval

/-! ## The numbers of the state stay bounded -/

/-- **A state of bounded numbers**: every number at most `M`, the tokens left and the open nodes at most `L`, the
peeled nodes at most `k`. -/
structure Good (M L k : ℕ) (s : St) : Prop where
  rest : ∀ t ∈ s.rest, t ≤ M
  len : s.rest.length + s.stack.length ≤ L
  stack : ∀ f ∈ s.stack, f.1 ≤ M ∧ f.2.1 ≤ M ∧ f.2.2 ≤ M
  mode : s.mode ≤ M
  p : s.p ≤ M
  d : s.d ≤ M
  v : s.v ≤ M
  xs : ∀ x ∈ s.xs, x ≤ M
  xsLen : s.xs.length ≤ k
  pend : ∀ u ∈ s.pend, u ≤ M
  res : ∀ u ∈ s.res, u ≤ M

/-- **The data of the evaluation have numbers at most `M`.** -/
structure CtxBounded (c : Ctx) (M : ℕ) : Prop where
  two : 2 ≤ M
  tabs : ∀ pr ∈ c.tabs, (∀ e ∈ pr.1, e ≤ M) ∧ ∀ e ∈ pr.2, e ≤ M
  idP : (∀ e ∈ c.idP.1, e ≤ M) ∧ ∀ e ∈ c.idP.2, e ≤ M
  unitS : c.unitS ≤ M
  copyS : ∀ a b, c.copyS a b ≤ M
  decS : ∀ k, c.decS k ≤ M
  ws : ∀ q, (SymPlGH.Record.Direct.wordNodeCode (nodeAt c.ws q)).2.1 ≤ M ∧
    (SymPlGH.Record.Direct.wordNodeCode (nodeAt c.ws q)).2.2 ≤ M

variable {c : Ctx} {M : ℕ}

theorem getD_le {l : List ℕ} (h : ∀ e ∈ l, e ≤ M) (i : ℕ) : l.getD i 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : l[i]? with _ | x
  · simp
  · exact h x (List.mem_of_getElem? e)

theorem tabAt_le (hc : CtxBounded c M) (q : ℕ) (dual : Bool) (i : ℕ) : tabAt (tabOf c q dual) i ≤ M := by
  have hp : (∀ e ∈ (c.tabs.getD q c.idP).1, e ≤ M) ∧ ∀ e ∈ (c.tabs.getD q c.idP).2, e ≤ M := by
    rw [List.getD_eq_getElem?_getD]
    rcases e : c.tabs[q]? with _ | pr
    · exact hc.idP
    · exact hc.tabs pr (List.mem_of_getElem? e)
  unfold tabAt tabOf
  split
  · exact getD_le hp.2 i
  · exact getD_le hp.1 i

/-- **One step keeps the numbers bounded**, with one more peeled node at most. -/
theorem good_step (hc : CtxBounded c M) {L k : ℕ} {s : St} (h : Good M L k s) : Good M L (k + 1) (step c s) := by
  obtain ⟨hr, hl, hs, hm, hp, hd, hv, hx, hxl, hpe, hre⟩ := h
  have h2M := hc.two
  unfold step
  rcases hps : s.pend with _ | u
  · simp only
    by_cases h1 : s.mode = 1
    · rw [if_pos h1]
      unfold peelStep
      by_cases hd0 : s.d = 0
      · rw [if_pos hd0]; exact ⟨hr, hl, hs, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simp [hps], hre⟩
      · rw [if_neg hd0]
        split
        · rename_i l x h1'
          split
          · rename_i y z h2
            have e1 := hc.ws s.p
            have e2 := hc.ws l
            rw [h1'] at e1
            rw [h2] at e2
            simp only [SymPlGH.Record.Direct.wordNodeCode] at e1 e2
            refine ⟨hr, hl, hs, hm, e2.2, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), hv, ?_, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simp [hps], hre⟩
            intro w hw
            rcases List.mem_cons.1 hw with rfl | hw
            · exact e1.2
            · exact hx w hw
          · exact ⟨hr, hl, hs, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simp [hps], hre⟩
        · exact ⟨hr, hl, hs, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simp [hps], hre⟩
    · rw [if_neg h1]
      by_cases h2 : s.mode = 2
      · rw [if_pos h2]
        unfold applyStep
        rcases hxs : s.xs with _ | ⟨x, xs⟩
        · exact ⟨hr, hl, hs, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), hp, hd, hv, by simp, by simp, by simpa using hv, hre⟩
        · rw [hxs] at hx hxl
          refine ⟨hr, hl, hs, hm, hp, hd, tabAt_le hc _ _ _, fun w hw => hx w (by simp [hw]), by simp at hxl ⊢; omega,
            by simp [hps], hre⟩
      · rw [if_neg h2]
        unfold tokenStep
        rcases hrs : s.rest with _ | ⟨t, R⟩
        · exact ⟨hr, hl, hs, hm, hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simp [hps], hre⟩
        · rw [hrs] at hr hl
          have hR : ∀ e ∈ R, e ≤ M := fun e he => hr e (by simp [he])
          have hRd : ∀ n, ∀ e ∈ R.drop n, e ≤ M := fun n e he => hR e (List.mem_of_mem_drop he)
          have hRl : ∀ n, (R.drop n).length ≤ R.length := fun n => by simp
          simp only [List.length_cons] at hl
          simp only []
          split_ifs with h0 hk h1' h2'
          · exact ⟨hRd 1, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), hs, hm, hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simpa using hc.unitS, hre⟩
          · refine ⟨hRd 1, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), ?_, hm, hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simp [hps], hre⟩
            intro f hf
            rcases List.mem_cons.1 hf with rfl | hf
            · exact ⟨by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), getD_le hR 0, hc.unitS⟩
            · exact hs f hf
          · refine ⟨hRd 3, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), ?_, hm, hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simp [hps], hre⟩
            intro f hf
            rcases List.mem_cons.1 hf with rfl | hf
            · exact ⟨by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), getD_le hR 1, getD_le hR 2⟩
            · exact hs f hf
          · exact ⟨hRd 4, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), hs, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), getD_le hR 2, getD_le hR 3, hc.decS _, by simp,
              by simp, by simp [hps], hre⟩
          · exact ⟨hRd 1, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), hs, hm, hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simpa using hc.unitS, hre⟩
  · simp only
    unfold retStep
    have hu : u ≤ M := hpe u (by simp [hps])
    rcases hst : s.stack with _ | ⟨⟨f, r, a⟩, S⟩
    · exact ⟨hr, by rw [hst] at hl; simpa using hl, by simp, hm, hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simp, by simpa using hu⟩
    · rw [hst] at hl hs
      obtain ⟨hf1, hf2, hf3⟩ := hs (f, r, a) (by simp)
      simp only at hf1 hf2 hf3
      have hS : ∀ g ∈ S, g.1 ≤ M ∧ g.2.1 ≤ M ∧ g.2.2 ≤ M := fun g hg => hs g (by simp [hg])
      simp only [List.length_cons] at hl
      simp only []
      split_ifs with h0 h1
      · exact ⟨hr, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), hS, hm, hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simpa using hc.copyS u a, hre⟩
      · refine ⟨hr, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), ?_, hm, hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simp, hre⟩
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by dsimp only; omega, hc.copyS u a⟩
        · exact hS g hg
      · exact ⟨hr, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), hS, hm, hp, hd, hv, hx, by (first | omega | (dsimp only; omega) | (simp; omega) | (dsimp only; simp; omega) | simp | (simp [hps])), by simpa using tabAt_le hc r (a == 0) u, hre⟩

theorem good_iterate (hc : CtxBounded c M) {L : ℕ} {s : St} (h : Good M L 0 s) :
    ∀ k, Good M L k ((step c)^[k] s)
  | 0 => h
  | k + 1 => by rw [Function.iterate_succ_apply']; exact good_step hc (good_iterate hc h k)

/-! ## The bits of a state -/

theorem nb_le {M x : ℕ} (h : x ≤ M) : NB.size x ≤ Nat.size M := by
  rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le_size h

theorem lnb_le {M : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x ≤ M) : LNB.size l ≤ 2 * (l.length * (Nat.size M + 1) + 1) :=
  listBitEncoding_size_le natBitEncoding l _ fun x hx => nb_le (h x hx)

theorem onb_le {M : ℕ} (o : Option ℕ) (h : ∀ x ∈ o, x ≤ M) : (optionBitEncoding NB).size o ≤ Nat.size M + 1 := by
  rcases o with _ | x
  · simp
  · rw [optionBitEncoding_size_some]; have := nb_le (h x rfl); omega

/-- **The bits of a state of bounded numbers.** -/
theorem stBits_size_le {M L k : ℕ} {s : St} (h : Good M L k s) :
    stBits.size s ≤ 100 * (L + k + 1) * (Nat.size M + 1) := by
  obtain ⟨hr, hl, hs, hm, hp, hd, hv, hx, hxl, hpe, hre⟩ := h
  have e1 := lnb_le s.rest hr
  have e2 : (listBitEncoding frameBits).size s.stack ≤ 2 * (s.stack.length * (5 * Nat.size M + 2 + 1) + 1) :=
    listBitEncoding_size_le frameBits s.stack _ fun f hf => by
      obtain ⟨a, b, c⟩ := hs f hf
      simp only [frameBits, prodBitEncoding_size]
      have := nb_le a; have := nb_le b; have := nb_le c; omega
  have e3 := lnb_le s.xs hx
  have e4 := onb_le s.pend hpe
  have e5 := onb_le s.res hre
  have e6 := nb_le hm; have e7 := nb_le hp; have e8 := nb_le hd; have e9 := nb_le hv
  change stTBits.size s.toT ≤ _
  simp only [stTBits, prodBitEncoding_size, St.toT]
  set b := Nat.size M
  have h1 : s.rest.length * (b + 1) + s.stack.length * (5 * b + 3) ≤ L * (5 * b + 3) := by
    have := Nat.mul_le_mul_right (5 * b + 3) hl
    nlinarith
  have h2 : s.xs.length * (b + 1) ≤ k * (b + 1) := Nat.mul_le_mul_right _ hxl
  have h3 : 100 * (L + k + 1) * (b + 1) = 100 * L * b + 100 * L + 100 * k * b + 100 * k + 100 * b + 100 := by ring
  nlinarith

/-! ## The fold of the steps -/

/-- The input of the fold: the first state and one entry of the data for every step. -/
abbrev loopInBits : BitEncoding (St × List CtxD) := prodBitEncoding stBits (listBitEncoding ctxBits)

/-- **The fold of the steps**, with the cap `cst (|x| + 1)^3`. -/
def loopP (F : Fixed) (cst : ℕ) : Program (St × List CtxD) St loopInBits stBits :=
  (projectSecond unaryNatBitEncoding stBits).comp ((cappedThreadFold stBits ctxBits (stepProgram F) s0dflt).comp
    (((physicalMonomialBudget loopInBits cst 3).fanout (projectFirst stBits _)).fanout (projectSecond stBits _)))
where
  /-- The state that the cap resets to. -/
  s0dflt : St := ⟨[], [], 0, 0, 0, 0, [], none, none⟩

theorem stateAfter_step (F : Fixed) (cd : CtxD) : ∀ (j : ℕ) (s : St),
    stateAfter (stepProgram F).run s (List.replicate j cd) = (step (F.ctx cd))^[j] s
  | 0, s => rfl
  | j + 1, s => by
      rw [List.replicate_succ', stateAfter_append_singleton, stateAfter_step F cd j s, stepProgram_run,
        Function.iterate_succ_apply']

/-- **The fold computes the steps**, when the states stay within the cap. -/
theorem loopP_run (F : Fixed) (cst : ℕ) (s : St) (cd : CtxD) (j M L : ℕ) (hc : CtxBounded (F.ctx cd) M)
    (hg : Good M L 0 s)
    (hb : 100 * (L + j + 1) * (Nat.size M + 1) ≤ cst * (loopInBits.size (s, List.replicate j cd) + 1) ^ 3) :
    (loopP F cst).run (s, List.replicate j cd) = (step (F.ctx cd))^[j] s := by
  have hprefix : ∀ consumed remaining, List.replicate j cd = consumed ++ remaining →
      stBits.size (stateAfter (stepProgram F).run s consumed) ≤
        cst * (loopInBits.size (s, List.replicate j cd) + 1) ^ 3 := by
    intro consumed remaining h
    have hc' : consumed = List.replicate consumed.length cd :=
      List.eq_replicate_iff.2 ⟨rfl, fun y hy => List.eq_of_mem_replicate (h ▸ List.mem_append_left _ hy)⟩
    have hcl : consumed.length ≤ j := by have := congrArg List.length h; simp at this; omega
    rw [hc', stateAfter_step]
    refine (stBits_size_le (good_iterate hc hg consumed.length)).trans (le_trans ?_ hb)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have e : (loopP F cst).run (s, List.replicate j cd) = ((cappedThreadFold stBits ctxBits (stepProgram F)
      loopP.s0dflt).run (((physicalMonomialBudget loopInBits cst 3).run (s, List.replicate j cd), s),
        List.replicate j cd)).2 := rfl
  rw [e, physicalMonomialBudget_run, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ hprefix]
  simp only [foldWords_eq_stateAfter]
  exact stateAfter_step F cd j s

end TreeEval

end SymPlGH.Paper.Section14Record
