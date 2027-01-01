module

public import SymPlGH.Algorithm.Bands.FnAppend
public import SymPlGH.Even.Direct.ValueWordSize
public import SymPlGH.Even.Direct.RReduceProgram

/-!
# The reduction on addresses as a fold of run steps

See Lemma 14.34. A sequence of strict wins by
the same last band on the same line is performed at once. The reduction by run steps on addresses with fuel is a fold of
run steps over any number of ticks beyond the fuel (`rstepFT`, `foldl_rstepFT`): a stuck step keeps the state. Along the
fold from a well-formed system the facts of the run steps hold (`FoldFactsF`, `foldl_rstepFT_facts`): the shape of the
marked system does not grow, the program grows by composite nodes alone and by a bounded number per step, and the
records are bounded with their addresses in the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

open SymPlGH.Record.Direct.CompileProg

variable {B : Type}

/-- **A run step on addresses as a step of a fold**: the system, the program, and the records, newest first. -/
def rstepFT (st : (System ℕ × List (FnNode B)) × List (CRecord ℕ)) : (System ℕ × List (FnNode B)) × List (CRecord ℕ) :=
  match rstepF st.1.1 st.1.2 with
  | none => st
  | some x => ((x.1, x.2.1), x.2.2 ++ st.2)

/-- The traced step leaves the state unchanged when the step returns `none`. -/
theorem rstepFT_none {st : (System ℕ × List (FnNode B)) × List (CRecord ℕ)} (h : rstepF st.1.1 st.1.2 = none) :
    rstepFT st = st := by
  unfold rstepFT
  rw [h]

/-- The traced step moves to the next state and appends the records when the step returns a result. -/
theorem rstepFT_some {st : (System ℕ × List (FnNode B)) × List (CRecord ℕ)}
    {x : System ℕ × List (FnNode B) × List (CRecord ℕ)} (h : rstepF st.1.1 st.1.2 = some x) :
    rstepFT st = ((x.1, x.2.1), x.2.2 ++ st.2) := by
  unfold rstepFT
  rw [h]

/-- Once the step returns `none`, any number of further traced steps leaves the state unchanged. -/
theorem foldl_rstepFT_stuck {S : System ℕ} {fp : List (FnNode B)} (h : rstepF S fp = none) (r : List (CRecord ℕ)) :
    ∀ n : ℕ, (List.replicate n ()).foldl (fun s _ => rstepFT s) ((S, fp), r) = ((S, fp), r)
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, List.foldl_cons, rstepFT_none (st := ((S, fp), r)) h]
      exact foldl_rstepFT_stuck h r n

/-- **The reduction with fuel is the fold of run steps over at least as many ticks**: the program and the records,
newest first, after the records already there. -/
theorem foldl_rstepFT : ∀ (fuel : ℕ) (S : System ℕ) (fp : List (FnNode B)) (rs : List (CRecord ℕ))
    (fpf : List (FnNode B)) (r0 : List (CRecord ℕ)) (extra : ℕ), rreduceF fuel S fp = some (rs, fpf) →
      ((List.replicate (fuel + extra) ()).foldl (fun s _ => rstepFT s) ((S, fp), r0)).1.2 = fpf ∧
        ((List.replicate (fuel + extra) ()).foldl (fun s _ => rstepFT s) ((S, fp), r0)).2 = rs ++ r0
  | 0, _, _, _, _, _, _, h => absurd h (by simp [rreduceF])
  | fuel + 1, S, fp, rs, fpf, r0, extra, h => by
      unfold rreduceF at h
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega, List.replicate_succ, List.foldl_cons]
      cases hst : rstepF S fp with
      | none =>
          rw [hst] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [rstepFT_none (st := ((S, fp), r0)) hst, foldl_rstepFT_stuck hst]
          exact ⟨rfl, by simp⟩
      | some x =>
          obtain ⟨S', fp', R⟩ := x
          rw [hst] at h
          obtain ⟨⟨rs', fpf'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [rstepFT_some (st := ((S, fp), r0)) hst]
          obtain ⟨h1, h2⟩ := foldl_rstepFT fuel S' fp' rs' fpf' (R ++ r0) extra h'
          exact ⟨h1, by rw [h2, List.append_assoc]⟩

/-- **The facts kept along the fold of run steps on addresses** from `(T, fp0)` after `k` ticks. -/
structure FoldFactsF (T : System ℕ) (fp0 : List (FnNode B)) (k : ℕ)
    (st : (System ℕ × List (FnNode B)) × List (CRecord ℕ)) : Prop where
  wf : st.1.1.WF
  fn : FnAll st.1.1 st.1.2
  shape : sysB.size (boolView st.1.1) ≤ sysB.size (boolView T)
  bands : st.1.1.bands.length = T.bands.length
  size : st.1.1.size ≤ T.size
  src : st.1.1.src.length ≤ T.src.length
  app : CompAppend fp0 st.1.2
  len : st.1.2.length ≤ fp0.length + k * (2 * Nat.size T.size + 2 * T.bands.length + 1)
  nrec : st.2.length ≤ k * (T.src.length + 1)
  recs : ∀ x ∈ st.2, (toMRecB x).Bounded T.size T.src.length ∧ x.AddrsLt st.1.2.length

/-- The fold invariants hold at the start for a well-formed system with all functions addressed. -/
theorem foldFactsF_init {T : System ℕ} {fp0 : List (FnNode B)} (hT : T.WF) (hfn : FnAll T fp0) :
    FoldFactsF T fp0 0 ((T, fp0), []) :=
  ⟨hT, hfn, le_rfl, rfl, le_rfl, le_rfl, CompAppend.refl fp0, by simp, by simp, fun _ h => absurd h List.not_mem_nil⟩

/-- The invariant of the traced fold is preserved by one step. -/
theorem foldFactsF_step {T : System ℕ} {fp0 : List (FnNode B)} {k : ℕ}
    {st : (System ℕ × List (FnNode B)) × List (CRecord ℕ)} (h : FoldFactsF T fp0 k st) :
    FoldFactsF T fp0 (k + 1) (rstepFT st) := by
  have hD : k * (2 * Nat.size T.size + 2 * T.bands.length + 1) ≤
      (k + 1) * (2 * Nat.size T.size + 2 * T.bands.length + 1) := Nat.mul_le_mul_right _ (by omega)
  have hR : k * (T.src.length + 1) ≤ (k + 1) * (T.src.length + 1) := Nat.mul_le_mul_right _ (by omega)
  cases hst : rstepF st.1.1 st.1.2 with
  | none =>
      rw [rstepFT_none hst]
      exact ⟨h.wf, h.fn, h.shape, h.bands, h.size, h.src, h.app, h.len.trans (by omega), h.nrec.trans hR, h.recs⟩
  | some x =>
      obtain ⟨S', fp', R⟩ := x
      rw [rstepFT_some hst]
      have hW' := rstepF_wf h.wf h.fn hst
      obtain ⟨hfn', hext, hRa⟩ := rstepF_facts h.wf h.fn hst
      obtain ⟨hbl, hsz⟩ := rstepF_shape h.wf h.fn hst
      have hb := rstepF_boolView h.wf h.fn
      rw [hst, Option.map_some] at hb
      have hshape := rstep_shape h.wf.boolView hb
      have hsys := sysSize_le_of_shape h.wf.boolView hW'.boolView hshape
      obtain ⟨hR1, hR2⟩ := rstep_recs h.wf.boolView hb
      obtain ⟨-, hsrc⟩ := rstep_shrinks h.wf.boolView hb
      have hfp := rstepF_fp_le h.wf hst
      have hle := le_length_of_ext hext
      have hns : Nat.size st.1.1.size ≤ Nat.size T.size := Nat.size_le_size h.size
      simp only [List.length_map] at hR1
      simp only [size_boolView] at hR2
      refine ⟨hW', hfn', hsys.trans h.shape, hbl.trans h.bands, hsz.trans h.size, ?_, ?_, ?_, ?_, ?_⟩
      · exact (show S'.src.length ≤ st.1.1.src.length from hsrc).trans h.src
      · exact h.app.trans (rstepF_compAppend h.wf h.fn hst)
      · have := h.len
        have hbands := h.bands
        simp only at hfp ⊢
        rw [hbands] at hfp
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [List.length_append]
        have := h.nrec
        have hsr := h.src
        rw [Nat.add_mul, Nat.one_mul]
        have : R.length ≤ T.src.length + 1 := by
          have : (boolView st.1.1).src.length = st.1.1.src.length := rfl
          omega
        omega
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · have hb2 := hR2 (toMRecB y) (List.mem_map_of_mem hy)
          refine ⟨hb2.mono h.size h.src, hRa y hy⟩
        · obtain ⟨hb3, ha3⟩ := h.recs y hy
          exact ⟨hb3, ha3.mono hle⟩

/-- The fold invariants are preserved along the iterated reduction steps on addresses. -/
theorem foldl_rstepFT_facts {T : System ℕ} {fp0 : List (FnNode B)} :
    ∀ (n k : ℕ) (st : (System ℕ × List (FnNode B)) × List (CRecord ℕ)), FoldFactsF T fp0 k st →
      FoldFactsF T fp0 (k + n) ((List.replicate n ()).foldl (fun s _ => rstepFT s) st)
  | 0, _, _, h => h
  | n + 1, k, st, h => by
      rw [List.replicate_succ, List.foldl_cons, show k + (n + 1) = (k + 1) + n by omega]
      exact foldl_rstepFT_facts n (k + 1) _ (foldFactsF_step h)

end SymPlGH.Algorithm.Bands
