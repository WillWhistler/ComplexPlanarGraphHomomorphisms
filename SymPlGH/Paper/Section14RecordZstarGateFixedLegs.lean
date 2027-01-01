module

public import SymPlGH.Paper.Section14RecordZstarGateNodes
public import SymPlGH.Paper.Section14RecordPlusEntryKitFacts
public import SymPlGH.Paper.Section14RecordPlusEntryDetachedKit

/-!
# The legs of a fixed tensor at the starts of the runs (Section 14.10, Lemma 14.46; Lemma 14.37)

At the legs of `D⁺` whose readers stand at the starts of the runs, a fixed tensor reads its source by a chain of dual
readers and identities of one letter (`legsDual_fixed`): a source leg never selects, and a reader stands only where
the wire leaves the tensor, at a letter read as its dual. A target leg carrying a variable has a letter read forwards
(`fixed_target_forward`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {ob : Fin P.R.letters → Bool}

theorem legWords_fixed {i t : ℕ} {sl gl : List ℕ}
    (he : r.exprs.getD i (.cup 0) = .fixed t sl gl ∨ r.exprs.getD i (.cup 0) = .fixedMap t sl gl)
    {k : Fin P.R.signature.coupons} (hk : Cat.fixed t (legWord r.program sl) (legWord r.program gl) = some k) :
    Record.legWords Cat K r i 0 =
      some (Cat.flatW (legWord r.program sl), Cat.flatW (legWord r.program gl)) := by
  unfold Record.legWords
  rcases he with he | he <;> rw [he] <;> simp [hk]

/-- **The legs of the source of a fixed tensor at the starts of the runs are dual readers and identities of one
letter.** -/
theorem legsDual_readsAt_stdLegS (hob : ∀ a, ob (P.X.letterOf a) = a.2) (more : WordProgram) {i : ℕ} {u v : Word}
    (huv : Record.legWords Cat K r i 0 = some (u, v)) (hu : ∀ a ∈ u, a ∈ Cat.letters) :
    ∀ (w : Word) (off : ℕ), (∀ m, m < w.length → u[off + m]? = w[m]?) →
      LegsDual (Cat.plusProgram r.program ++ more) ob
        (Cat.readsAt r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i 0) off w)
  | [], off, _ => by
      refine .nil ?_
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
      rw [word_prefix _ _ _ (emptyAddr_lt_plusProgram Cat r.program)]
      exact Cat.word_emptyAddr r.program
  | a :: w, off, h => by
      have h0 := h 0 (by simp)
      simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
      have hoff : off < u.length := (List.getElem?_eq_some_iff.mp h0).1
      have ha : u[off] = a := (List.getElem?_eq_some_iff.mp h0).2
      have hrest : ∀ m, m < w.length → u[off + 1 + m]? = w[m]? := fun m hm => by
        have := h (m + 1) (by simp; omega)
        rw [show off + (m + 1) = off + 1 + m by omega] at this
        simpa using this
      have ih := legsDual_readsAt_stdLegS hob more huv hu w (off + 1) hrest
      have hsel : Record.fwdOut Cat K r i 0 off = false := by
        unfold Record.fwdOut; rw [huv]; simp [fwdOutLeg]; omega
      show LegsDual _ ob (.tensor (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i 0 off a)
        (Cat.readsAt r.program _ (off + 1) w))
      unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
      rw [if_neg (by rw [hsel]; decide)]
      split_ifs with hst
      · refine .read ?_ ih
        rw [hob]
        unfold Record.runStarts Record.legLeaving at hst
        rw [huv] at hst
        simp only [hoff, ↓reduceIte, Bool.and_eq_true] at hst
        have hg : (u ++ v).getD off (0, false) = a := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hoff, h0]; rfl
        rw [hg] at hst
        exact hst.1
      · refine .ident ?_ ih
        simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
        rw [word_prefix _ _ _ (leafAddr_lt_plusProgram Cat r.program a),
          Cat.word_leafAddr r.program a (hu a (by rw [← ha]; exact List.getElem_mem hoff))]
        rfl

/-- **A target leg of a local tensor carrying a variable at the starts of the runs has a letter read forwards.** -/
theorem target_forward_stdLegS {i : ℕ} {u v : Word} (huv : Record.legWords Cat K r i 0 = some (u, v)) (j : ℕ)
    (a : Letter) (ha : v[j]? = some a)
    (h : isReadLeg (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i 0 (u.length + j) a) =
      true) : a.2 = false := by
  have hg : (u ++ v).getD (u.length + j) (0, false) = a := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show u.length + j - u.length = j by omega, ha]
    rfl
  have hj : j < v.length := (List.getElem?_eq_some_iff.mp ha).1
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg at h
  split_ifs at h with h1 h2
  · unfold Record.fwdOut at h1
    rw [huv] at h1
    simp only [fwdOutLeg, Bool.and_eq_true, decide_eq_true_eq, hg, Bool.not_eq_true'] at h1
    exact h1.2.2
  · unfold Record.runStarts Record.legLeaving at h2
    rw [huv] at h2
    simp only [show ¬ (u.length + j < u.length) by omega, ↓reduceIte, hg, Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact h2.1
  · simp [isReadLeg] at h

/-- **The legs of a fixed tensor at the starts of the runs**: the source is a chain of dual readers and identities of
one letter, and every target leg carrying a variable has a letter read forwards. -/
theorem fixed_legs_stdLegS (hob : ∀ a, ob (P.X.letterOf a) = a.2) (more : WordProgram) {i t : ℕ} {sl gl : List ℕ}
    (he : r.exprs.getD i (.cup 0) = .fixed t sl gl ∨ r.exprs.getD i (.cup 0) = .fixedMap t sl gl)
    {k : Fin P.R.signature.coupons} (hk : Cat.fixed t (legWord r.program sl) (legWord r.program gl) = some k) :
    LegsDual (Cat.plusProgram r.program ++ more) ob
        (Cat.readsAt r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i 0) 0
          (Cat.flatW (legWord r.program sl))) ∧
      ∀ j a, (Cat.flatW (legWord r.program gl))[j]? = some a →
        isReadLeg (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i 0
          ((Cat.flatW (legWord r.program sl)).length + j) a) = true → a.2 = false := by
  have huv := legWords_fixed Cat K r he hk
  exact ⟨legsDual_readsAt_stdLegS Cat K r hob more huv (flatW_mem_letters Cat _) _ 0 (fun m _ => by simp),
    fun j a ha h => target_forward_stdLegS Cat K r huv j a ha h⟩

end SymPlGH.Paper.Section14Record
