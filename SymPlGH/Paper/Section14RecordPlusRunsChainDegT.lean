module

public import SymPlGH.Paper.Section14RecordPlusRunsChainDeg
public import SymPlGH.Paper.Section14RecordPlusRunsFlow

/-!
# The crossings of `D⁺` continue one to one (Lemma 14.40, (R3))

A crossing whose target is not longer than its source continues one to one (`tableDeg_of_le`): its continuation is the
identity or a cyclic shift of the source. The crossings of the expansion with markers are of this kind, a marker with
equal sides and a crossing of the expansion with two sides of one more letter than a port (`allDeg_plusTagged`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem succ_mod {j m : ℕ} (hj : j < m) : (j + 1) % m = if j + 1 < m then j + 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have : j + 1 = m := by omega
    rw [this, Nat.mod_self]

theorem pred_mod {j m : ℕ} (hj : j < m) : (j + m - 1) % m = if j = 0 then m - 1 else j - 1 := by
  split
  · subst j; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- **A crossing whose target is not longer than its source continues one to one.** -/
theorem tableDeg_of_le (ws : WordProgram) {s t : ℕ × Bool}
    (h : (portWordAt ws t).length ≤ (portWordAt ws s).length) : TableDeg ws s t := by
  intro j hj
  set m := (portWordAt ws s).length
  have hjm : j < m := by omega
  unfold tableCont
  by_cases hs : s.2 = true
  · simp only [hs, ↓reduceIte]; exact ⟨hjm, fun j' _ h => h⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · refine ⟨Nat.mod_lt _ (by omega), fun j' hj' he => ?_⟩
        rw [pred_mod hjm, pred_mod (by omega : j' < m)] at he
        split at he <;> split at he <;> omega
      · refine ⟨Nat.mod_lt _ (by omega), fun j' hj' he => ?_⟩
        rw [succ_mod hjm, succ_mod (by omega : j' < m)] at he
        split at he <;> split at he <;> omega
    · exact ⟨hjm, fun j' _ h => h⟩

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem allDeg_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, AllDeg (Cat.plusProgram ws) (lg o a)) :
    ∀ (off : ℕ) (w : Word), AllDeg (Cat.plusProgram ws) (Cat.readsAt ws lg off w)
  | _, [] => trivial
  | off, a :: rest => ⟨hlg off a, allDeg_readsAt lg hlg (off + 1) rest⟩

theorem allDeg_legTag (i j o : ℕ) (a : Letter) : AllDeg (Cat.plusProgram ws) (Cat.legTag ws i j o a) :=
  tableDeg_of_le _ le_rfl

theorem goodTable_deg {s t : ℕ × Bool} (h : Cat.GoodTable ws s t) : TableDeg (Cat.plusProgram ws) s t := by
  apply tableDeg_of_le
  obtain ⟨hs, ht, q, hq, b, ⟨sc, cc, h1, h2⟩ | ⟨M, N, hM, hN, -, -, -, h1, h2⟩⟩ := h
  · obtain ⟨s1, s2⟩ := s; obtain ⟨t1, t2⟩ := t
    simp only at hs ht h1 h2; subst hs ht h1 h2
    simp [portWordAt, Cat.word_catAddr ws q hq]
  · obtain ⟨s1, s2⟩ := s; obtain ⟨t1, t2⟩ := t
    simp only at hs ht h1 h2; subst hs ht h1 h2
    simp [portWordAt, Cat.word_transAddr ws q hq b _ hM, Cat.word_transAddr ws q hq b _ hN]

/-- **The pieces of the expansion with markers continue one to one.** -/
theorem allDeg_of_blk {Q : ℕ → ℕ → Word → Word → Prop} {c : CExpr P.R.signature} (h : Blk Cat ws Q c) :
    AllDeg (Cat.plusProgram ws) c := by
  induction h with
  | plain hf =>
      rename_i c
      cases c <;> simp_all [PlusCatalogue.FlowLeaf, AllDeg]
      exact goodTable_deg hf
  | occ _ _ _ =>
      exact ⟨allDeg_readsAt _ (fun o a => allDeg_legTag _ _ o a) _ _, trivial,
        allDeg_readsAt _ (fun o a => allDeg_legTag _ _ o a) _ _⟩
  | comp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | tensor _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- **The crossings of the expansion with markers continue one to one.** -/
theorem allDeg_plusTagged (K : RecordKit) (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K) :
    AllDeg (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 :=
  allDeg_of_blk (Record.plusTagged_blk (K := K) htr r hcov)

end SymPlGH.Paper.Section14Record
