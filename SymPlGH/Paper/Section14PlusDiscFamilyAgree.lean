module

public import SymPlGH.Paper.Section14PlusDiscFamilyRows
public import SymPlGH.Paper.Section14PlusDiscFamilyEnvEq

/-! Agreement of the marked and unmarked table computations (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite

variable {P : PlusData}

private def unmarkedDiscStep (step : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P)
    (acc : List (SNodeParts P)) (x : Bool × ℕ × ENode) : SNodeParts P :=
  step (fun j => acc.getD j sNone) acc.length x.2.2

private theorem unmarkedDiscStep_run (step : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P) :
    ∀ (es : List ENode) (acc : List (SNodeParts P)),
      snocFold (unmarkedDiscStep step) acc (es.map fun e => (false, 0, e)) =
        sPartsFrom step acc.length acc es
  | [], _ => rfl
  | e :: es, acc => by
    rw [List.map_cons, snocFold_cons, unmarkedDiscStep_run step es, List.length_append, sPartsFrom]
    rfl

variable (Cat : PlusCatalogue P) (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- Even for a marked address outside the table, both computations give the same default. -/
theorem sFoldM_marked (c : SDiscCtx) (hinv : RunInv K c.1) (j : ℕ)
    (hj : j ∈ marks c.1.nodeRefs c.1.exprs.length c.1.rootNode) :
    (sFoldM legOf (sNodeParts Cat K) c (discMarkedRows c.1)).getD j sNone =
      (sPartsFrom (sNodeParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1) 0 [] c.1.exprs).getD j sNone := by
  let step := sNodeParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1
  have he := unmarkedDiscStep_run step c.1.exprs []
  rw [List.length_nil] at he
  change _ = (sPartsFrom step 0 [] c.1.exprs).getD j sNone
  rw [← he]
  unfold sFoldM
  by_cases hlt : j < c.1.exprs.length
  · let M (k : ℕ) := k < c.1.exprs.length ∧ k ∈ marks c.1.nodeRefs c.1.exprs.length c.1.rootNode
    have hb := discRefs_backward hinv
    have hD : ∀ k, M k → ∀ a ∈ c.1.nodeRefs k, a < k ∧ M a := by
      intro k hk a ha
      exact ⟨hb k a ha, (hb k a ha).trans hk.1,
        marks_closed c.1.nodeRefs hb _ [c.1.rootNode] k hk.1 hk.2 ha⟩
    refine snocFold_agree _ _ M c.1.nodeRefs sNone hD _ _ [] [] (by simp [discMarkedRows_length])
      rfl (by intros; rfl) ?_ j (by simpa [discMarkedRows_length]) ⟨hlt,hj⟩
    intro k hk hk' hm a a' ha ha' hget
    simp only [List.length_nil, Nat.zero_add] at hm ha ha' hget
    have hk0 := hm.1
    have hmk := hm.2
    simp only [discMarkedRows, List.getElem_map, List.getElem_range, hmk, decide_true,
      ite_true, unmarkedDiscStep, ha', List.getD_eq_getElem _ _ hk0, step]
    apply sNodeParts_refs
    intro u hu
    apply hget u
    simpa only [Record.nodeRefs, List.getD_eq_getElem _ _ hk0] using hu
  · rw [List.getD_eq_default _ _ (by simp [length_snocFold, discMarkedRows_length, Nat.le_of_not_gt hlt]),
        List.getD_eq_default _ _ (by simp [length_snocFold, Nat.le_of_not_gt hlt])]


end SymPlGH.Paper.Section14Record
