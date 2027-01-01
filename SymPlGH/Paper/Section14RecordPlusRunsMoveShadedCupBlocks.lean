module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPortBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupStep

/-!
# The occurrences in the ports of the target of a placed cup (Lemma 14.40, the occurrences)

A cup placed on an expression ends on the identities on the ports before and after the cut and on the cup between
them; the cup carries the letters of its port, then, read backwards, those of the dual port. So every occurrence in a
port of the target stands at the target (`portBlocks_cup`). With the rotations and the closings
(`portBlocks_of_rot`, `portBlocks_of_close`), every step of a content on the expansions ends with the occurrences of
its ports at its target (`portBlocks_of_sbStep`), and so does a nonempty run of steps (`portBlocks_of_sbSteps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **A placed cup ends on identities and the cup on its ports.** -/
theorem portBlocks_cup (x : CExpr P.R.signature) (A B : List (ℕ × Bool)) (y : ℕ × Bool) (Q : ℕ) :
    PortBlocks Cat ws (.comp x (Cat.cupStepM ws A y B)) (A ++ y :: dualP y :: B) Q := by
  set o₁ := leafCount x
  set o₂ := leafCount x + leafCount (Cat.idPorts ws A)
  refine portBlocks_runs (Rs := idRuns A o₁ ++ [(o₂, y, false), (o₂, dualP y, true)] ++ idRuns B (o₂ + 1)) ?_
    (by simp only [List.map_append, idRuns_ports, List.map_cons, List.map_nil]; simp) ?_
  · rw [tgtL_comp, Nat.zero_add]
    show (runTgt (Cat.plusProgram ws) (Cat.cupStepM ws A y B) o₁).map Prod.fst = _
    rw [PlusCatalogue.runTgt_cupStepM, List.map_append, List.map_append, runsLetters_append, runsLetters_append]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (tgtL_idPorts_runs Cat ws A o₁) ?_)
      (tgtL_idPorts_runs Cat ws B (o₂ + 1))
    simp only [List.map_append, List.map_reverse, lettersAt_fst_lts, PlusCatalogue.runsLetters, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP]
    rfl
  · intro R hR
    refine RunLeaf.comp_right ?_
    rw [Nat.zero_add]
    rcases List.mem_append.mp hR with h | h
    · rcases List.mem_append.mp h with h | h
      · exact RunLeaf.tensor_left (runLeaf_idRuns Cat ws A o₁ h)
      · refine RunLeaf.tensor_right (RunLeaf.tensor_left ?_)
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨.cup y, by simp [leavesFrom]; rfl, rfl⟩
        · rcases List.mem_singleton.mp h with rfl
          refine ⟨.cup y, by simp [leavesFrom]; rfl, ?_⟩
          simp [leafPorts, dualP]
    · refine RunLeaf.tensor_right (RunLeaf.tensor_right ?_)
      have e : o₁ + leafCount (Cat.idPorts ws A) + leafCount (CExpr.cup y : CExpr P.R.signature) = o₂ + 1 := rfl
      rw [e]; exact runLeaf_idRuns Cat ws B (o₂ + 1) h

/-- **After a step of a content**, the occurrences in the ports of the new target stand at it. -/
theorem portBlocks_of_sbStep {a b : CExpr P.R.signature × List Item} (h : SbStep Cat ws a b) (Q : ℕ) :
    PortBlocks Cat ws b.1 (Cat.ports ws b.2) Q := by
  cases h with
  | rot k h => exact portBlocks_of_rot h Q
  | @cup x t c₁ c₂ p n h =>
    have e : Cat.ports ws (c₁ ++ [Item.node p false, Item.node p true] ++ c₂) =
        Cat.ports ws c₁ ++ (Cat.flatAddr ws p, false) :: dualP (Cat.flatAddr ws p, false) :: Cat.ports ws c₂ := by
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, dualP]
    rw [e]
    exact portBlocks_cup _ _ _ _ Q
  | close pos p hp h₁ h₂ hw => exact portBlocks_of_close Q

/-- **After a nonempty run of steps of a content**, the occurrences in the ports of the target stand at it. -/
theorem portBlocks_of_sbSteps {a b : CExpr P.R.signature × List Item} (h : SbSteps Cat ws a b) (hne : a ≠ b)
    (Q : ℕ) : PortBlocks Cat ws b.1 (Cat.ports ws b.2) Q := by
  cases h with
  | refl => exact absurd rfl hne
  | tail _ hs => exact portBlocks_of_sbStep hs Q

end SymPlGH.Paper.Section14Record
