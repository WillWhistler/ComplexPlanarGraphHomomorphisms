module

public import SymPlGH.Paper.Section14PlusDiscFamilyFoldOwn

/-!
# The measures of the parts of the nodes that read no earlier node, and of a scalar (Lemma 14.36)

The parts of a fixed tensor or map, a cup, an identity and a transport read no earlier node, so their measures are the
own part `ownD` (`StepCountSpec` at `ownD`, `noRefs_countSpec`); the parts of a scalar times a node are those of the
node (`scalar_countSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A node whose parts read no earlier node has the own part as measure.** -/
theorem noRefs_countSpec (e : ENode) (hr : e.refs = [])
    (hind : ∀ (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) legs G (senv senv' : ℕ → SNodeParts P) i,
      sNodeParts Cat K ws leg legs G senv i e = sNodeParts Cat K ws leg legs G senv' i e) :
    StepCountSpec Cat legOf (sNodeParts Cat K) (ownD Cat legOf (sNodeParts Cat K)) e := by
  intro c senv i _
  rw [hr, hind _ _ _ _ senv (senvL c)]
  simp only [List.map_nil, List.sum_nil, Nat.add_zero, ownD]
  refine ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem fixed_countSpec (t : ℕ) (s g : List ℕ) :
    StepCountSpec Cat legOf (sNodeParts Cat K) (ownD Cat legOf (sNodeParts Cat K)) (.fixed t s g) :=
  noRefs_countSpec Cat K legOf _ rfl (fun _ _ _ _ _ _ _ => rfl)

theorem fixedMap_countSpec (t : ℕ) (s g : List ℕ) :
    StepCountSpec Cat legOf (sNodeParts Cat K) (ownD Cat legOf (sNodeParts Cat K)) (.fixedMap t s g) :=
  noRefs_countSpec Cat K legOf _ rfl (fun _ _ _ _ _ _ _ => rfl)

theorem cup_countSpec (p : ℕ) :
    StepCountSpec Cat legOf (sNodeParts Cat K) (ownD Cat legOf (sNodeParts Cat K)) (.cup p) :=
  noRefs_countSpec Cat K legOf _ rfl (fun _ _ _ _ _ _ _ => rfl)

theorem ident_countSpec (p : ℕ) :
    StepCountSpec Cat legOf (sNodeParts Cat K) (ownD Cat legOf (sNodeParts Cat K)) (.ident p) :=
  noRefs_countSpec Cat K legOf _ rfl (fun _ _ _ _ _ _ _ => rfl)

theorem transport_countSpec (p w : ℕ) (inv : Bool) :
    StepCountSpec Cat legOf (sNodeParts Cat K) (ownD Cat legOf (sNodeParts Cat K)) (.transport p w inv) :=
  noRefs_countSpec Cat K legOf _ rfl (fun _ _ _ _ _ _ _ => rfl)

/-- **The measures of a scalar times a node are those of the node.** -/
theorem scalar_countSpec (own : SDiscCtx → ℕ → ENode → ℕ) (c0 a : ℕ) :
    StepCountSpec Cat legOf (sNodeParts Cat K) own (.scalar c0 a) := by
  intro c senv i _
  simp only [sNodeParts, ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

end SymPlGH.Paper.Section14Record
