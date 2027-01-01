module

public import SymPlGH.Paper.Section14PlusDiscFamilyAssembled

/-! Dependence of the symbolic step on its referenced expressions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

/-- A node reads the symbolic environment only at the addresses in its reference list. -/
theorem sNodeParts_refs {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item))
    (G : List ℕ) (senv senv' : ℕ → SNodeParts P) (i : ℕ) (e : ENode)
    (h : ∀ j ∈ e.refs, senv j = senv' j) :
    sNodeParts Cat K ws leg legs G senv i e = sNodeParts Cat K ws leg legs G senv' i e := by
  cases e with
  | fixed | fixedMap | cup | ident | detached | transport => rfl
  | juxt a b =>
    simp only [sNodeParts, sJuxtParts, sJuxtDisc, sJuxtBody,
      h a (by simp [ENode.refs]), h b (by simp [ENode.refs])]
  | mtensor a b =>
    simp only [sNodeParts, sTensorParts, sJuxtDisc, sJuxtBody,
      h a (by simp [ENode.refs]), h b (by simp [ENode.refs])]
  | placeCup _ a _ => simp only [sNodeParts, sPlaceCupParts, h a (by simp [ENode.refs])]
  | rotate a _ => simp only [sNodeParts, sRotateParts, h a (by simp [ENode.refs])]
  | close a _ _ => simp only [sNodeParts, sCloseParts, h a (by simp [ENode.refs])]
  | apply m a => simp only [sNodeParts, h a (by simp [ENode.refs]), h m (by simp [ENode.refs])]
  | mcomp a b => simp only [sNodeParts, h a (by simp [ENode.refs]), h b (by simp [ENode.refs])]
  | scalar _ a => exact h a (by simp [ENode.refs])
  | bend a _ => simp only [sNodeParts, sBendParts, h a (by simp [ENode.refs])]
  | rotMap _ _ j _ => simp only [sNodeParts, sRotMapParts, h j (by simp [ENode.refs])]


end SymPlGH.Paper.Section14Record
