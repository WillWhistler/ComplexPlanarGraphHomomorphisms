module

public import SymPlGH.Paper.Section14PlusWrapLeafTableProgram

/-! Success of the expansion at every marked node (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- Each reference must expand before the node can expand, including both sides of a rotation. -/
private theorem nodePlus_ref_success {ws : WordProgram}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {legs : ℕ → Option (List Item × List Item)}
    {env : ℕ → Option (CExpr P.R.signature)} {i j : ℕ} {e : ENode}
    (h : (Cat.nodePlus ws leg K legs env i e).isSome) (hj : j ∈ e.refs) : (env j).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
  cases hz : env j with
  | some => rfl
  | none =>
    cases e <;> simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false] at hj
    all_goals
      rcases hj with rfl | rfl | rfl
    all_goals simp [PlusCatalogue.nodePlus, hz] at hu

/-- The successful nodes contain the root and are closed under every reference followed by marking. -/
theorem plusAt_of_marked (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hinv : RunInv K r) (hr : (r.plusAt Cat leg K r.rootNode).isSome)
    {i : ℕ} (hm : i ∈ marks r.nodeRefs r.exprs.length r.rootNode) : (r.plusAt Cat leg K i).isSome := by
  let good := fun j => (r.plusAt Cat leg K j).isSome
  let success := r.rootNode :: (List.range r.exprs.length).filter good
  have hs (j : ℕ) (hj : j ∈ success) : (r.plusAt Cat leg K j).isSome := by
    rcases List.mem_cons.mp hj with rfl | h
    · exact hr
    · exact (List.mem_filter.mp h).2
  apply hs
  refine marks_subset r.nodeRefs success r.exprs.length [r.rootNode] ?_ ?_ hm
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact List.mem_cons_self
  intro k hk hmem j hj
  have hex := hs k hmem
  rw [plusAt_eq Cat leg K r k hk] at hex
  rw [Record.nodeRefs, List.getD_eq_getElem _ _ hk] at hj
  have hjk := hinv.exprBackward k hk j hj
  have hjx := nodePlus_ref_success hex hj
  simp only [hjk, ↓reduceIte] at hjx
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_range.mpr (hjk.trans hk), hjx⟩)


end SymPlGH.Paper.Section14Composite
