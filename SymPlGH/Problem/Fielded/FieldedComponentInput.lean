module

public import SymPlGH.Problem.Fielded.FieldedComponentGraphAlignment
public import SymPlGH.Problem.Fielded.FieldedComponentProduct

/-!
# The literal printed fielded component

Keep each whole mark row and relabel edges and vertex assignments by
the same two shore numberings. The weighted value and degree law
therefore agree with the inherited component restriction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped BigOperators Classical

variable {l r : ℕ} {P : Presentation l r}

/-- The precisely numbered component with every original mark occurrence. -/
def FieldedInput.numberedComponent (input : FieldedInput P)
    (i : Fin input.graph.completionComponentParts.length) : FieldedInput P where
  graph := input.graph.numberedComponentPlaneInput i
  leftMarks v := input.leftMarks (input.graph.componentLeftNumbering i v).val
  rightMarks v := input.rightMarks (input.graph.componentRightNumbering i v).val

variable (input : FieldedInput P) (i : Fin input.graph.completionComponentParts.length)

abbrev FieldedComponentInput.S := input.graph.completionComponentSelection i
open FieldedComponentInput
abbrev FieldedComponentInput.old := input.restrictToComponents (S input i)
abbrev FieldedComponentInput.new := input.numberedComponent i
abbrev FieldedComponentInput.L := input.graph.numberedComponentLeftEquiv i
abbrev FieldedComponentInput.R := input.graph.numberedComponentRightEquiv i
private abbrev E := input.graph.numberedComponentEdgeEquiv i

/-- Each left vertex of the numbered component has the mark of its image under `L` in the original
    component. -/
theorem FieldedInput.numberedComponent_leftMarks (v : Fin (new input i).graph.val.leftVertices) :
    (new input i).leftMarks v = (old input i).leftMarks (L input i v) := by
  change input.leftMarks (input.graph.componentLeftNumbering i v).val =
    input.leftMarks ((S input i).leftNumbering ((S input i).leftNumbering.symm
      (input.graph.componentLeftNumbering i v))).val
  rw [Equiv.apply_symm_apply]

/-- Each right vertex of the numbered component has the mark of its image under `R` in the original
    component. -/
theorem FieldedInput.numberedComponent_rightMarks (v : Fin (new input i).graph.val.rightVertices) :
    (new input i).rightMarks v = (old input i).rightMarks (R input i v) := by
  change input.rightMarks (input.graph.componentRightNumbering i v).val =
    input.rightMarks ((S input i).rightNumbering ((S input i).rightNumbering.symm
      (input.graph.componentRightNumbering i v))).val
  rw [Equiv.apply_symm_apply]

private theorem leftDegree_as_incidence (g : GraphCode) (valid : g.Valid) (v : Fin g.leftVertices) :
    g.leftDegree v = (g.toGraph valid).degree (.inl v) := by
  simp [GraphCode.leftDegree,MultiGraph.degree,GraphCode.toGraph,Fin.ext_iff]

private theorem rightDegree_as_incidence (g : GraphCode) (valid : g.Valid) (v : Fin g.rightVertices) :
    g.rightDegree v = (g.toGraph valid).degree (.inr v) := by
  simp [GraphCode.rightDegree,MultiGraph.degree,GraphCode.toGraph,Fin.ext_iff]

/-- Each left vertex of the numbered component has the degree of its image under `L` in the
    original component. -/
theorem FieldedInput.numberedComponent_leftDegree (v : Fin (new input i).graph.val.leftVertices) :
    (new input i).graph.val.leftDegree v = (old input i).graph.val.leftDegree (L input i v) := by
  let g := input.graph.numberedComponentCode i
  let h := (S input i).code
  let here : Fin g.leftVertices := v
  let there := L input i here
  let vMap := input.graph.numberedComponentSiteEquiv i
  let eMap := input.graph.numberedComponentEdgeEquiv i
  let hValid := (S input i).code_valid
  have same := congrArg (fun F => MultiGraph.degree F (.inl here)) (input.graph.numberedComponent_relabel i)
  calc
    _ = (g.toGraph (input.graph.numberedComponentCode_valid i)).degree (.inl here) :=
      leftDegree_as_incidence g _ here
    _ = (h.toGraph hValid).degree (.inl there) :=
      same.symm.trans ((h.toGraph hValid).degree_relabel vMap.symm eMap.symm (.inl here))
    _ = _ := (leftDegree_as_incidence h hValid there).symm

/-- Each right vertex of the numbered component has the degree of its image under `R` in the
    original component. -/
theorem FieldedInput.numberedComponent_rightDegree (v : Fin (new input i).graph.val.rightVertices) :
    (new input i).graph.val.rightDegree v = (old input i).graph.val.rightDegree (R input i v) := by
  let g := input.graph.numberedComponentCode i
  let h := (S input i).code
  let here : Fin g.rightVertices := v
  let there := R input i here
  let vMap := input.graph.numberedComponentSiteEquiv i
  let eMap := input.graph.numberedComponentEdgeEquiv i
  let hValid := (S input i).code_valid
  have same := congrArg (fun F => MultiGraph.degree F (.inr here)) (input.graph.numberedComponent_relabel i)
  calc
    _ = (g.toGraph (input.graph.numberedComponentCode_valid i)).degree (.inr here) :=
      rightDegree_as_incidence g _ here
    _ = (h.toGraph hValid).degree (.inr there) :=
      same.symm.trans ((h.toGraph hValid).degree_relabel vMap.symm eMap.symm (.inr here))
    _ = _ := (rightDegree_as_incidence h hValid there).symm

/-- The exact ordered marks and the incidence correspondence
preserve the value of each unpinned fielded component. -/
theorem FieldedInput.numberedComponent_value :
    fieldedValue P (new input i) = fieldedValue P (old input i) := by
  let oldG := (S input i).code
  let newG := input.graph.numberedComponentCode i
  let oldValid := (S input i).code_valid
  let newValid := input.graph.numberedComponentCode_valid i
  let a (e : Fin newG.edges.length) : Fin newG.leftVertices := ⟨(newG.edges.get e).1,(newValid e).1⟩
  let b (e : Fin newG.edges.length) : Fin newG.rightVertices := ⟨(newG.edges.get e).2,(newValid e).2⟩
  let c (e : Fin oldG.edges.length) : Fin oldG.leftVertices := ⟨(oldG.edges.get e).1,(oldValid e).1⟩
  let d (e : Fin oldG.edges.length) : Fin oldG.rightVertices := ⟨(oldG.edges.get e).2,(oldValid e).2⟩
  have readLeft (e : Fin newG.edges.length) : L input i (a e) = c (E input i e) :=
    Sum.inl.inj (input.graph.numberedComponentReindex_src i e)
  have readRight (e : Fin newG.edges.length) : R input i (b e) = d (E input i e) :=
    Sum.inr.inj (input.graph.numberedComponentReindex_dst i e)
  unfold fieldedValue
  dsimp only
  apply Fintype.sum_equiv (Equiv.arrowCongr (L input i) (Equiv.refl (Fin l)))
  intro x
  apply Fintype.sum_equiv (Equiv.arrowCongr (R input i) (Equiv.refl (Fin r)))
  intro y
  have first : (∏ e, P.block (x (a e)) (y (b e))) =
      ∏ e : Fin oldG.edges.length, P.block (x ((L input i).symm (c e))) (y ((R input i).symm (d e))) := by
    rw [← (E input i).prod_comp]
    apply Finset.prod_congr rfl
    intro e _
    rw [← readLeft,← readRight,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have left_weights :
      (∏ v : Fin newG.leftVertices, (((input.numberedComponent i).leftMarks v).map
        (fun label => P.leftFields.get label (x v))).prod) =
      ∏ v : Fin oldG.leftVertices, (((old input i).leftMarks v).map
        (fun label => P.leftFields.get label (x ((L input i).symm v)))).prod := by
    rw [← (L input i).prod_comp]
    apply Finset.prod_congr rfl
    intro v _
    simp only [Equiv.symm_apply_apply]
    exact congrArg (fun marks : List (Fin P.leftFields.length) =>
      (marks.map (fun label => P.leftFields.get label (x v))).prod)
      (input.numberedComponent_leftMarks i v)
  have right_weights :
      (∏ v : Fin newG.rightVertices, (((input.numberedComponent i).rightMarks v).map
        (fun label => P.rightFields.get label (y v))).prod) =
      ∏ v : Fin oldG.rightVertices, (((old input i).rightMarks v).map
        (fun label => P.rightFields.get label (y ((R input i).symm v)))).prod := by
    rw [← (R input i).prod_comp]
    apply Finset.prod_congr rfl
    intro v _
    simp only [Equiv.symm_apply_apply]
    exact congrArg (fun marks : List (Fin P.rightFields.length) =>
      (marks.map (fun label => P.rightFields.get label (y v))).prod)
      (input.numberedComponent_rightMarks i v)
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) first left_weights) right_weights

end SymPlGH.TwoSorted
