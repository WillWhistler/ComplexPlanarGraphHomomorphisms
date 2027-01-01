module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroAssembly
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram

/-!
# Numeric mark records for rooted macros

The recorded rows have the same ordering as the variable macro
graph: old vertices, the private blocks attached on the left,
then the private blocks attached on the right.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedMacroAssembly

open scoped Classical

private theorem ofFn_flatten_prod {A : Type*} {m n : ℕ} (f : Fin m × Fin n → A) :
    List.ofFn (fun i : Fin (m*n) => f (finProdFinEquiv.symm i)) =
      (List.ofFn fun a : Fin m => List.ofFn fun b : Fin n => f (a,b)).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext a
  apply List.ofFn_inj.mpr
  funext b
  have read : (⟨a.val * n + b.val,by
      calc
        _ < (a.val+1)*n := by simp [Nat.add_mul,b.isLt]
        _ ≤ m*n := Nat.mul_le_mul_right _ a.isLt⟩ : Fin (m*n)) =
      finProdFinEquiv (a,b) := by
    apply Fin.ext
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [read,Equiv.symm_apply_apply]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {base : PlaneInput} {same opposite : ℕ} (C : MarkedMacroAssembly R base same opposite)

private theorem leftAt {v : VariableMacroWeights.Vertex base.val same opposite}
    {i : Fin C.graph.val.leftVertices} (place : base.val.macroVertexEquiv same opposite v = .inl i) :
    (C.input.leftMarks i).map Fin.val = (C.placeLeft v).map Fin.val := by
  let rename := base.val.macroVertexEquiv same opposite
  have read := (congrArg rename.symm place).symm.trans (rename.symm_apply_apply v)
  exact congrArg (fun site => (C.placeLeft site).map Fin.val) read

private theorem rightAt {v : VariableMacroWeights.Vertex base.val same opposite}
    {i : Fin C.graph.val.rightVertices} (place : base.val.macroVertexEquiv same opposite v = .inr i) :
    (C.input.rightMarks i).map Fin.val = (C.placeRight v).map Fin.val := by
  let rename := base.val.macroVertexEquiv same opposite
  have read := (congrArg rename.symm place).symm.trans (rename.symm_apply_apply v)
  exact congrArg (fun site => (C.placeRight site).map Fin.val) read

set_option backward.isDefEq.respectTransparency false in
/-- The left numeric rows track the old left vertices, the private
left rows of left templates, and the private left rows of right templates. -/
theorem publicRecord_left :
    C.input.publicRecord.2.1 =
      List.ofFn (fun i => (C.left i).rootMarks.map Fin.val) ++
      (List.ofFn fun i => List.ofFn fun j => ((C.left i).sameMarks j).map Fin.val).flatten ++
      (List.ofFn fun i => List.ofFn fun j => ((C.right i).oppositeMarks j).map Fin.val).flatten := by
  let g := base.val
  let root (i : Fin g.leftVertices) := (C.left i).rootMarks.map Fin.val
  let left (s : Fin g.leftVertices × Fin same) := ((C.left s.1).sameMarks s.2).map Fin.val
  let right (s : Fin g.rightVertices × Fin opposite) := ((C.right s.1).oppositeMarks s.2).map Fin.val
  let rowAt (i : Fin (g.leftVertices + g.leftVertices*same + g.rightVertices*opposite)) :=
    (C.input.leftMarks i).map Fin.val
  have rows : rowAt =
      Fin.append (Fin.append root (fun i => left (finProdFinEquiv.symm i)))
        (fun i => right (finProdFinEquiv.symm i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
        exact C.leftAt (v := .inl (.inl j)) rfl
      · obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
        simp only [Fin.append_left,Fin.append_right,Equiv.symm_apply_apply]
        exact C.leftAt (v := .inr ⟨.inl a,.inl b⟩) rfl
    · obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
      simp only [Fin.append_right,Equiv.symm_apply_apply]
      exact C.leftAt (v := .inr ⟨.inr a,.inr b⟩) rfl
  change List.ofFn rowAt = _
  rw [rows,List.ofFn_fin_append,List.ofFn_fin_append,ofFn_flatten_prod,ofFn_flatten_prod]

set_option backward.isDefEq.respectTransparency false in
/-- The right numeric rows use the corresponding old and private
blocks, in the same template order. -/
theorem publicRecord_right :
    C.input.publicRecord.2.2 =
      List.ofFn (fun i => (C.right i).rootMarks.map Fin.val) ++
      (List.ofFn fun i => List.ofFn fun j => ((C.left i).oppositeMarks j).map Fin.val).flatten ++
      (List.ofFn fun i => List.ofFn fun j => ((C.right i).sameMarks j).map Fin.val).flatten := by
  let g := base.val
  let root (i : Fin g.rightVertices) := (C.right i).rootMarks.map Fin.val
  let left (s : Fin g.leftVertices × Fin opposite) := ((C.left s.1).oppositeMarks s.2).map Fin.val
  let right (s : Fin g.rightVertices × Fin same) := ((C.right s.1).sameMarks s.2).map Fin.val
  let rowAt (i : Fin (g.rightVertices + g.leftVertices*opposite + g.rightVertices*same)) :=
    (C.input.rightMarks i).map Fin.val
  have rows : rowAt =
      Fin.append (Fin.append root (fun i => left (finProdFinEquiv.symm i)))
        (fun i => right (finProdFinEquiv.symm i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
        exact C.rightAt (v := .inl (.inr j)) rfl
      · obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
        simp only [Fin.append_left,Fin.append_right,Equiv.symm_apply_apply]
        exact C.rightAt (v := .inr ⟨.inl a,.inr b⟩) rfl
    · obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
      simp only [Fin.append_right,Equiv.symm_apply_apply]
      exact C.rightAt (v := .inr ⟨.inr a,.inl b⟩) rfl
  change List.ofFn rowAt = _
  rw [rows,List.ofFn_fin_append,List.ofFn_fin_append,ofFn_flatten_prod,ofFn_flatten_prod]

end SymPlGH.TwoSorted.MarkedMacroAssembly
