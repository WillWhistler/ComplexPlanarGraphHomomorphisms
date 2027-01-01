module

public import SymPlGH.Problem.Ordered.OrderedGraphDisk

/-!
# A vertex star with an interaction on each arm

The distinguished port retains the host colour while arms are
inserted. Capping that port with a unary COPY sums the host
colour. An arm labelled by the identity is an unweighted wire.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGraphDisk

open scoped Classical Matrix

variable {C K : Type} [Fintype C] [Field K] [DecidableEq C]
  {conjugate : K →+* K} {tables : Set (Matrix C C K)} {n : ℕ}

private def applyLast (D : OrderedGraphDisk conjugate tables (n+1))
    (A : Matrix C C K) (label : A ∈ tables) : OrderedGraphDisk conjugate tables (n+1) :=
  D.joinFinal ((edge A label : OrderedGraphDisk conjugate tables 2).reflect) (b := 1)

omit [DecidableEq C] in
private theorem tensor_applyLast (D : OrderedGraphDisk conjugate tables (n+1))
    (A : Matrix C C K) (label : A ∈ tables) (x : Fin n → C) (arm : C) :
    (D.applyLast A label).tensor (Fin.append x (fun _ : Fin 1 => arm)) =
      ∑ c : C, D.tensor (Fin.append x (fun _ : Fin 1 => c)) * A c arm := by
  unfold applyLast joinFinal joinFinalTensor
  have left : (fun i : Fin n => Fin.append x (fun _ : Fin 1 => arm) (Fin.castAdd 1 i)) = x :=
    funext (Fin.append_left x _)
  have right : (fun i : Fin 1 => Fin.append x (fun _ : Fin 1 => arm) (Fin.natAdd n i.rev)) =
      fun _ => arm := funext (fun i => Fin.append_right x _ i.rev)
  simp only [left,right]
  rfl

/-- The three-pin copy tensor is 1 when all pins agree and 0 otherwise. -/
theorem tensor_copyThree (identity : 1 ∈ tables) (x y z : C) :
    (copy (conjugate := conjugate) identity 3).tensor ![x,y,z] =
      if y = x ∧ z = x then 1 else 0 := by
  change SymPlGH.boundaryGraphValue (copyVertexGraph 3) (fun _ => (1 : Matrix C C K))
    (fun _ => 1) ![x,y,z] = _
  rw [boundaryGraphValue_copyVertex_succ]
  have same : (∀ i : Fin 3, (![x,y,z] : Fin 3 → C) i = x) ↔ y = x ∧ z = x := by
    constructor
    · intro h
      exact ⟨h 1,h 2⟩
    · rintro ⟨hy,hz⟩ i
      fin_cases i
      · rfl
      · exact hy
      · exact hz
  simp only [Matrix.cons_val_zero,same]

private def weightedBranch (identity : 1 ∈ tables) (A : Matrix C C K) (label : A ∈ tables) :
    OrderedGraphDisk conjugate tables 3 :=
  ((copy identity 3).applyLast A label).rotateBlocks (a := 1) (b := 2)

private theorem tensor_weightedBranch (identity : 1 ∈ tables) (A : Matrix C C K)
    (label : A ∈ tables) (u arm v : C) :
    (weightedBranch (conjugate := conjugate) identity A label).tensor ![u,arm,v] =
      if u = v then A u arm else 0 := by
  rw [weightedBranch,tensor_rotateBlocks]
  have pins : ![u,arm,v] ∘ (finAddFlip : Fin (1+2) ≃ Fin (2+1)) =
      Fin.append ![v,u] (fun _ : Fin 1 => arm) := by
    funext i
    fin_cases i <;> rfl
  rw [pins,tensor_applyLast,Finset.sum_eq_single v]
  · change (copy (conjugate := conjugate) identity 3).tensor ![v,u,v] * A v arm = _
    rw [tensor_copyThree]
    by_cases eq : u = v
    · simp [eq]
    · simp [eq]
  · intro c _ ne
    change (copy (conjugate := conjugate) identity 3).tensor ![v,u,c] * A c arm = 0
    simp [tensor_copyThree,ne]
  · simp

private theorem join_weightedBranch (D : OrderedGraphDisk conjugate tables (n+1))
    (identity : 1 ∈ tables) (A : Matrix C C K) (label : A ∈ tables)
    (x : Fin n → C) (arm root : C) :
    (D.joinFinal (weightedBranch identity A label) (b := 2)).tensor (Fin.append x ![arm,root]) =
      D.tensor (Fin.append x (fun _ : Fin 1 => root)) * A root arm := by
  unfold joinFinal joinFinalTensor
  have left : (fun i : Fin n => Fin.append x ![arm,root] (Fin.castAdd 2 i)) = x :=
    funext (Fin.append_left x _)
  have right (c : C) :
      Fin.append (fun i : Fin 2 => Fin.append x ![arm,root] (Fin.natAdd n i.rev))
        (fun _ : Fin 1 => c) = ![root,arm,c] := by
    funext i
    refine Fin.addCases (m := 2) (n := 1) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left,Fin.append_right]
      fin_cases j <;> rfl
    · rw [Fin.append_right]
      fin_cases j; rfl
  simp only [left,right,tensor_weightedBranch]
  rw [Finset.sum_eq_single root]
  · rw [ite_eq_left rfl]
  · intro c _ ne
    rw [ite_eq_right ne.symm,mul_zero]
  · simp

private theorem tensor_copyOne (identity : 1 ∈ tables) (x : Fin 1 → C) :
    (copy (conjugate := conjugate) identity 1).tensor x = 1 := by
  change SymPlGH.boundaryGraphValue (copyVertexGraph 1) (fun _ => (1 : Matrix C C K))
    (fun _ => 1) x = 1
  rw [boundaryGraphValue_copyVertex_succ]
  have same (i : Fin 1) : x i = x 0 := by
    congr
    exact Subsingleton.elim _ _
  simp [same]

private theorem rooted_weighted_star (identity : 1 ∈ tables) (n : ℕ) :
    ∀ (A : Fin n → Matrix C C K), (∀ i, A i ∈ tables) →
    ∃ D : OrderedGraphDisk conjugate tables (n+1), ∀ (x : Fin n → C) (root : C),
      D.tensor (Fin.append x (fun _ : Fin 1 => root)) = ∏ i, A i root (x i) := by
  induction n with
  | zero =>
    intro A labels
    exact ⟨copy identity 1,fun x root => by rw [tensor_copyOne]; simp⟩
  | succ n ih =>
    intro A labels
    obtain ⟨first,read⟩ := ih (A ∘ Fin.castSucc) (fun i => labels (Fin.castSucc i))
    refine ⟨first.joinFinal (weightedBranch identity (A (Fin.last n)) (labels (Fin.last n)))
      (b := 2),?_⟩
    intro x root
    have pins : Fin.append x (fun _ : Fin 1 => root) =
        Fin.append (x ∘ Fin.castSucc) ![x (Fin.last n),root] := by
      funext i
      refine Fin.addCases (m := n) (n := 2) (fun j => ?_) (fun j => ?_) i
      · calc
          _ = x (Fin.castSucc j) := Fin.append_left _ _ (Fin.castSucc j)
          _ = _ := (Fin.append_left (x ∘ Fin.castSucc) _ j).symm
      · rw [Fin.append_right]
        fin_cases j
        · exact Fin.append_left x _ (Fin.last n)
        · exact Fin.append_right x _ 0
    rw [pins,join_weightedBranch,read,Fin.prod_univ_castSucc]
    rfl

/-- The ordered star evaluates the product of its actual arm labels
after summing the host colour, including the zero-arity case. -/
theorem exists_weightedVertexStar (identity : 1 ∈ tables)
    (A : Fin n → Matrix C C K) (labels : ∀ i, A i ∈ tables) :
    ∃ D : OrderedGraphDisk conjugate tables n, ∀ x : Fin n → C,
      D.tensor x = ∑ root : C, ∏ i, A i root (x i) := by
  obtain ⟨rooted,read⟩ := rooted_weighted_star (conjugate := conjugate) identity n A labels
  refine ⟨rooted.joinFinal (copy identity 1) (b := 0),?_⟩
  intro x
  change joinFinalTensor rooted.tensor (copy identity 1).tensor x = _
  simp only [joinFinalTensor,tensor_copyOne,mul_one,read]
  rfl

end SymPlGH.OrderedGraphDisk
