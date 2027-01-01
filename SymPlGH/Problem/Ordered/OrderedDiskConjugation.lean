module

public import SymPlGH.Problem.Ordered.OrderedGraphDisk

/-!
# Conjugating the labels of an ordered graph disk

The same drawing and port order realize the mapped tensor.
Complex conjugation preserves primitive squared norms and commutes
with each of the contractions in the assembly.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped BigOperators Classical

variable {C K : Type} [Fintype C] [Field K]

/-- If the tables are closed under a ring endomorphism, applying it to an ordered boundary graph
    value gives an ordered boundary graph value. -/
theorem conjugateBoundaryTensor_actual (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (labels : ∀ A ∈ tables, A.map conjugate ∈ tables)
    {n : ℕ} {f : (Fin n → C) → K} (actual : f ∈ orderedBoundaryGraphValues tables n) :
    conjugate ∘ f ∈ orderedBoundaryGraphValues tables n := by
  obtain ⟨V,E,_,_,G,drawing,A,mem,rfl⟩ := actual
  exact ⟨V,E,inferInstance,inferInstance,G,drawing,fun e => (A e).map conjugate,
    fun e => labels _ (mem e),
    funext fun x => (boundaryGraphValue_map_labels G A conjugate x).symm⟩

/-- If the conjugation is an involution preserving the tables, conjugating a norm assembly gives a
    norm assembly of the conjugated tensor. -/
theorem OrderedGraphNormAssembly.conjugateLabels (conjugate : K →+* K)
    (tables : Set (Matrix C C K)) (primitives : Set K)
    (involutive : Function.Involutive conjugate)
    (labels : ∀ A ∈ tables, A.map conjugate ∈ tables)
    {n : ℕ} {f : (Fin n → C) → K} (source : OrderedGraphNormAssembly conjugate tables primitives n f) :
    OrderedGraphNormAssembly conjugate tables primitives n (conjugate ∘ f) := by
  induction source with
  | @primitive n f norm =>
    apply OrderedGraphNormAssembly.primitive
    have read : tensorSquaredNorm conjugate (conjugate ∘ f) = tensorSquaredNorm conjugate f := by
      simp only [tensorSquaredNorm, Function.comp_apply]
      apply Finset.sum_congr rfl
      intro x _
      rw [involutive (f x), mul_comm]
    exact read.symm ▸ norm
  | reindex index _ ih =>
    exact .reindex index ih
  | @juxtapose a b f g _ _ ihF ihG =>
    have read : conjugate ∘ juxtaposeBoundaryTensors f g =
        juxtaposeBoundaryTensors (conjugate ∘ f) (conjugate ∘ g) :=
      funext (fun x => map_mul conjugate _ _)
    exact read.symm ▸ .juxtapose ihF ihG
  | @join a b f g actualF actualG _ _ ihF ihG =>
    have read : conjugate ∘ joinFinalTensor f g =
        joinFinalTensor (conjugate ∘ f) (conjugate ∘ g) := by
      funext x
      simp [Function.comp_apply, joinFinalTensor, map_sum]
    exact read.symm ▸ .join
      (conjugateBoundaryTensor_actual _ _ labels actualF)
      (conjugateBoundaryTensor_actual _ _ labels actualG) ihF ihG
  | @cap b f actual _ ih =>
    have read : conjugate ∘ capInitialTensor f = capInitialTensor (conjugate ∘ f) := by
      funext x
      simp [Function.comp_apply, capInitialTensor, map_sum]
    exact read.symm ▸ .cap (conjugateBoundaryTensor_actual _ _ labels actual) ih

namespace OrderedGraphDisk

variable {conjugate : K →+* K} {tables : Set (Matrix C C K)} {n : ℕ}

/-- The same disk with conjugated occurrences. Reflect the result
to reverse its boundary cut when placing a conjugate mirror. -/
def conjugateLabels (D : OrderedGraphDisk conjugate tables n)
    (involutive : Function.Involutive conjugate)
    (labels : ∀ A ∈ tables, A.map conjugate ∈ tables) : OrderedGraphDisk conjugate tables n :=
  ⟨conjugate ∘ D.tensor, conjugateBoundaryTensor_actual conjugate tables labels D.actual,
    D.assembled.conjugateLabels conjugate tables _ involutive labels⟩

/-- Conjugating the labels conjugates the tensor. -/
@[simp] theorem tensor_conjugateLabels (D : OrderedGraphDisk conjugate tables n)
    (involutive : Function.Involutive conjugate) (labels : ∀ A ∈ tables, A.map conjugate ∈ tables)
    (x : Fin n → C) :
    (D.conjugateLabels involutive labels).tensor x = conjugate (D.tensor x) := rfl

end OrderedGraphDisk
end SymPlGH
