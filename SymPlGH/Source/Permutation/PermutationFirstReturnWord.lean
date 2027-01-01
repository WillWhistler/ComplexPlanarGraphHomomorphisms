module

public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbedding
public import Mathlib.Data.List.Chain

/-! Reading the first return of a permutation from an explicit chain of darts. -/

@[expose] public section

namespace SymPlGH.Source.Permutation

/-- A successor chain gives the location after every numbered step. -/
theorem pow_apply_getElem_of_isChain {A : Type*} (perm : Equiv.Perm A)
    {start : A} {tail : List A}
    (chain : (start :: tail).IsChain (fun a b => perm a = b))
    (step : ℕ) (bound : step < (start :: tail).length) :
    (perm ^ step) start = (start :: tail)[step] := by
  induction step with
  | zero => simp
  | succ step ih =>
    have before : step < (start :: tail).length := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih before]
    exact chain.getElem step bound

/-- A displayed chain between consecutive marked points certifies first
return when every internal point avoids the marks. -/
theorem firstReturnOnEmbedding_of_chains
    {A B : Type*} (perm : Equiv.Perm A) (ret : Equiv.Perm B)
    (embed : B → A) (arc : B → List A)
    (chain : ∀ p, (embed p :: (arc p ++ [embed (ret p)])).IsChain (fun a b => perm a = b))
    (avoid : ∀ p a, a ∈ arc p → ∀ q, a ≠ embed q) :
    FirstReturnOnEmbedding perm ret embed := by
  intro p
  let length := (arc p).length + 1
  let walk := embed p :: (arc p ++ [embed (ret p)])
  have walkLength : walk.length = length + 1 := by simp [walk, length]
  refine ⟨length, by simp [length], ?_, ?_⟩
  · have inWalk : length < walk.length := by omega
    have read : (perm ^ length) (embed p) = walk[length] :=
      pow_apply_getElem_of_isChain perm (chain p) length inWalk
    rw [read]
    change (embed p :: (arc p ++ [embed (ret p)]))[(arc p).length + 1] = embed (ret p)
    rw [List.getElem_cons_succ, List.getElem_append_right (Nat.le_refl _)]
    simp
  · intro step positive before q
    have inWalk : step < walk.length := by omega
    have read : (perm ^ step) (embed p) = walk[step] :=
      pow_apply_getElem_of_isChain perm (chain p) step inWalk
    rw [read]
    obtain ⟨offset, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    have inArc : offset < (arc p).length := by
      change offset.succ < (arc p).length + 1 at before
      omega
    change (embed p :: (arc p ++ [embed (ret p)]))[offset + 1] ≠ embed q
    rw [List.getElem_cons_succ, List.getElem_append_left inArc]
    exact avoid p _ (List.getElem_mem inArc) q

end SymPlGH.Source.Permutation
