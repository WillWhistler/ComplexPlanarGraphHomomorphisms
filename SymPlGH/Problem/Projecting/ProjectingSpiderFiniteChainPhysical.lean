module

public import SymPlGH.Problem.Projecting.ProjectingSpiderFiniteChainSemantics

/-!
# Physical triangle chains as finite graph sums

The flat sum over all internal vertex colours agrees with the
recursive physical chain used in the projecting-half algebra. The
identification uses symmetry of `H` and the regular-unitary triangle
law only when comparing different orders of the output legs.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators

variable {q : ℕ}

/-- The physical triangle of a symmetric matrix is symmetric in its outputs. -/
theorem physicalTriangle_swap_outputs
    (H : Matrix (Fin q) (Fin q) ℂ)
    (hsymm : ∀ a b, H a b = H b a)
    (inner first second : Fin q) :
    physicalTriangle H inner first second =
      physicalTriangle H inner second first := by
  unfold physicalTriangle
  rw [hsymm first second]
  ring

/-- The finite chain of the physical triangle is the physical chain. -/
theorem finiteChainFrom_physical
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (g : Fin q → ℂ) (head : Fin q) :
    ∀ tail : List (Fin q),
      finiteChainFrom (physicalTriangle H)
          (transformedUnary G g) head tail =
        physicalChainFrom H G g head tail := by
  intro tail
  induction tail generalizing head with
  | nil => rfl
  | cons next tail ih =>
      simp only [finiteChainFrom, physicalChainFrom]
      apply Finset.sum_congr rfl
      intro inner _
      rw [ih inner]

/-- Reading the output tuple from the far end changes only its order. -/
theorem chainReverseInitial_perm (n : ℕ)
    (outer : Fin (n + 1) → Fin q) :
    List.Perm
      (outer (Fin.last n) :: chainReverseInitial n outer)
      (List.ofFn outer) := by
  let initial := List.ofFn (fun t : Fin n => outer t.castSucc)
  have hrev : (chainReverseInitial n outer).Perm initial := by
    exact List.reverse_perm initial
  have hcomm :
      (outer (Fin.last n) :: chainReverseInitial n outer).Perm
        (chainReverseInitial n outer ++ [outer (Fin.last n)]) := by
    simpa using (List.perm_append_comm
      (l₁ := [outer (Fin.last n)])
      (l₂ := chainReverseInitial n outer))
  have hlist : initial ++ [outer (Fin.last n)] =
      List.ofFn outer := by
    simpa [initial] using (List.ofFn_succ' outer).symm
  rw [← hlist]
  exact hcomm.trans (hrev.append (List.Perm.refl _))

/-- The finite graph sum equals the physical chain at every positive
arity. The nullary case is represented by a separate isolated vertex. -/
theorem finiteChainSum_physicalChain
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hsymm : ∀ a b, H a b = H b a)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ c : Fin q, (∑ y : Fin q, G y c) = 1)
    (htriangle : TriangleLaw H G)
    (g : Fin q → ℂ) (n : ℕ)
    (outer : Fin (n + 1) → Fin q) :
    finiteChainSum (physicalTriangle H)
        (transformedUnary G g) n outer =
      physicalChain H G g (List.ofFn outer) := by
  rw [finiteChainSum_eq_from (physicalTriangle H)
    (transformedUnary G g)
    (physicalTriangle_swap_outputs H hsymm)]
  rw [finiteChainFrom_physical]
  have hright :
      physicalChainFrom H G g (outer (Fin.last n))
          (chainReverseInitial n outer) =
        physicalChain H G g
          (outer (Fin.last n) :: chainReverseInitial n outer) := rfl
  rw [hright]
  exact physicalChain_perm H G hunitary hcolumns htriangle g
    (chainReverseInitial_perm n outer)

end SymPlGH.ProjectingSpider
