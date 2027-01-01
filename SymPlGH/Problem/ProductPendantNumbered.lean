module

public import SymPlGH.Problem.ProductPendantGraphRead
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMacroAssembly

/-!
# Reading the mark pendant in the numbered fielded palette

The clone has the root's shore. The two junctions have the other
shore. The colour equivalence identifies the supported weights and
uses the transpose Gram on the right.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

/-- Rename the colour domain in an exact rooted sum. -/
theorem rootedWeightedValue_recolour {W E C D K : Type}
    [Fintype W] [Fintype E] [Fintype C] [Fintype D] [CommSemiring K]
    (G : RootedGraph W E) (colour : C ≃ D) (kernel : D → D → K)
    (field : W → D → K) (root : C) :
    rootedWeightedValue G kernel field (colour root) =
      rootedWeightedValue G (fun x y => kernel (colour x) (colour y))
        (fun v x => field v (colour x)) root := by
  unfold rootedWeightedValue
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl W) colour) _ _ ?_
  intro colourings
  have read (v : PUnit.{1} ⊕ W) :
      Sum.elim (fun _ => colour root) ((Equiv.arrowCongr (Equiv.refl W) colour) colourings) v =
        colour (Sum.elim (fun _ => root) colourings v) := by
    cases v <;> rfl
  simp only [read, Equiv.arrowCongr_apply, Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply]

/-- Reversing all occurrences gives the same rooted sum for a symmetric kernel. -/
theorem rootedWeightedValue_reverse {W E C K : Type}
    [Fintype W] [Fintype E] [Fintype C] [CommSemiring K]
    (G : RootedGraph W E) (kernel : C → C → K) (symmetric : ∀ x y, kernel x y = kernel y x)
    (field : W → C → K) (root : C) :
    rootedWeightedValue G.reverse kernel field root = rootedWeightedValue G kernel field root := by
  unfold rootedWeightedValue
  apply Finset.sum_congr rfl
  intro a _
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.prod_congr rfl
  intro e _
  exact symmetric _ _

namespace TwoSorted.ProductPendant

/-- Declare the same shore first when reindexing the two colour sets. -/
def numberedColour (q : ℕ) (side : Bool) : (Fin q ⊕ Fin q) ≃ Fin (q+q) :=
  (if side then Equiv.sumComm _ _ else Equiv.refl _).trans finSumFinEquiv

/-- The rectangular block with the original root's shore as its rows. -/
def shoreBlock {K : Type} {q : ℕ} (A : Fin q → Fin q → K) (side : Bool) : Fin q → Fin q → K :=
  if side then Function.swap A else A

/-- The numbered local weights are supported on the declared shores. -/
def numberedField {K : Type} [Field K] {q : ℕ} (side : Bool) (weight : Fin q → K)
    (site : Fin 1 ⊕ Fin 2) (colour : Fin (q+q)) : K :=
  privateField weight site ((numberedColour q side).symm colour)

/-- Read the two path factors before imposing an orthogonality
assumption on the full numbered block. -/
theorem bundledRooted_read_numbered_paths {K : Type} [Field K] {q period front : ℕ}
    (positive : 0 < period) (bound : front ≤ period)
    (A : Fin q → Fin q → K) (side : Bool) (weight : Fin q → K) (root : Fin q) :
    rootedWeightedValue (VariableRootedBipartiteMacro.oriented ⟨2*period, rooted positive bound⟩ side)
        (symmetricBlock A) (numberedField side weight) (numberedColour q side (.inl root)) =
      ∑ clone, weight clone * bundledPathTable (shoreBlock A side) 1 (period-1) root clone *
        bundledPathTable (shoreBlock A side) front (period-front) root clone := by
  rw [rootedWeightedValue_recolour]
  simp only [numberedField, Equiv.symm_apply_apply]
  let kernel (x y : Fin q ⊕ Fin q) :=
    symmetricBlock A (numberedColour q side x) (numberedColour q side y)
  have read (i j : Fin q) : kernel (.inl i) (.inr j) = shoreBlock A side i j := by
    cases side
    · exact symmetricBlock_left_right A i j
    · exact symmetricBlock_right_left A j i
  have oriented : rootedWeightedValue
      (VariableRootedBipartiteMacro.oriented ⟨2*period, rooted positive bound⟩ side)
      kernel (privateField weight) (.inl root) =
        rootedWeightedValue (rooted positive bound).toLeftRootedGraph
          kernel (privateField weight) (.inl root) := by
    cases side
    · rfl
    · exact rootedWeightedValue_reverse (rooted positive bound).toLeftRootedGraph kernel
        (fun x y => symmetricBlock_symmetric A _ _) (privateField weight) (.inl root)
  rw [oriented]
  exact rootedWeightedValue_eq_paths positive bound kernel (shoreBlock A side) read weight root

end TwoSorted.ProductPendant
end SymPlGH
