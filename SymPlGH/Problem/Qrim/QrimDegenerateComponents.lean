module

public import SymPlGH.Problem.TaggedQrimMixedValue

/-!
# Direct reads when no rim attachment is needed

A connected row-only component receives one free tag. If there is
one original column, its colour already determines the tag. Both
cases keep the original binary and unary occurrences unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {V E C Q K : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype Q] [CommSemiring K]

theorem qTaggedMixedValue_noColumn (G : PlanarHom.MultiGraph V E) (column : V → Bool) (tag : C → Q)
    (edges : E → C → C → K) (fields : V → C → K)
    (connected : ∀ i j, G.componentSetoid Finset.univ i j) (root : V)
    (rowOnly : ∀ v, column v = false) :
    qTaggedMixedValue G column tag edges fields =
      (Fintype.card Q : K) * ∑ a : V → C, (∏ e, edges e (a (G.src e)) (a (G.dst e))) * ∏ v, fields v (a v) := by
  rw [qTaggedMixedValue_eq_restricted G column tag edges fields connected root]
  simp [rowOnly,Finset.sum_const,nsmul_eq_mul]

theorem qTaggedMixedValue_oneColumn (G : PlanarHom.MultiGraph V E) (column : V → Bool) (tag : C → Q)
    (edges : E → C → C → K) (fields : V → C → K)
    (connected : ∀ i j, G.componentSetoid Finset.univ i j) (root : V)
    (atColumn : column root = true) (unique : ∀ v, column v = true → v = root) :
    qTaggedMixedValue G column tag edges fields =
      ∑ a : V → C, (∏ e, edges e (a (G.src e)) (a (G.dst e))) * ∏ v, fields v (a v) := by
  rw [qTaggedMixedValue_eq_restricted G column tag edges fields connected root,Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have columnRead (t : Q) :
      (∀ v, column v = true → tag (a v) = t) ↔ tag (a root) = t :=
    ⟨fun read => read root atColumn,fun eq v col => (unique v col).symm ▸ eq⟩
  simp only [columnRead]
  exact Fintype.sum_ite_eq (tag (a root)) (fun _ => (∏ e, edges e (a (G.src e)) (a (G.dst e))) * ∏ v, fields v (a v))

end SymPlGH.TwoSorted
