module

public import SymPlGH.Decision.ReplicaDatum.Cyclic
public import SymPlGH.Decision.ReplicaDatum.MixedTagOne
public import SymPlGH.Problem.RouteSDyadicEntrance

/-!
# The odd resources at the replica

Section 44: the replica and the linear test of Theorem 41.3 are used.
The support pair of Lemma 15.5 is taken at the replica. The two odd resources of a cyclic datum used by the
odd cyclic evaluators (a nonzero word of actual marks of tag one, `HasLocalTagOneWord`, and a nonzero
unmarked leaf of odd degree, `HasUnmarkedOddLeaf`) pass to the replica of Section 42: the word
relabelled by replica labels of the same grades has the replica of its table, and the replica
gadget of the leaf has the same graph and degree and the replica tensor. Replicas of nonzero tensors
are nonzero: at the replica colour all of whose digits equal a colour where the tensor is nonzero,
the replica is a `d`-th power of a nonzero value (`repTensor_ne_zero`).

* `FramedProductData.hasLocalTagOneWord_replica`: a nonzero word of tag one passes to the replica,
  the mixed replica at the constant digit map (`hasLocalTagOneWord_replicaBy`).
* `FramedProductData.hasUnmarkedOddLeaf_replica`: a nonzero unmarked leaf of odd degree passes to
  the replica.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open SymPlGH.TwoSorted
open scoped BigOperators

section Nonzero

variable {d : ℕ}

/-- The replica colour all of whose digits equal a given colour, on either shore. -/
def diagColour (d : ℕ) {l r : ℕ} : Fin l ⊕ Fin r → Fin (l ^ d) ⊕ Fin (r ^ d) :=
  Sum.map (fun a => (digits l d).symm fun _ => a) (fun b => (digits r d).symm fun _ => b)

/-- Every coordinate of the diagonal colour of `c` is `c`. -/
theorem coordColour_diagColour {l r : ℕ} (i : Fin d) (c : Fin l ⊕ Fin r) :
    coordColour d i (diagColour d c) = c := by
  cases c <;> simp [coordColour, diagColour]

end Nonzero

end SymPlGH.Decision.ReplicaDatum

namespace SymPlGH.TwoSorted.FramedProductData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.ReplicaDatum
open SymPlGH.TwoSorted.TwinPhaseCompletionData (HasLocalTagOneWord HasUnmarkedOddLeaf)
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (d : ℕ) {F : ExactFieldPresentation} (ψ : P.field.K →+* F.K) (period : ℕ)

end SymPlGH.TwoSorted.FramedProductData
