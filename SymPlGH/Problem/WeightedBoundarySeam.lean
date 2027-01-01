module

public import SymPlGH.Problem.Ordered.OrderedBoundarySeamValue
public import SymPlGH.Problem.Ordered.OrderedMomentSplitRead

/-!
# Mark weights under an ordered interval join

A vertex shared by the two pieces takes the product of its two
weights. All surviving pins, private weights, and original edge
occurrences stay in the exact weighted sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical BigOperators

variable {a b c : ℕ} {V W E F C K : Type}

/-- Weight the joined vertices by their old weights, using a product
only at the shared sites. -/
def boundarySeamWeight [Mul K]
    (L : (Fin a ⊕ (Fin b ⊕ V)) → C → K) (R : (Fin c ⊕ (Fin b ⊕ W)) → C → K) :
    (Fin (a+c) ⊕ (Fin b ⊕ (V ⊕ W))) → C → K
  | .inl i => Fin.addCases (fun j => L (.inl j)) (fun j => R (.inl j.rev)) i
  | .inr (.inl j) => fun x => L (.inr (.inl j)) x * R (.inr (.inl j)) x
  | .inr (.inr (.inl p)) => L (.inr (.inr p))
  | .inr (.inr (.inr q)) => R (.inr (.inr q))

/-- Boundary positions before joining are the ordered concatenation
of the kept and shared intervals. -/
def splitSeamPorts : Fin (a+b) → Fin a ⊕ (Fin b ⊕ V) :=
  splitBoundaryVertexEquiv.symm ∘ Sum.inl

/-- Kept ports come first. -/
@[simp] theorem splitSeamPorts_kept (i : Fin a) :
    splitSeamPorts (V := V) (Fin.castAdd b i) = .inl i :=
  (Equiv.symm_apply_eq _).mpr (splitBoundaryVertexEquiv_kept i).symm

/-- Shared ports follow the kept ports. -/
@[simp] theorem splitSeamPorts_shared (j : Fin b) :
    splitSeamPorts (V := V) (Fin.natAdd a j) = .inr (.inl j) :=
  (Equiv.symm_apply_eq _).mpr (splitBoundaryVertexEquiv_shared j).symm

section Sum

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype C] [CommSemiring K]

omit [Fintype W] [Fintype F] in
private theorem weightedPinnedGraphValue_splitSeam
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E) (kernel : C → C → K)
    (weight : (Fin a ⊕ (Fin b ⊕ V)) → C → K) (x : Fin a → C) (z : Fin b → C) :
    weightedPinnedGraphValue G kernel weight splitSeamPorts (Fin.append x z) =
      ∑ f : V → C, let A := Sum.elim x (Sum.elim z f)
        (∏ v, weight v (A v)) * ∏ e, kernel (A (G.src e)) (A (G.dst e)) := by
  let ren := G.reindexEquiv splitBoundaryVertexEquiv (Equiv.refl E)
  have read := weightedPinnedGraphValue_reindex ren kernel weight splitSeamPorts (Fin.append x z)
  have ports : ren.vertex ∘ splitSeamPorts = Sum.inl := by
    funext p
    exact splitBoundaryVertexEquiv.apply_symm_apply _
  rw [read,ports,weightedPinnedGraphValue_inl]
  apply Finset.sum_congr (by ext; simp)
  intro f _
  dsimp only
  have colours (u : Fin a ⊕ (Fin b ⊕ V)) :
      Sum.elim (Fin.append x z) f (splitBoundaryVertexEquiv u) =
        Sum.elim x (Sum.elim z f) u := by
    rcases u with i | (j | p)
    · simp only [splitBoundaryVertexEquiv_kept,Sum.elim_inl,Fin.append_left]
    · simp only [splitBoundaryVertexEquiv_shared,Sum.elim_inl,Sum.elim_inr,Fin.append_right]
    · simp only [splitBoundaryVertexEquiv_private,Sum.elim_inr]
  congr 1
  · apply Fintype.prod_equiv splitBoundaryVertexEquiv.symm
    intro w
    have atVertex := colours (splitBoundaryVertexEquiv.symm w)
    simpa only [Equiv.apply_symm_apply,ren,MultiGraph.reindexEquiv,Function.comp_apply] using
      congrArg (weight (splitBoundaryVertexEquiv.symm w)) atVertex
  · apply Finset.prod_congr rfl
    intro e _
    change kernel (Sum.elim (Fin.append x z) f (splitBoundaryVertexEquiv (G.src e)))
        (Sum.elim (Fin.append x z) f (splitBoundaryVertexEquiv (G.dst e))) = _
    rw [colours,colours]

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype C] [CommSemiring K] in
private theorem joinedColour_left
    (x : Fin a → C) (y : Fin c → C) (z : Fin b → C) (f : V → C) (g : W → C)
    (u : Fin a ⊕ (Fin b ⊕ V)) :
    Sum.elim (Fin.append x (y ∘ Fin.rev)) (Sum.elim z (Sum.elim f g)) (seamLeft u) =
      Sum.elim x (Sum.elim z f) u := by
  rcases u with i | (j | p)
  · exact Fin.append_left _ _ i
  · rfl
  · rfl

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype C] [CommSemiring K] in
private theorem joinedColour_right
    (x : Fin a → C) (y : Fin c → C) (z : Fin b → C) (f : V → C) (g : W → C)
    (u : Fin c ⊕ (Fin b ⊕ W)) :
    Sum.elim (Fin.append x (y ∘ Fin.rev)) (Sum.elim z (Sum.elim f g)) (seamRight u) =
      Sum.elim y (Sum.elim z g) u := by
  rcases u with i | (j | p)
  · change Fin.append x (y ∘ Fin.rev) (Fin.natAdd a i.rev) = y i
    rw [Fin.append_right,Function.comp_apply,Fin.rev_rev]
  · rfl
  · rfl

/-- The weighted join contracts over the shared colour assignment.
A marked site that becomes private contributes both source weights
in exactly the same summand. -/
theorem weightedPinnedGraphValue_boundarySeam
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E) (H : MultiGraph (Fin c ⊕ (Fin b ⊕ W)) F)
    (kernel : C → C → K) (L : (Fin a ⊕ (Fin b ⊕ V)) → C → K)
    (R : (Fin c ⊕ (Fin b ⊕ W)) → C → K) (x : Fin a → C) (y : Fin c → C) :
    weightedPinnedGraphValue (boundarySeamGraph G H) kernel (boundarySeamWeight L R)
      Sum.inl (Fin.append x (y ∘ Fin.rev)) =
      ∑ z : Fin b → C,
        weightedPinnedGraphValue G kernel L splitSeamPorts (Fin.append x z) *
          weightedPinnedGraphValue H kernel R splitSeamPorts (Fin.append y z) := by
  rw [weightedPinnedGraphValue_inl, sum_colorings_sum (I := Fin b) (J := V ⊕ W)]
  apply Finset.sum_congr (by ext; simp)
  intro z _
  rw [weightedPinnedGraphValue_splitSeam,weightedPinnedGraphValue_splitSeam,
    sum_colorings_sum (I := V) (J := W),Finset.sum_mul_sum]
  apply Finset.sum_congr (by ext; simp)
  intro f _
  apply Finset.sum_congr (by ext; simp)
  intro g _
  simp only [Fintype.prod_sum_type,Fin.prod_univ_add,boundarySeamWeight,boundarySeamGraph,
    Sum.elim_inl,Sum.elim_inr,Fin.addCases_left,Fin.addCases_right,Fin.append_left,Fin.append_right,
    Function.comp_apply,joinedColour_left,joinedColour_right,Finset.prod_mul_distrib]
  have reverse : (∏ i : Fin c, R (.inl i.rev) (y i.rev)) = ∏ i : Fin c, R (.inl i) (y i) := by
    apply Fintype.prod_equiv Fin.revPerm
    intro i
    rfl
  rw [reverse]
  ac_rfl

end Sum

end SymPlGH
