module

public import SymPlGH.Problem.Ordered.OrderedBalancedTemplate
public import SymPlGH.Problem.Ordered.OrderedPortStemDrawing
public import PlanarHom.PrescribedDomainAliases

/-!
# Register the marked legs of an ordered gate

The old tensor's exposed variables become private. The new marked
edges join them to the original ordered slot numbers. An appended
neutral label distinguishes the edges that the path compiler stretches.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open PlanarHom.FixedGadgetNetwork PlanarHom.FiniteLanguageAliases
open scoped BigOperators Classical Matrix

variable {n b : ℕ} {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]

private def stemSplitColours : ((Fin n → C) × (V → C)) ≃ ((Fin n ⊕ V) → C) where
  toFun a := Sum.elim a.1 a.2
  invFun colour := (colour ∘ Sum.inl,colour ∘ Sum.inr)
  left_inv := fun _ => rfl
  right_inv := by intro colour; funext x; cases x <;> rfl

/-- Each stem contracts only its own new and old port. The internal
colours belonging to the original gate are independently summed. -/
theorem boundaryGraphValue_portStemsIndexed (G : MultiGraph (Fin n ⊕ V) E)
    (A : E → Matrix C C K) (B : Fin n → Matrix C C K) (pins : Fin n → C) :
    boundaryGraphValue (portStemGraph G) (Sum.elim A B) (fun _ => 1) pins =
      ∑ mid : Fin n → C, boundaryGraphValue G A (fun _ => 1) mid * ∏ i, B i (pins i) (mid i) := by
  simp only [boundaryGraphValue,Finset.prod_const_one,one_mul]
  have enumeration : @Pi.instFintype (Fin n ⊕ V) (fun _ => C) (Classical.decEq _) _ _ =
      (inferInstance : Fintype ((Fin n ⊕ V) → C)) := Subsingleton.elim _ _
  rw [enumeration]
  rw [← stemSplitColours.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro mid _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro inside _
  rw [Fintype.prod_sum_type]
  rfl

/-- Adding a stem edge with matrix `B` at every port gives the value obtained by summing the
    original boundary value over middle colours against the product of the stem entries. -/
theorem boundaryGraphValue_portStems (G : MultiGraph (Fin n ⊕ V) E)
    (A : E → Matrix C C K) (B : Matrix C C K) (pins : Fin n → C) :
    boundaryGraphValue (portStemGraph G) (Sum.elim A (fun _ => B)) (fun _ => 1) pins =
      ∑ mid : Fin n → C, boundaryGraphValue G A (fun _ => 1) mid * ∏ i, B (pins i) (mid i) :=
  boundaryGraphValue_portStemsIndexed G A (fun _ => B) pins

namespace OrderedBalancedTemplate

variable {charge : Fin b → ℤ} (T : OrderedBalancedTemplate charge n)

/-- Only the new stems use the appended reserved label. -/
def stemLabel : Fin T.edgeCount ⊕ Fin n → Fin (b+1)
  | .inl e => (T.label e).castAdd 1
  | .inr _ => Fin.last b

/-- The stem graph has zero charge divergence. -/
theorem portStems_balanced (v : Fin n ⊕ (Fin n ⊕ Fin T.privateCount)) :
    chargeDivergence (portStemGraph T.graph) (appendOne charge 0 ∘ T.stemLabel) v = 0 := by
  rcases v with i | v
  · simp [chargeDivergence_eq_sub, portStemGraph, stemLabel, Fintype.sum_sum_type,appendOne_aux]
  · simpa [chargeDivergence_eq_sub,portStemGraph,stemLabel,Fintype.sum_sum_type,
      appendOne_old,appendOne_aux] using T.balanced v

/-- The marked disk has the same ordered exposed port indices as its
original, with a neutral reserved label on every leg. -/
def stemmed : OrderedBalancedTemplate (appendOne charge 0) n :=
  ofDrawing (portStemGraph T.graph) T.drawing.portStems T.stemLabel T.portStems_balanced

end OrderedBalancedTemplate
end SymPlGH
