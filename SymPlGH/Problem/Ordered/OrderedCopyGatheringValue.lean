module

public import SymPlGH.Problem.Ordered.OrderedCopyGathering
public import SymPlGH.Problem.Ordered.OrderedMomentSplitRead

/-!
# Exact weight of an ordered COPY gathering

At the common root the factor is the product of the original
port weights. There is a bijection of private assignments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {a b : ℕ} {V E C K : Type}

/-- The pins of the ungathered graph induced by pins of the gathered graph: the final interval
    repeats the root pin. -/
def copyGatherPins (pins : Fin (a+1) → C) : Fin (a+(b+1)) → C :=
  Fin.append (pins ∘ Fin.castAdd 1) (fun _ => pins (Fin.last a))

/-- The vertex weight of the gathered graph: the root carries the product of the weights of the
    gathered ports. -/
def copyGatherWeight [CommMonoid K] (weight : Fin (a+(b+1)) ⊕ V → C → K) :
    Fin (a+1) ⊕ V → C → K
  | .inl i => Fin.addCases (fun j => weight (.inl (Fin.castAdd (b+1) j)))
      (fun _ x => ∏ j : Fin (b+1), weight (.inl (Fin.natAdd a j)) x) i
  | .inr v => weight (.inr v)

/-- The gathered weight of a kept boundary vertex is its original weight. -/
@[simp] theorem copyGatherWeight_kept [CommMonoid K]
    (weight : Fin (a+(b+1)) ⊕ V → C → K) (i : Fin a) :
    copyGatherWeight weight (.inl (Fin.castAdd 1 i)) = weight (.inl (Fin.castAdd (b+1) i)) := by
  simp only [copyGatherWeight,Fin.addCases_left]

/-- The gathered weight of the last boundary vertex is the product of the weights of the gathered
    copies. -/
theorem copyGatherWeight_last [CommMonoid K]
    (weight : Fin (a+(b+1)) ⊕ V → C → K) (x : C) :
    copyGatherWeight weight (.inl (Fin.last a)) x =
      ∏ j : Fin (b+1), weight (.inl (Fin.natAdd a j)) x := by
  have last : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
  simp only [copyGatherWeight,last,Fin.addCases_right]

variable [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]

/-- The weighted pinned value of the copy gathered graph equals the weighted pinned value of the
    original graph with the last pin copied to all gathered positions. -/
theorem weightedPinnedGraphValue_copyGather (G : MultiGraph (Fin (a+(b+1)) ⊕ V) E)
    (kernel : C → C → K) (weight : Fin (a+(b+1)) ⊕ V → C → K) (pins : Fin (a+1) → C) :
    weightedPinnedGraphValue (copyGatherGraph G) kernel (copyGatherWeight weight) Sum.inl pins =
      weightedPinnedGraphValue G kernel weight Sum.inl (copyGatherPins (b := b) pins) := by
  rw [weightedPinnedGraphValue_inl,weightedPinnedGraphValue_inl]
  apply Finset.sum_congr (by ext; simp)
  intro f _
  have colour (v : Fin (a+(b+1)) ⊕ V) :
      Sum.elim pins f (copyGatherVertex v) = Sum.elim (copyGatherPins pins) f v := by
    rcases v with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [copyGatherVertex_kept,Sum.elim_inl,copyGatherPins,Fin.append_left,Function.comp_apply]
      · simp only [copyGatherVertex_merged,Sum.elim_inl,copyGatherPins,Fin.append_right]
    · rfl
  dsimp only [copyGatherGraph,Function.comp_apply]
  simp only [colour]
  congr 1
  have last : Fin.natAdd a (0 : Fin 1) = Fin.last a := rfl
  simp only [Fintype.prod_sum_type,Fin.prod_univ_add,Fin.prod_univ_one,Sum.elim_inl,
    Sum.elim_inr,copyGatherWeight_kept,last,copyGatherWeight_last,copyGatherPins,
    Fin.append_left,Fin.append_right,Function.comp_apply]
  rfl

end SymPlGH
