module

public import PlanarHom.Gadgets
public import PlanarHom.RankOne

@[expose] public section

noncomputable section

/-!
# Incidence degrees of parallel two-terminal gadgets

Parallel composition identifies corresponding terminals and keeps all
internal vertices and edge occurrences separate. This includes loops
at either terminal and parallel occurrences inside either gadget.
-/

namespace PlanarHom.TwoTerminal

local instance (priority := 10000) (α : Type*) : DecidableEq α :=
  Classical.decEq α

variable {I J E F : Type*}
  [Fintype E] [Fintype F]

private theorem parallelLeft_terminal_iff (x : Bool ⊕ I)
    (b : Bool) :
    parallelLeft (J := J) x =
      (Sum.inl b : Bool ⊕ (I ⊕ J)) ↔ x = Sum.inl b := by
  cases x <;> simp [parallelLeft, Sum.map]

private theorem parallelRight_terminal_iff (x : Bool ⊕ J)
    (b : Bool) :
    parallelRight (I := I) x =
      (Sum.inl b : Bool ⊕ (I ⊕ J)) ↔ x = Sum.inl b := by
  cases x <;> simp [parallelRight, Sum.map]

private theorem parallelLeft_internal_iff (x : Bool ⊕ I)
    (i : I) :
    parallelLeft (J := J) x =
      (Sum.inr (Sum.inl i) : Bool ⊕ (I ⊕ J)) ↔
      x = Sum.inr i := by
  cases x <;> simp [parallelLeft, Sum.map]

private theorem parallelRight_internal_ne (x : Bool ⊕ J)
    (i : I) :
    parallelRight (I := I) x ≠
      (Sum.inr (Sum.inl i) : Bool ⊕ (I ⊕ J)) := by
  cases x <;> simp [parallelRight, Sum.map]

private theorem parallelLeft_internal_ne (x : Bool ⊕ I)
    (j : J) :
    parallelLeft (J := J) x ≠
      (Sum.inr (Sum.inr j) : Bool ⊕ (I ⊕ J)) := by
  cases x <;> simp [parallelLeft, Sum.map]

private theorem parallelRight_internal_iff (x : Bool ⊕ J)
    (j : J) :
    parallelRight (I := I) x =
      (Sum.inr (Sum.inr j) : Bool ⊕ (I ⊕ J)) ↔
      x = Sum.inr j := by
  cases x <;> simp [parallelRight, Sum.map]

private theorem degree_parallel_at (G : TwoTerminal I E)
    (H : TwoTerminal J F) (v : Bool ⊕ (I ⊕ J)) :
    (G.parallel H).degree v =
      ((Finset.univ.filter (fun e : E =>
          parallelLeft (G.src e) = v)).card +
       (Finset.univ.filter (fun f : F =>
          parallelRight (H.src f) = v)).card) +
      ((Finset.univ.filter (fun e : E =>
          parallelLeft (G.dst e) = v)).card +
       (Finset.univ.filter (fun f : F =>
          parallelRight (H.dst f) = v)).card) := by
  classical
  unfold MultiGraph.degree
  simp only [Finset.card_filter, Fintype.sum_sum_type]
  rfl

theorem degree_parallel_terminal (G : TwoTerminal I E)
    (H : TwoTerminal J F) (b : Bool) :
    (G.parallel H).degree (Sum.inl b) =
      G.degree (Sum.inl b) + H.degree (Sum.inl b) := by
  classical
  rw [degree_parallel_at]
  simp only [parallelLeft_terminal_iff,
    parallelRight_terminal_iff]
  simp [MultiGraph.degree, Nat.add_assoc, Nat.add_left_comm]

theorem degree_parallel_left (G : TwoTerminal I E)
    (H : TwoTerminal J F) (i : I) :
    (G.parallel H).degree (Sum.inr (Sum.inl i)) =
      G.degree (Sum.inr i) := by
  classical
  rw [degree_parallel_at]
  simp only [parallelLeft_internal_iff,
    parallelRight_internal_ne]
  simp [MultiGraph.degree]

theorem degree_parallel_right (G : TwoTerminal I E)
    (H : TwoTerminal J F) (j : J) :
    (G.parallel H).degree (Sum.inr (Sum.inr j)) =
      H.degree (Sum.inr j) := by
  classical
  rw [degree_parallel_at]
  simp only [parallelLeft_internal_ne,
    parallelRight_internal_iff]
  simp [MultiGraph.degree]

/-- Both terminal incidence degrees are odd and all internal
incidence degrees are even. -/
def OddType (G : TwoTerminal I E) : Prop :=
  (∀ b : Bool, Odd (G.degree (Sum.inl b))) ∧
  (∀ i : I, Even (G.degree (Sum.inr i)))

theorem parallel_evenDegree_of_oddType
    (G : TwoTerminal I E) (H : TwoTerminal J F)
    (hG : OddType G) (hH : OddType H) :
    ∀ v : Bool ⊕ (I ⊕ J),
      Even ((G.parallel H).degree v) := by
  intro v
  cases v with
  | inl b =>
      rw [degree_parallel_terminal]
      exact (hG.1 b).add_odd (hH.1 b)
  | inr w =>
      cases w with
      | inl i =>
          rw [degree_parallel_left]
          exact hG.2 i
      | inr j =>
          rw [degree_parallel_right]
          exact hH.2 j

theorem singleEdge_oddType : OddType singleEdge := by
  constructor
  · intro b
    cases b <;> simp [MultiGraph.degree, singleEdge]
  · intro i
    exact i.elim

theorem parallel_singleEdges_evenDegree :
    ∀ v : Bool ⊕ (Empty ⊕ Empty),
      Even ((singleEdge.parallel singleEdge).degree v) :=
  parallel_evenDegree_of_oddType singleEdge singleEdge
    singleEdge_oddType singleEdge_oddType

end PlanarHom.TwoTerminal
