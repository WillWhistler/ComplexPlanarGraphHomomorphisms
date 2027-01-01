module

public import SymPlGH.Evaluation.Parity.OpenClass
public import SymPlGH.Paper.GadgetsNeutral

/-!
# Only Eulerian graphs count, at any number of terminals (Lemma 16.1)

If all moments vanish at odd degrees, the value on twin classes of every gadget with an inner
vertex of odd degree is zero, whatever the number of its terminals; in particular the value of
every graph that is not Eulerian is zero.

* `classMark`: the value on twin classes of a gadget with `k` terminals at an ordinary lift (the
  moment at every inner vertex and the core on every edge); `classMark_eq_zero_of_odd`.
* `TwinnedHadamard.classValue_eq_zero_of_odd`: the same for the value on twin classes of a
  twinned Hadamard matrix; the closed graphs and the problem of a presentation follow
  (`closedValue_eq_zero_of_odd'`, `value_eq_zero_of_odd'`).
* The case of two terminals is `classTwoMark_eq_zero_of_odd'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Faces

open PlanarHom SymPlGH PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open SymPlGH.Evaluation.Parity SymPlGH.Hardness.Ordinary SymPlGH.FiniteType
open scoped BigOperators Classical

section Lift

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D)

/-- The value on twin classes of a gadget with `k` terminals at the indices `pin`: the sum over
the indices of the inner vertices of the moments at their degrees times the core on the edges. -/
def classMark {k : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (Gr : PlanarHom.MultiGraph (Fin k ⊕ V) E) (pin : Fin k → Fin L.order) : ℂ :=
  ∑ a : V → Fin L.order, (∏ v, liftMoment L (a v) (Gr.degree (.inr v))) *
    ∏ e, L.core (Sum.elim pin a (Gr.src e)) (Sum.elim pin a (Gr.dst e))

/-- **Only Eulerian graphs count** (Lemma 16.1): if all moments vanish at odd degrees,
the value on twin classes of a gadget with an inner vertex of odd degree is zero, for every
number of terminals. -/
theorem classMark_eq_zero_of_odd_core (hodd : OddMomentsVanish L) {k : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (Gr : PlanarHom.MultiGraph (Fin k ⊕ V) E) {v : V}
    (hv : Odd (Gr.degree (.inr v))) (pin : Fin k → Fin L.order) : classMark L Gr pin = 0 := by
  unfold classMark
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (hodd (a v) _ hv), zero_mul]

end Lift

section TwoMarks

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

theorem classTwoMark_eq_classMark {V E : Type} [Fintype V] [Fintype E]
    (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (pin : Fin 2 → Fin L.order) :
    classTwoMark L Gr pin = classMark L Gr pin := rfl

/-- The case of two terminals of Lemma 16.1. -/
theorem classTwoMark_eq_zero_of_odd' (hodd : OddMomentsVanish L) {V E : Type} [Fintype V]
    [Fintype E] (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) {v : V}
    (hv : Odd (Gr.degree (.inr v))) (pin : Fin 2 → Fin L.order) : classTwoMark L Gr pin = 0 := by
  rw [classTwoMark_eq_classMark]
  exact classMark_eq_zero_of_odd_core L hodd Gr hv pin

end TwoMarks

end SymPlGH.Paper.Faces

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

open scoped Classical in
/-- **Only Eulerian graphs count** (Lemma 16.1), for a twinned Hadamard matrix: if every
moment vanishes at every odd degree, the value on twin classes of a gadget with an inner vertex
of odd degree is zero at every index of its terminals, whatever their number. -/
theorem classValue_eq_zero_of_odd (odd : ∀ a d, Odd d → T.moment a d = 0) {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (v : V)
    (hv : Odd (vertexDegree G (.inr v))) (α : Fin n → Fin T.order) :
    T.classValue G α = 0 := by
  unfold classValue
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (odd _ _ hv), zero_mul]

open scoped Classical in
/-- The value of a gadget with an inner vertex of odd degree is zero, from its value on twin
classes. -/
theorem gadgetValue_eq_zero_of_odd' (odd : ∀ a d, Odd d → T.moment a d = 0) {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (v : V)
    (hv : Odd (vertexDegree G (.inr v))) (x : Fin n → Fin q) :
    gadgetValue (Matrix.of M) G x = 0 := by
  rw [T.gadgetValue_eq_classValue, classValue_eq_zero_of_odd odd G v hv, mul_zero]

open scoped Classical in
/-- The graph case of Lemma 16.1: the value of a graph with a vertex of odd degree is
zero. -/
theorem closedValue_eq_zero_of_odd' (odd : ∀ a d, Odd d → T.moment a d = 0) {W E : Type}
    [Fintype W] [Fintype E] (G : MultiGraph W E) (w : W) (hw : Odd (vertexDegree G w)) :
    ∑ σ : W → Fin q, ∏ e, M (σ (G.src e)) (σ (G.dst e)) = 0 := by
  have := gadgetValue_eq_zero_of_odd' odd (closedGadget G) w
    (by rwa [vertexDegree_closedGadget]) Fin.elim0
  rw [← this]
  rfl

/-- The graph case of Lemma 16.1 for the problem of a presentation: `Pl-GH(P)` is zero
on every plane graph that is not Eulerian. -/
theorem value_eq_zero_of_odd' {q : ℕ} (P : Presentation q)
    (T : TwinnedHadamard P.denotation.table) (odd : ∀ a d, Odd d → T.moment a d = 0)
    (input : PlaneGraphInput) (h : input.val.Valid) (w : Fin input.val.vertices)
    (hw : Odd (vertexDegree (input.val.toGraph h) w)) : value P input = 0 := by
  apply P.field.intoQbar.injective
  rw [map_zero, ← closedValue_eq_zero_of_odd' (T := T) odd (input.val.toGraph h) w hw]
  unfold value
  rw [map_sum]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun σ _ => ?_
  rw [map_prod]
  rfl

end TwinnedHadamard

end SymPlGH.Paper

end
