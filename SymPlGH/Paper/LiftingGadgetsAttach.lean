module

public import SymPlGH.Paper.GadgetsNewVertex
public import SymPlGH.Paper.ReductionTypePrinted

/-!
# Weighted values of gadgets with sides under attaching a rooted graph

For a square matrix `M` read on edges between the two sides (`readSides`), the weighted value of a
gadget with sides (`gadgetInstanceValue`) is the sum over the indices of the inner vertices of the
weights and the entries on the edges.

* `sidedRootValue`: the weighted value of a rooted graph as a function of the index of its root, the
  root carrying no weight.
* `gadgetInstanceValue_attachAt`: attaching a rooted graph at a vertex `r` multiplies the summand of
  the host by the rooted value at the index of `r`.
* `gadgetInstanceValue_attachAt_terminal`: attached at a terminal, the value is multiplied by the
  rooted value at the index of the terminal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators Classical

section Attach

variable {n : ℕ} {V E W F : Type}

/-- The sides of the attached graph: those of the host, and those of the new vertices of the
rooted graph. -/
def attachSort (sort : Fin n ⊕ V → Fin 2) (sortW : W → Fin 2) : Fin n ⊕ (V ⊕ W) → Fin 2 :=
  Sum.elim (fun i => sort (.inl i)) (Sum.elim (fun v => sort (.inr v)) sortW)

theorem attachSort_hostVertex (sort : Fin n ⊕ V → Fin 2) (sortW : W → Fin 2) (u : Fin n ⊕ V) :
    attachSort sort sortW (hostVertex u) = sort u := by
  rcases u with _ | _ <;> rfl

theorem attachSort_rootedVertex (sort : Fin n ⊕ V → Fin 2) (sortW : W → Fin 2) (r : Fin n ⊕ V)
    (u : PUnit.{1} ⊕ W) :
    attachSort sort sortW (rootedVertex r u) = Sum.elim (fun _ => sort r) sortW u := by
  rcases u with _ | _
  · exact attachSort_hostVertex sort sortW r
  · rfl

/-- **The weighted value of a rooted graph** at the index `b` of its root, of side `sR`: the sum over
the indices of the new vertices of their weights and of the entries on the edges. -/
def sidedRootValue {q : ℕ} (M : Matrix (Fin q) (Fin q) Qbar) [Fintype W] [Fintype F]
    (H : MultiGraph (PUnit.{1} ⊕ W) F) (sR : Fin 2) (sortW : W → Fin 2) (ω : W → Fin q → Qbar)
    (b : Fin q) : Qbar :=
  ∑ γ : W → Fin q, (∏ w, ω w (γ w)) *
    ∏ f, readSides M (Sum.elim (fun _ => sR) sortW (H.src f)) (Sum.elim (fun _ => sR) sortW (H.dst f))
      (Sum.elim (fun _ => b) γ (H.src f)) (Sum.elim (fun _ => b) γ (H.dst f))

/-- **The weighted value of an attached graph**: the summand of the host at the indices `β` of its
inner vertices gains the rooted value at the index of the root vertex `r`. -/
theorem gadgetInstanceValue_attachAt {q : ℕ} (M : Matrix (Fin q) (Fin q) Qbar) [Fintype V]
    [Fintype W] [Fintype E] [Fintype F] (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
    (r : Fin n ⊕ V) (H : MultiGraph (PUnit.{1} ⊕ W) F) (sortW : W → Fin 2) (ω : V → Fin q → Qbar)
    (ωH : W → Fin q → Qbar) (αT : Fin n → Fin q) :
    gadgetInstanceValue M (attachAt G r H) (attachSort sort sortW) (Sum.elim ω ωH) αT =
      ∑ β : V → Fin q, (∏ v, ω v (β v)) * sidedRootValue M H (sort r) sortW ωH (Sum.elim αT β r) *
        ∏ e, readSides M (sort (G.src e)) (sort (G.dst e)) (Sum.elim αT β (G.src e))
          (Sum.elim αT β (G.dst e)) := by
  unfold gadgetInstanceValue sidedRootValue
  rw [sum_sumArrow_split]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [attachAt, Sum.elim_inl, Sum.elim_inr, elim_hostVertex, elim_rootedVertex,
    attachSort_hostVertex, attachSort_rootedVertex]
  ring

/-- **Attaching at a terminal** multiplies the weighted value by the rooted value at the index of
the terminal. -/
theorem gadgetInstanceValue_attachAt_terminal {q : ℕ} (M : Matrix (Fin q) (Fin q) Qbar) [Fintype V]
    [Fintype W] [Fintype E] [Fintype F] (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
    (i : Fin n) (H : MultiGraph (PUnit.{1} ⊕ W) F) (sortW : W → Fin 2) (ω : V → Fin q → Qbar)
    (ωH : W → Fin q → Qbar) (αT : Fin n → Fin q) :
    gadgetInstanceValue M (attachAt G (.inl i) H) (attachSort sort sortW) (Sum.elim ω ωH) αT =
      gadgetInstanceValue M G sort ω αT * sidedRootValue M H (sort (.inl i)) sortW ωH (αT i) := by
  rw [gadgetInstanceValue_attachAt, gadgetInstanceValue, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Sum.elim_inl]
  ring

end Attach

end SymPlGH.Paper
