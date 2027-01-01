module

public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge

/-!
# The rim of an ordered boundary drawing

Add one edge between every two consecutive exposed vertices. The new edges
are drawn one at a time just above the boundary segment between their ends
(`OrderedBoundaryDrawing.addAdjacentEdge`), so the result is again an ordered
boundary drawing with the same ports in the same order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph Fisher

variable {n : ℕ} {V W E F : Type}

/-- An ordered boundary drawing transported along an incidence equivalence
that fixes every port and sends private vertices to private vertices. -/
def OrderedBoundaryDrawing.transportPorts {G : MultiGraph (Fin n ⊕ V) E} {H : MultiGraph (Fin n ⊕ W) F}
    (D : OrderedBoundaryDrawing G) (i : IncidenceEquiv G H) (inside : V ≃ W)
    (hv : ∀ x, i.vertex x = Sum.map id inside x) : OrderedBoundaryDrawing H where
  drawing := D.drawing.transport i
  boundaryAxis p := by
    have h : i.vertex.symm (.inl p) = .inl p := by
      rw [Equiv.symm_apply_eq, hv]; rfl
    change (D.drawing.point (i.vertex.symm (.inl p))).2 = 0
    rw [h]; exact D.boundaryAxis p
  boundaryOrder := by
    have h (p : Fin n) : i.vertex.symm (.inl p) = .inl p := by
      rw [Equiv.symm_apply_eq, hv]; rfl
    intro p q hpq
    change (D.drawing.point (i.vertex.symm (.inl p))).1 < (D.drawing.point (i.vertex.symm (.inl q))).1
    rw [h, h]; exact D.boundaryOrder hpq
  privateVertices w := by
    have h : i.vertex.symm (.inr w) = .inr (inside.symm w) := by
      rw [Equiv.symm_apply_eq, hv]; simp
    change 0 < (D.drawing.point (i.vertex.symm (.inr w))).2
    rw [h]; exact D.privateVertices _
  privateCurves f t ht := D.privateCurves (i.edge.symm f) t ht

/-- The rim edges below index `k`: edge `j` joins port `j` to port `j + 1`. -/
def rimUpTo (G : MultiGraph (Fin n ⊕ V) E) (k : ℕ) (hk : k ≤ n - 1) :
    MultiGraph (Fin n ⊕ V) (E ⊕ Fin k) where
  src := Sum.elim G.src fun j => .inl (pathSource (⟨j.val, by omega⟩ : Fin (n - 1)))
  dst := Sum.elim G.dst fun j => .inl (pathTarget (⟨j.val, by omega⟩ : Fin (n - 1)))

/-- **The rim graph**: one new edge between every two consecutive ports. -/
abbrev rimGraph (G : MultiGraph (Fin n ⊕ V) E) : MultiGraph (Fin n ⊕ V) (E ⊕ Fin (n - 1)) :=
  rimUpTo G (n - 1) le_rfl

/-- One more rim edge, renumbered. -/
def rimStepEdge (k : ℕ) : (E ⊕ Fin k) ⊕ Unit ≃ E ⊕ Fin (k + 1) where
  toFun
    | .inl (.inl e) => .inl e
    | .inl (.inr j) => .inr j.castSucc
    | .inr _ => .inr (Fin.last k)
  invFun
    | .inl e => .inl (.inl e)
    | .inr j => if h : j.val < k then .inl (.inr ⟨j.val, h⟩) else .inr ()
  left_inv x := by
    rcases x with (e | j) | u
    · rfl
    · simp
    · simp
  right_inv x := by
    rcases x with e | j
    · rfl
    · by_cases h : j.val < k
      · simp [h]
      · have : j = Fin.last k := Fin.ext (by have := j.isLt; simp; omega)
        subst this; simp

/-- Adding the next rim edge to the rim up to step `k` gives the rim up to step `k + 1`. -/
def rimStepEquiv (G : MultiGraph (Fin n ⊕ V) E) (k : ℕ) (hk : k + 1 ≤ n - 1) :
    IncidenceEquiv ((rimUpTo G k (by omega)).withEdge
        (.inl (pathSource (⟨k, by omega⟩ : Fin (n - 1)))) (.inl (pathTarget (⟨k, by omega⟩ : Fin (n - 1)))))
      (rimUpTo G (k + 1) hk) where
  vertex := Equiv.refl _
  edge := rimStepEdge k
  src_eq x := by rcases x with (e | j) | u <;> rfl
  dst_eq x := by rcases x with (e | j) | u <;> rfl

/-- The partial rims of an ordered boundary drawing are drawn. -/
def rimUpToDrawing (G : MultiGraph (Fin n ⊕ V) E) (D : OrderedBoundaryDrawing G) :
    (k : ℕ) → (hk : k ≤ n - 1) → OrderedBoundaryDrawing (rimUpTo G k hk)
  | 0, _ =>
    D.transportPorts ⟨Equiv.refl _, (Equiv.sumEmpty E (Fin 0)).symm,
      fun e => rfl, fun e => rfl⟩ (Equiv.refl V) (fun x => by rcases x <;> rfl)
  | k + 1, hk =>
    ((rimUpToDrawing G D k (by omega)).addAdjacentEdge ⟨k, by omega⟩).transportPorts
      (rimStepEquiv G k hk) (Equiv.refl V) (fun x => by rcases x <;> rfl)

/-- **The rim of an ordered boundary drawing is drawn.** -/
def OrderedBoundaryDrawing.rim {G : MultiGraph (Fin n ⊕ V) E} (D : OrderedBoundaryDrawing G) :
    OrderedBoundaryDrawing (rimGraph G) :=
  rimUpToDrawing G D (n - 1) le_rfl

end SymPlGH
