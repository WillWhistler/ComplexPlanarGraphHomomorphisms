module

public import SymPlGH.Problem.Ordered.OrderedBoundaryCutRotate
public import SymPlGH.Problem.Ordered.OrderedBoundaryOperations

/-!
# Relabelling the ports of an ordered-boundary drawing by a dihedral motion

An ordered-boundary drawing of a graph whose ports are relabelled by a
cyclic shift `i ↦ i + c`, or by a reflection `i ↦ c - i`, gives an
ordered-boundary drawing of the graph itself (`rotateCut`,
`reflectBoundary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.BoundaryRelabel

open PlanarHom PlanarHom.MultiGraph

variable {V E : Type}

/-- Reindexing twice is reindexing by the composite. -/
theorem reindex_reindex {W : Type} (G : MultiGraph W E) (e₁ e₂ : W ≃ W) :
    (G.reindex e₁ (Equiv.refl E)).reindex e₂ (Equiv.refl E) = G.reindex (e₁.trans e₂) (Equiv.refl E) :=
  rfl

/-- Reindexing a multigraph by identities gives the same graph. -/
theorem reindex_refl {W : Type} (G : MultiGraph W E) : G.reindex (Equiv.refl W) (Equiv.refl E) = G := by
  cases G; rfl

/-- Reindexing depends only on the permutation. -/
theorem reindex_congr {W : Type} (G : MultiGraph W E) {e₁ e₂ : W ≃ W} (h : e₁ = e₂) :
    G.reindex e₁ (Equiv.refl E) = G.reindex e₂ (Equiv.refl E) := by rw [h]

/-- The port relabelling `i ↦ π i` on the first summand. -/
def portPerm (n : ℕ) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n ⊕ V) := π.sumCongr (Equiv.refl V)

/-- The cyclic boundary graph is the reindexing by the rotation. -/
theorem cyclic_eq {m : ℕ} (G : MultiGraph (Fin (m + 2) ⊕ V) E) :
    cyclicBoundaryGraph G = G.reindex (portPerm (V := V) (m + 2) (finRotate (m + 2))) (Equiv.refl E) :=
  rfl

/-- The reflected boundary graph is the reindexing by the reversal. -/
theorem reflected_eq {n : ℕ} (G : MultiGraph (Fin n ⊕ V) E) :
    reflectedBoundaryGraph G = G.reindex (portPerm (V := V) n Fin.revPerm) (Equiv.refl E) :=
  rfl

/-- A cyclic shift of the ports. -/
theorem nonempty_of_addRight {m : ℕ} (G : MultiGraph (Fin (m + 1) ⊕ V) E) (c : Fin (m + 1))
    (D : OrderedBoundaryDrawing (G.reindex (portPerm (m + 1) (Equiv.addRight c)) (Equiv.refl E))) :
    Nonempty (OrderedBoundaryDrawing G) := by
  rcases m with _ | m
  · have : portPerm (V := V) 1 (Equiv.addRight c) = Equiv.refl _ := by
      ext x; rcases x with i | v
      · simp [portPerm, Subsingleton.elim (i + c) i]
      · rfl
    rw [this, reindex_refl] at D
    exact ⟨D⟩
  · -- rotate until the shift returns to zero
    have step : ∀ (d : ℕ) (c : Fin (m + 2)), c.val + d = m + 1 →
        OrderedBoundaryDrawing (G.reindex (portPerm (m + 2) (Equiv.addRight c)) (Equiv.refl E)) →
        Nonempty (OrderedBoundaryDrawing G) := by
      have rot : ∀ c : Fin (m + 2),
          OrderedBoundaryDrawing (G.reindex (portPerm (m + 2) (Equiv.addRight c)) (Equiv.refl E)) →
          OrderedBoundaryDrawing (G.reindex (portPerm (m + 2) (Equiv.addRight (c + 1))) (Equiv.refl E)) := by
        intro c D
        have D' := D.rotateCut
        rw [cyclic_eq, reindex_reindex] at D'
        refine cast (congrArg OrderedBoundaryDrawing (reindex_congr _ ?_)) D'
        ext x; rcases x with i | v
        · simp only [portPerm, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
            Equiv.coe_addRight, finRotate_apply]
          congr 1
          abel
        · rfl
      intro d
      induction d with
      | zero =>
        intro c hc D
        have hlast : c = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        have D2 := rot c D
        rw [hlast, Fin.last_add_one] at D2
        have e : portPerm (V := V) (m + 2) (Equiv.addRight (0 : Fin (m + 2))) = Equiv.refl _ := by
          ext x; rcases x with i | v <;> simp [portPerm]
        rw [e, reindex_refl] at D2
        exact ⟨D2⟩
      | succ d ih =>
        intro c hc D
        refine ih (c + 1) ?_ (rot c D)
        have hlt : c < Fin.last (m + 1) := by
          rw [Fin.lt_def, Fin.val_last]; omega
        rw [Fin.val_add_one_of_lt hlt]
        omega
    exact step (m + 1 - c.val) c (by have := c.isLt; omega) D

/-- A reflection of the ports. -/
theorem nonempty_of_subLeft {m : ℕ} (G : MultiGraph (Fin (m + 1) ⊕ V) E) (c : Fin (m + 1))
    (D : OrderedBoundaryDrawing (G.reindex (portPerm (m + 1) (Equiv.subLeft c)) (Equiv.refl E))) :
    Nonempty (OrderedBoundaryDrawing G) := by
  have D' := D.reflectBoundary
  rw [reflected_eq, reindex_reindex] at D'
  refine nonempty_of_addRight G (Fin.last m - c) ?_
  refine cast (congrArg OrderedBoundaryDrawing (reindex_congr _ ?_)) D'
  ext x; rcases x with i | v
  · simp only [portPerm, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.subLeft_apply,
      Fin.revPerm_apply, Equiv.coe_addRight]
    rw [← Fin.last_sub]
    congr 1
    abel
  · rfl

end SymPlGH.BoundaryRelabel
