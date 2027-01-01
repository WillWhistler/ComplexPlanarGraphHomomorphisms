module

public import SymPlGH.Problem.BoundaryGramDrawing
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing
public import PlanarHom.RootedPlanarity

/-!
# Joining two ordered graphs at their final ports

The root gluing keeps both sets of occurrences. The second drawing
is reflected, so its remaining ports are read in reverse order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

variable {a b : ℕ} {V W E F : Type}

/-- The vertex reordering that separates the final port of an ordered graph as its root. -/
def finalRootOrder (a : ℕ) (V : Type) : Fin (a+1) ⊕ V ≃ PUnit ⊕ (Fin a ⊕ V) where
  toFun
    | .inl i => Fin.addCases (fun j => .inr (.inl j)) (fun _ => .inl PUnit.unit) i
    | .inr v => .inr (.inr v)
  invFun
    | .inl _ => .inl (Fin.last a)
    | .inr (.inl i) => .inl (Fin.castAdd 1 i)
    | .inr (.inr v) => .inr v
  left_inv := by
    rintro (i | v)
    · refine Fin.addCases (fun j => ?_) (fun u => ?_) i
      · simp only [Fin.addCases_left]
      · have h : u = 0 := Subsingleton.elim _ _
        subst u
        simp only [Fin.addCases_right]
        rfl
    · rfl
  right_inv := by
    rintro (⟨⟩ | (i | v))
    · have last : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
      simp only [last,Fin.addCases_right]
    · simp only [Fin.addCases_left]
    · rfl

/-- Keep the same occurrences with the last vertex as the named root. -/
def finalRootGraph (G : MultiGraph (Fin (a+1) ⊕ V) E) : RootedGraph (Fin a ⊕ V) E :=
  G.reindex (finalRootOrder a V) (Equiv.refl E)

/-- The vertex reordering of two graphs joined at their final ports: the remaining ports of the
    first, then the reversed ports of the second, then the root and the private vertices. -/
def joinedRootOrder (a b : ℕ) (V W : Type) :
    PUnit ⊕ ((Fin b ⊕ W) ⊕ (Fin a ⊕ V)) ≃ Fin (a+b) ⊕ (PUnit ⊕ (V ⊕ W)) where
  toFun
    | .inl p => .inr (.inl p)
    | .inr (.inl (.inl j)) => .inl (Fin.natAdd a j.rev)
    | .inr (.inl (.inr w)) => .inr (.inr (.inr w))
    | .inr (.inr (.inl i)) => .inl (Fin.castAdd b i)
    | .inr (.inr (.inr v)) => .inr (.inr (.inl v))
  invFun
    | .inl i => Fin.addCases (fun j => .inr (.inr (.inl j)))
        (fun j => .inr (.inl (.inl j.rev))) i
    | .inr (.inl p) => .inl p
    | .inr (.inr (.inl v)) => .inr (.inr (.inr v))
    | .inr (.inr (.inr w)) => .inr (.inl (.inr w))
  left_inv := by
    rintro (p | ((j | w) | (i | v))) <;>
      simp only [Fin.addCases_left,Fin.addCases_right,Fin.rev_rev]
  right_inv := by
    rintro (i | (p | (v | w)))
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.addCases_left,Fin.addCases_right,Fin.rev_rev]
    · rfl
    · rfl
    · rfl

/-- The first block of joined ports comes from the first graph. -/
@[simp] theorem joinedRootOrder_symm_left (i : Fin a) :
    (joinedRootOrder a b V W).symm (.inl (Fin.castAdd b i)) = .inr (.inr (.inl i)) :=
  (joinedRootOrder a b V W).symm_apply_eq.mpr rfl

/-- The second block of joined ports comes from the second graph in reverse. -/
@[simp] theorem joinedRootOrder_symm_right (j : Fin b) :
    (joinedRootOrder a b V W).symm (.inl (Fin.natAdd a j)) = .inr (.inl (.inl j.rev)) := by
  apply (joinedRootOrder a b V W).symm_apply_eq.mpr
  change Sum.inl (Fin.natAdd a j) = Sum.inl (Fin.natAdd a j.rev.rev)
  rw [Fin.rev_rev]

/-- Identify the final ports and keep them as one private vertex. -/
def joinFinalBoundaryGraph (G : MultiGraph (Fin (a+1) ⊕ V) E)
    (H : MultiGraph (Fin (b+1) ⊕ W) F) :
    MultiGraph (Fin (a+b) ⊕ (PUnit ⊕ (V ⊕ W))) (F ⊕ E) :=
  (RootedGraph.glue (finalRootGraph H) (finalRootGraph G)).reindex
    (joinedRootOrder a b V W) (Equiv.refl _)

namespace OrderedBoundaryDrawing

variable {G : MultiGraph (Fin (a+1) ⊕ V) E} (D : OrderedBoundaryDrawing G)

def finalCut : ℝ := (D.drawing.point (.inl (Fin.last a))).1

theorem before_final_cut (i : Fin a) :
    (D.drawing.point (.inl (Fin.castAdd 1 i))).1 < D.finalCut :=
  D.boundaryOrder (by simpa only [Fin.lt_def,Fin.val_castAdd,Fin.val_last] using i.isLt)

def atFinalRoot : RootHalfPlaneDrawing (finalRootGraph G) (.inl PUnit.unit) where
  drawing := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing
    (D.drawing.transport (G.reindexEquiv (finalRootOrder a V) (Equiv.refl E)))
    (quadrant D.finalCut true) (quadrant_injective _ _)
  root_zero := quadrant_atCut (D.boundaryAxis (Fin.last a)) rfl true
  point_pos v away := by
    rcases v with p | (i | v)
    · exact (away (congrArg Sum.inl (Subsingleton.elim p PUnit.unit))).elim
    · change 0 < (quadrant D.finalCut true (D.drawing.point (.inl (Fin.castAdd 1 i)))).1
      rw [quadrant_kept (D.boundaryAxis _) (D.before_final_cut i)]
      exact sub_pos.mpr (D.before_final_cut i)
    · exact quadrant_right_of_height _ (D.privateVertices v)
  curve_pos e t ht := quadrant_right_of_height _ (D.privateCurves e t ht)

variable {H : MultiGraph (Fin (b+1) ⊕ W) F} (R : OrderedBoundaryDrawing H)

/-- The resulting boundary has the first graph's ports followed by
the reflected second graph's ports. -/
def joinFinal : OrderedBoundaryDrawing (joinFinalBoundaryGraph G H) := by
  let g := finalRootGraph G
  let h := finalRootGraph H
  let joined := (R.atFinalRoot.attachRooted D.atFinalRoot).transport (RootedGraph.glueIncidenceEquiv h g)
  let drawing := joined.transport ((RootedGraph.glue h g).reindexEquiv
    (joinedRootOrder a b V W) (Equiv.refl _))
  have left (i : Fin a) :
      drawing.point (.inl (Fin.castAdd b i)) =
      ((D.drawing.point (.inl (Fin.castAdd 1 i))).1 - D.finalCut,0) := by
    change joined.point ((joinedRootOrder a b V W).symm (.inl (Fin.castAdd b i))) = _
    rw [joinedRootOrder_symm_left]
    change RootHalfPlaneDrawing.reflect
      (quadrant D.finalCut true (D.drawing.point (.inl (Fin.castAdd 1 i)))) = _
    rw [quadrant_kept (D.boundaryAxis _) (D.before_final_cut i)]
    change (-(D.finalCut - (D.drawing.point (.inl (Fin.castAdd 1 i))).1),0) = _
    rw [neg_sub]
  have right (j : Fin b) :
      drawing.point (.inl (Fin.natAdd a j)) =
      (R.finalCut - (R.drawing.point (.inl (Fin.castAdd 1 j.rev))).1,0) := by
    change joined.point ((joinedRootOrder a b V W).symm (.inl (Fin.natAdd a j))) = _
    rw [joinedRootOrder_symm_right]
    exact quadrant_kept (R.boundaryAxis _) (R.before_final_cut j.rev) true
  apply OrderedBoundaryDrawing.ofNonnegative drawing
  · rintro (i | (p | (v | w)))
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [left]
      · rw [right]
    · cases p
      change 0 ≤ (R.atFinalRoot.drawing.point (.inl PUnit.unit)).2
      rw [R.atFinalRoot.root_zero]
    · exact (quadrant_height (D.privateVertices v) true).le
    · exact (quadrant_height (R.privateVertices w) true).le
  · rintro (f | e) t inside
    · exact quadrant_height (R.privateCurves f t inside) true
    · exact quadrant_height (D.privateCurves e t inside) true
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [left]
    · rw [right]
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro lt <;> dsimp only
    · rw [left,left]
      exact sub_lt_sub_right (D.boundaryOrder (by
        simpa only [Fin.lt_def,Fin.val_castAdd] using lt)) _
    · rw [left,right]
      exact (sub_neg.mpr (D.before_final_cut i)).trans (sub_pos.mpr (R.before_final_cut j.rev))
    · exfalso
      simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at lt
      omega
    · rw [right,right]
      apply sub_lt_sub_left _ _
      apply R.boundaryOrder
      have order : i < j := by
        simpa only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using lt
      have rev := Fin.rev_lt_rev.mpr order
      simpa only [Fin.lt_def,Fin.val_castAdd] using rev

end OrderedBoundaryDrawing
end SymPlGH
