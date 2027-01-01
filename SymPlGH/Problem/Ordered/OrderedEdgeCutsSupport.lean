module

public import SymPlGH.Problem.Ordered.OrderedEdgeCuts

/-!
# Support of a drawing subdivided at ordered edge cuts

The consecutive closed parameter intervals cover each entire original
occurrence. Subdivision preserves the original vertices and edge support,
including loops, isolated vertices, and rows with no cuts.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Set unitInterval RibbonDrawing

variable {V E : Type*} (C : OrderedEdgeCuts E) {G : MultiGraph V E}

private theorem piece_times_order (a : C.Piece) : C.time a.1 a.2.castSucc < C.time a.1 a.2.succ :=
  (C.time a.1).strictMono ((Fin.castSucc_lt_succ_iff).mpr le_rfl)

/-- The curve parameter of a piece ranges over the corresponding closed
original interval. -/
theorem parameter_range (a : C.Piece) :
    range (C.parameter a) = Icc (C.time a.1 a.2.castSucc) (C.time a.1 a.2.succ) := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact middleParameter_bounds _ _ _ _
  · intro t hit
    exact middleParameter_surjective_Icc _ _ (C.piece_times_order a) hit.1 hit.2

/-- Every original parameter occurs in one of the numbered pieces. At a
cut either neighbouring piece gives the same endpoint. -/
theorem exists_piece_parameter (e : E) (t : I) :
    ∃ (j : Fin (C.count e+1)) (s : I), C.parameter ⟨e,j⟩ s = t := by
  let candidates := Finset.univ.filter (fun j : Fin (C.count e+1) => C.time e j.castSucc ≤ t)
  have hasCandidate : candidates.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [show ((0 : Fin (C.count e+1)).castSucc) = 0 from Fin.ext rfl,C.start]
    exact bot_le
  let j := candidates.max' hasCandidate
  have left : C.time e j.castSucc ≤ t := (Finset.mem_filter.mp (candidates.max'_mem hasCandidate)).2
  have right : t ≤ C.time e j.succ := by
    by_contra! late
    have beforeLast : j.val < C.count e := by
      by_contra! final
      have atEnd : j.succ = Fin.last (C.count e+1) := Fin.ext (by
        have bound := j.isLt
        simp only [Fin.val_last,Fin.val_succ]
        omega)
      rw [atEnd,C.finish] at late
      exact late.not_ge le_top
    let next : Fin (C.count e+1) := ⟨j.val+1,by omega⟩
    have nextRead : next.castSucc = j.succ := Fin.ext rfl
    have mem : next ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by rw [nextRead]; exact late.le⟩
    have maximal := candidates.le_max' next mem
    exact (Nat.not_succ_le_self _) maximal
  obtain ⟨s,read⟩ := middleParameter_surjective_Icc _ _ (C.piece_times_order ⟨e,j⟩) left right
  exact ⟨j,s,read⟩

/-- Splitting a family of curves keeps the union of its exact ranges. -/
theorem iUnion_piece_ranges (curve : E → C(I,Plane)) :
    (⋃ a : C.Piece, range ((curve a.1).comp (C.parameter a))) = ⋃ e, range (curve e) := by
  apply Subset.antisymm
  · intro p atPiece
    obtain ⟨a,t,rfl⟩ := mem_iUnion.mp atPiece
    exact mem_iUnion.mpr ⟨a.1,C.parameter a t,rfl⟩
  · intro p atOldEdge
    obtain ⟨e,t,rfl⟩ := mem_iUnion.mp atOldEdge
    obtain ⟨j,s,read⟩ := C.exists_piece_parameter e t
    exact mem_iUnion.mpr ⟨⟨e,j⟩,s,congrArg (curve e) read⟩

/-- Subdivision leaves the entire set drawn in the plane unchanged. -/
@[simp] theorem drawing_support (D : PlaneDrawing G) : (C.drawing D).support = D.support := by
  have edges : (⋃ a : C.Piece, range ((C.drawing D).curve a)) = ⋃ e, range (D.curve e) :=
    C.iUnion_piece_ranges D.curve
  unfold PlaneDrawing.support
  rw [edges]
  apply Subset.antisymm
  · rintro _ (⟨v,rfl⟩ | onEdge)
    · rcases v with v | a
      · exact Or.inl ⟨v,rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨a.1,C.time a.1 (C.cutIndex a),rfl⟩)
    · exact Or.inr onEdge
  · rintro _ (⟨v,rfl⟩ | onEdge)
    · exact Or.inl ⟨.inl v,rfl⟩
    · exact Or.inr onEdge

end PlanarHom.MultiGraph.OrderedEdgeCuts
