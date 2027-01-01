module

public import SymPlGH.Problem.VertexStarFirstExit

/-!
# Isolating the original branches near a vertex

Discard the compact remainder of each edge beyond its retained endpoint
slices. This separates a neighbourhood of the vertex from later returns
of the same edge, including the middle of a loop.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn Set unitInterval RibbonDrawing

variable {V E : Type*} {G : MultiGraph V E}

/-- In an open neighbourhood of the vertex, the drawing support consists
exactly of the retained original branches. -/
theorem exists_localSupport_eq_vertexStar [Finite V] [Finite E] (D : PlaneDrawing G)
    {v : V} {H : Plane ≃ₜ Plane} {c : {a : Dart E // (G.dartPair a).1 = v} → I}
    (positive : ∀ a, 0 < c a)
    (S : ProperVertexStar {a : Dart E // (G.dartPair a).1 = v} H (D.point v)
      (fun a => D.dartPath a.val (c a)))
    (reads : ∀ a (t : I), S.arm a t = D.dartPath a.val (middleParameter 0 (c a) (positive a).le t))
    (incident : Nonempty {a : Dart E // (G.dartPair a).1 = v}) :
    ∃ U : Set Plane, IsOpen U ∧ D.point v ∈ U ∧
      D.support ∩ U = (⋃ a, range (S.arm a)) ∩ U := by
  classical
  let A := {a : Dart E // (G.dartPair a).1 = v}
  let source (e : E) (h : G.src e = v) : A := ⟨(e,true),by simpa [dartPair] using h⟩
  let target (e : E) (h : G.dst e = v) : A := ⟨(e,false),by simpa [dartPair] using h⟩
  let lo (e : E) : I := if h : G.src e = v then c (source e h) else 0
  let hi (e : E) : I := if h : G.dst e = v then σ (c (target e h)) else 1
  let oldVertices := D.point '' ({v}ᶜ : Set V)
  let remaining (e : E) := D.curve e '' Icc (lo e) (hi e)
  let bad := oldVertices ∪ ⋃ e, remaining e
  have badClosed : IsClosed bad := by
    have corners : IsCompact oldVertices := (Set.toFinite _).image _ |>.isCompact
    have edges : IsCompact (⋃ e, remaining e) :=
      isCompact_iUnion (fun e => isCompact_Icc.image (D.curve e).continuous)
    exact (corners.union edges).isClosed
  have rootOff : D.point v ∉ bad := by
    rintro (⟨w,wOff,equal⟩ | hit)
    · exact wOff (D.point_injective equal)
    · obtain ⟨e,t,ht,equal⟩ := mem_iUnion.mp hit
      by_cases zero : t = 0
      · subst t
        have eq := D.point_injective ((D.curve_zero e).symm.trans equal)
        have lower := ht.1
        dsimp [lo] at lower
        rw [dite_eq_left eq] at lower
        exact (not_le_of_gt (positive (source e eq))) lower
      by_cases one : t = 1
      · subst t
        have eq := D.point_injective ((D.curve_one e).symm.trans equal)
        have upper := ht.2
        dsimp [hi] at upper
        rw [dite_eq_left eq] at upper
        have realUpper : (1 : ℝ) ≤ 1 - (c (target e eq) : ℝ) := upper
        have realPos : (0 : ℝ) < (c (target e eq) : ℝ) := positive _
        linarith
      exact D.interior_avoids e t (inside_of_ne_endpoints zero one) v equal
  have oldCover : D.support ⊆ (⋃ a, range (S.arm a)) ∪ bad := by
    rintro p (⟨w,rfl⟩ | hit)
    · by_cases root : w = v
      · subst w
        obtain ⟨a⟩ := incident
        exact Or.inl (mem_iUnion.mpr ⟨a,(S.arm a).source_mem_range⟩)
      · exact Or.inr (Or.inl ⟨w,root,rfl⟩)
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp hit
      by_cases low : lo e ≤ t
      · by_cases high : t ≤ hi e
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨e,t,⟨low,high⟩,rfl⟩))
        · have h : G.dst e = v := by
            by_contra off
            have endpoint : hi e = 1 := by simp [hi,off]
            exact high (endpoint ▸ le_top)
          let a := target e h
          have upper : σ (c a) < t := by simpa [hi,h,a] using lt_of_not_ge high
          have revUpper : σ t ≤ c a := by
            change (1 : ℝ) - (t : ℝ) ≤ (c a : ℝ)
            change (1 : ℝ) - (c a : ℝ) < (t : ℝ) at upper
            linarith
          obtain ⟨s,read⟩ := middleParameter_surjective_Icc 0 (c a) (positive a) bot_le revUpper
          refine Or.inl (mem_iUnion.mpr ⟨a,s,?_⟩)
          rw [reads,read]
          change D.curve e (σ (σ t)) = D.curve e t
          rw [symm_symm]
      · have h : G.src e = v := by
          by_contra off
          exact low (by simp [lo,off])
        let a := source e h
        have lower : t ≤ c a := by simpa [lo,h,a] using (lt_of_not_ge low).le
        obtain ⟨s,read⟩ := middleParameter_surjective_Icc 0 (c a) (positive a) bot_le lower
        refine Or.inl (mem_iUnion.mpr ⟨a,s,?_⟩)
        rw [reads,read]
        rfl
  refine ⟨badᶜ,badClosed.isOpen_compl,rootOff,?_⟩
  ext x
  constructor
  · rintro ⟨hit,off⟩
    exact ⟨(oldCover hit).resolve_right off,off⟩
  · rintro ⟨hit,off⟩
    obtain ⟨a,t,rfl⟩ := mem_iUnion.mp hit
    apply And.intro _ off
    rw [reads]
    apply Or.inr
    refine mem_iUnion.mpr ⟨a.val.1,?_⟩
    rcases a.val with ⟨e,direction⟩
    cases direction
    · exact ⟨σ (middleParameter 0 (c a) (positive a).le t),rfl⟩
    · exact ⟨middleParameter 0 (c a) (positive a).le t,rfl⟩

end PlanarHom.MultiGraph.PlaneDrawing
