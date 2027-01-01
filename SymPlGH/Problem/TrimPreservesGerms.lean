module

public import PlanarHom.PlanarRadialTails
public import PlanarHom.PlanarityLRRealizationGermPieces
public import PlanarHom.PlaneDrawingReverse

/-!
# Choose a common trim on the actual outgoing rays

A compact part of each edge beyond its straight germ has positive
distance from the original endpoint. Shrinking the common radius
below those distances makes every literal trimmed port lie on the
specified outgoing ray.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn PlanarityLRRealization Set unitInterval

variable {V E : Type} {G : MultiGraph V E}

private theorem dartPath_off_host (d : PlaneDrawing G) (a : Dart E) (t : I) (inside : Inside t) :
    d.dartPath a t ≠ d.point (G.dartPair a).1 := by
  rcases a with ⟨e,b⟩
  cases b
  · exact d.interior_avoids e (unitInterval.symm t) ((inside_symm_iff _).mpr inside) (G.dst e)
  · exact d.interior_avoids e t inside (G.src e)

private theorem positive_germ_separation (d : PlaneDrawing G) (a : Dart E) {ε : ℝ} (positive : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ≤ firstThird, ε < (t : ℝ) →
      ρ ≤ dist (d.dartPath a t) (d.point (G.dartPair a).1) := by
  let lower : I := ⟨min ε (firstThird : ℝ),⟨le_min positive.le firstThird.property.1,
    (min_le_right _ _).trans firstThird.property.2⟩⟩
  have lowerPos : 0 < (lower : ℝ) := lt_min positive (by norm_num [firstThird])
  have before : lower ≤ firstThird := by
    change min ε (firstThird : ℝ) ≤ (firstThird : ℝ)
    exact min_le_right _ _
  let f (t : I) := dist (d.dartPath a t) (d.point (G.dartPair a).1)
  have cont : Continuous f := by dsimp only [f]; fun_prop
  obtain ⟨base,atBase,minimal⟩ := (isCompact_Icc (a := lower) (b := firstThird)).exists_isMinOn
    ⟨lower,le_rfl,before⟩ cont.continuousOn
  have interior : Inside base :=
    ⟨lowerPos.trans_le atBase.1,lt_of_le_of_lt atBase.2 (by norm_num [firstThird])⟩
  refine ⟨f base,dist_pos.mpr (dartPath_off_host d a base interior),?_⟩
  intro t early late
  exact minimal ⟨(min_le_left ε _).trans late.le,early⟩

/-- The original finite drawing has a uniform trim at which every
port is a strictly positive step along its specified original germ. -/
theorem exists_trimming_along_germs [Finite V] [Finite E] (d : PlaneDrawing G) (rays : Dart E → Plane)
    (germs : ∀ a, StraightGerm (d.dartPath a) (d.point (G.dartPair a).1) (rays a)) :
    ∃ r : ℝ, ∃ T : d.Trimming r, 0 < r ∧
      (∀ v p, p ∈ d.forbidden v → 4*r < dist p (d.point v)) ∧
      ∀ a : Dart E, ∃ k : ℝ, 0 < k ∧
        T.port (a.1,!a.2) = d.point (G.dartPair a).1 + k • rays a := by
  choose ε speed εPos speedPos straight using germs
  choose ρ ρPos separated using fun a => positive_germ_separation d a (εPos a)
  obtain ⟨r₀,r₀Pos,margin⟩ := d.exists_vertex_radius
  obtain ⟨g,gPos,fit⟩ := PlaneDrawing.finite_positive_lower_bound ρ ρPos
  let r := min r₀ (g/2)
  have rPos : 0 < r := lt_min r₀Pos (half_pos gPos)
  have shrunk (v : V) (p : Plane) (forbidden : p ∈ d.forbidden v) : 4*r < dist p (d.point v) := by
    have small : r ≤ r₀ := min_le_left _ _
    linarith [margin v p forbidden]
  let T := d.trimming rPos shrunk
  refine ⟨r,T,rPos,shrunk,?_⟩
  intro a
  let t : I := if a.2 then T.left a.1 else unitInterval.symm (T.right a.1)
  have tPos : 0 < (t : ℝ) := by
    rcases a with ⟨e,b⟩
    cases b
    · change (0 : ℝ) < 1 - (T.right e : ℝ)
      exact sub_pos.mpr (T.right_inside e).2
    · exact (T.left_inside e).1
  have early : t ≤ firstThird := by
    rcases a with ⟨e,b⟩
    cases b
    · change 1 - (T.right e : ℝ) ≤ (firstThird : ℝ)
      have late : (secondThird : ℝ) < (T.right e : ℝ) := (T.right_bounds e).1
      norm_num [firstThird,secondThird] at late ⊢
      linarith
    · exact (T.left_bounds e).2.le
  have readPort : d.dartPath a t = T.port (a.1,!a.2) := by
    rcases a with ⟨e,b⟩
    cases b
    · change d.curve e (unitInterval.symm (unitInterval.symm (T.right e))) = d.curve e (T.right e)
      rw [unitInterval.symm_symm]
    · rfl
  have size : dist (d.dartPath a t) (d.point (G.dartPair a).1) = r := by
    rw [readPort]
    rcases a with ⟨e,b⟩
    cases b
    · exact T.right_sphere e
    · exact T.left_sphere e
  have inGerm : (t : ℝ) ≤ ε a := by
    by_contra! late
    have far := separated a t early late
    rw [size] at far
    have small : r ≤ g/2 := min_le_right _ _
    linarith [fit a]
  exact ⟨speed a * (t : ℝ),mul_pos (speedPos a) tPos,readPort.symm.trans (straight a t inGerm)⟩

end PlanarHom.MultiGraph.PlaneDrawing
