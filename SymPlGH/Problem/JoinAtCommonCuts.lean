module

public import SymPlGH.Problem.AttachAtPlacedCrossing

/-!
# Join two measured drawings at their complete common cut row

The shared cut labels are identified. All private vertices
and all original subdivided curves retain their positions.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

variable {V W A B E F : Type}

/-- A vertex of the left drawing in the joined drawing. -/
abbrev leftCommonCutVertex : V ⊕ A → V ⊕ (W ⊕ A) :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

/-- A vertex of the right drawing in the joined drawing. -/
abbrev rightCommonCutVertex (names : B ≃ A) : W ⊕ B → V ⊕ (W ⊕ A) :=
  Sum.inr ∘ Sum.map id names

/-- The incidences of both whole subdivisions on their
identified cut vertices. -/
def joinAtCommonCuts (G : MultiGraph (V ⊕ A) E) (H : MultiGraph (W ⊕ B) F) (names : B ≃ A) :
    MultiGraph (V ⊕ (W ⊕ A)) (E ⊕ F) where
  src := Sum.elim (leftCommonCutVertex ∘ G.src) (rightCommonCutVertex names ∘ H.src)
  dst := Sum.elim (leftCommonCutVertex ∘ G.dst) (rightCommonCutVertex names ∘ H.dst)

namespace PlaneDrawing

variable {G : MultiGraph (V ⊕ A) E} {H : MultiGraph (W ⊕ B) F}
  (D : PlaneDrawing G) (Q : PlaneDrawing H) (names : B ≃ A)
  (same : ∀ b, D.point (.inr (names b)) = Q.point (.inr b))
  (only : D.support ∩ Q.support ⊆ range (D.point ∘ Sum.inr))

theorem point_on_drawing {V₀ E₀ : Type} {G₀ : MultiGraph V₀ E₀} (D₀ : PlaneDrawing G₀) (v : V₀) :
    D₀.point v ∈ D₀.support := Or.inl (mem_range_self v)

theorem curve_on_drawing {V₀ E₀ : Type} {G₀ : MultiGraph V₀ E₀} (D₀ : PlaneDrawing G₀) (e : E₀) (t : I) :
    D₀.curve e t ∈ D₀.support := Or.inr (mem_iUnion_of_mem e (mem_range_self t))

/-- The actual geometric drawing after identifying all and only
the given cut positions. -/
def joinOnPlacedCuts : PlaneDrawing (G.joinAtCommonCuts H names) := by
  let point : V ⊕ (W ⊕ A) → Plane :=
    Sum.elim (D.point ∘ Sum.inl) (Sum.elim (Q.point ∘ Sum.inl) (D.point ∘ Sum.inr))
  have leftAt (v : V ⊕ A) : point (leftCommonCutVertex v) = D.point v := by
    cases v <;> rfl
  have rightAt (w : W ⊕ B) : point (rightCommonCutVertex names w) = Q.point w := by
    rcases w with w | b
    · rfl
    · exact same b
  have cutRead (a : A) : D.point (.inr a) = Q.point (.inr (names.symm a)) := by
    simpa only [Equiv.apply_symm_apply] using same (names.symm a)
  have leftClear (e : E) (t : I) (live : Inside t) : D.curve e t ∉ Q.support := by
    intro hit
    obtain ⟨a,read⟩ := only ⟨D.curve_on_drawing e t,hit⟩
    exact D.interior_avoids e t live (.inr a) read.symm
  have rightClear (e : F) (t : I) (live : Inside t) : Q.curve e t ∉ D.support := by
    intro hit
    obtain ⟨a,read⟩ := only ⟨hit,Q.curve_on_drawing e t⟩
    exact Q.interior_avoids e t live (.inr (names.symm a)) (read.symm.trans (cutRead a))
  have privateApart (v : V) (w : W) : D.point (.inl v) ≠ Q.point (.inl w) := by
    intro equal
    obtain ⟨a,read⟩ := only ⟨D.point_on_drawing (.inl v),equal.symm ▸ Q.point_on_drawing (.inl w)⟩
    exact Sum.inr_ne_inl (D.point_injective read)
  refine {
    point := point
    point_injective := ?_
    curve := Sum.elim D.curve Q.curve
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_ }
  · rintro (v | w | a) (v' | w' | a') eq
    · exact congrArg Sum.inl (Sum.inl.inj (D.point_injective eq))
    · exact (privateApart v w' eq).elim
    · exact (Sum.inl_ne_inr (D.point_injective eq)).elim
    · exact (privateApart v' w eq.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Q.point_injective eq))
    · exact (Sum.inl_ne_inr (Q.point_injective (eq.trans (cutRead a')))).elim
    · exact (Sum.inr_ne_inl (D.point_injective eq)).elim
    · exact (Sum.inr_ne_inl (Q.point_injective ((cutRead a).symm.trans eq))).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Sum.inr.inj (D.point_injective eq))
  · rintro (e | f)
    · exact (D.curve_zero e).trans (leftAt (G.src e)).symm
    · exact (Q.curve_zero f).trans (rightAt (H.src f)).symm
  · rintro (e | f)
    · exact (D.curve_one e).trans (leftAt (G.dst e)).symm
    · exact (Q.curve_one f).trans (rightAt (H.dst f)).symm
  · rintro (e | e) (f | f) s t active live eq
    · obtain ⟨sameEdge,sameTime⟩ := D.interior_injective e f s t active live eq
      exact ⟨congrArg Sum.inl sameEdge,sameTime⟩
    · exact (leftClear e s active (eq.symm ▸ Q.curve_on_drawing f t)).elim
    · exact (rightClear e s active (eq.symm ▸ D.curve_on_drawing f t)).elim
    · obtain ⟨sameEdge,sameTime⟩ := Q.interior_injective e f s t active live eq
      exact ⟨congrArg Sum.inr sameEdge,sameTime⟩
  · rintro (e | e) t live (v | w | a) eq
    · exact D.interior_avoids e t live (.inl v) eq
    · exact leftClear e t live (eq.symm ▸ Q.point_on_drawing (.inl w))
    · exact D.interior_avoids e t live (.inr a) eq
    · exact rightClear e t live (eq.symm ▸ D.point_on_drawing (.inl v))
    · exact Q.interior_avoids e t live (.inl w) eq
    · exact rightClear e t live (eq.symm ▸ D.point_on_drawing (.inr a))

/-- Joining at common cuts places each vertex of the first drawing where that drawing does. -/
@[simp] theorem joinOnPlacedCuts_point_left (v : V ⊕ A) :
    (D.joinOnPlacedCuts Q names same only).point (leftCommonCutVertex v) = D.point v := by
  cases v <;> rfl

/-- Joining at common cuts places each vertex of the second drawing where that drawing does. -/
@[simp] theorem joinOnPlacedCuts_point_right (v : W ⊕ B) :
    (D.joinOnPlacedCuts Q names same only).point (rightCommonCutVertex names v) = Q.point v := by
  rcases v with v | b
  · rfl
  · exact same b

/-- Joining at common cuts keeps the curves of the first drawing. -/
@[simp] theorem joinOnPlacedCuts_curve_left (e : E) :
    (D.joinOnPlacedCuts Q names same only).curve (.inl e) = D.curve e := rfl

/-- Joining at common cuts keeps the curves of the second drawing. -/
@[simp] theorem joinOnPlacedCuts_curve_right (e : F) :
    (D.joinOnPlacedCuts Q names same only).curve (.inr e) = Q.curve e := rfl

end PlaneDrawing
end PlanarHom.MultiGraph
