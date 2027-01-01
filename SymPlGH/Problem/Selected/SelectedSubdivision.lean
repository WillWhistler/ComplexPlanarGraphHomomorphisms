module

public import SymPlGH.Problem.Ordered.OrderedGraphDrawing

/-!
# Subdividing selected occurrences in an ordered drawing

Selected arcs use the halves of their existing parametrizations.
The other arcs and all original vertices are retained.
-/

@[expose] public section

noncomputable section

open unitInterval

namespace SymPlGH.SelectedSubdivision

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing

variable {V E : Type} (chooseEdge : E → Prop) [DecidablePred chooseEdge]

/-- The selected edges, each carrying a new subdivision site. -/
abbrev Sites := {e // chooseEdge e}

/-- The original edge of an edge of the subdivided graph. -/
def original : E ⊕ Sites chooseEdge → E := Sum.elim id Subtype.val

/-- The graph with each selected edge subdivided at a new site. -/
def graph (G : MultiGraph V E) : MultiGraph (V ⊕ Sites chooseEdge) (E ⊕ Sites chooseEdge) where
  src
    | .inl e => .inl (G.src e)
    | .inr e => .inr e
  dst
    | .inl e => if h : chooseEdge e then .inr ⟨e,h⟩ else .inl (G.dst e)
    | .inr e => .inl (G.dst e.val)

/-- The reparametrisation of the drawn edges of the subdivision: half of each selected edge, and
    the whole of the others. -/
def parameter : E ⊕ Sites chooseEdge → C(I,I)
  | .inl e => if chooseEdge e then halfParameter false else ContinuousMap.id I
  | .inr _ => halfParameter true

/-- The subdivision parameter maps inside times to inside times. -/
theorem parameter_inside (e : E ⊕ Sites chooseEdge) (t : I) (inside : Inside t) :
    Inside (parameter chooseEdge e t) := by
  rcases e with e | e
  · by_cases h : chooseEdge e
    · simpa only [parameter,ite_eq_left h] using halfParameter_inside false inside
    · simpa only [parameter,ite_eq_right h,ContinuousMap.id_apply] using inside
  · exact halfParameter_inside true inside

theorem parameter_unique {e f : E ⊕ Sites chooseEdge} {s t : I}
    (hs : Inside s) (ht : Inside t) (same : original chooseEdge e = original chooseEdge f)
    (equal : parameter chooseEdge e s = parameter chooseEdge f t) : e = f ∧ s = t := by
  rcases e with e | ⟨e,he⟩ <;> rcases f with f | ⟨f,hf⟩
  · change e = f at same
    subst f
    refine ⟨rfl,?_⟩
    by_cases h : chooseEdge e
    · simp only [parameter,ite_eq_left h] at equal
      exact (halfParameter_injective hs ht equal).2
    · simpa only [parameter,ite_eq_right h,ContinuousMap.id_apply] using equal
  · change e = f at same
    subst e
    simp only [parameter,ite_eq_left hf] at equal
    exact Bool.false_ne_true ((halfParameter_injective hs ht equal).1) |>.elim
  · change e = f at same
    subst f
    simp only [parameter,ite_eq_left he] at equal
    cases (halfParameter_injective hs ht equal).1
  · change e = f at same
    subst f
    exact ⟨rfl,(halfParameter_injective hs ht equal).2⟩

theorem parameter_ne_midpoint (e : E ⊕ Sites chooseEdge) {t : I} (inside : Inside t)
    (marked : chooseEdge (original chooseEdge e)) : parameter chooseEdge e t ≠ PlaneDrawing.half := by
  rcases e with e | e
  · simpa only [parameter,ite_eq_left (show chooseEdge e from marked)] using
      halfParameter_ne_half false inside
  · exact halfParameter_ne_half true inside

variable {G : MultiGraph V E}

/-- The selected midpoints are new vertices on the exact original
arcs, so this drawing handles loops and parallel occurrences. -/
def drawing (D : PlaneDrawing G) : PlaneDrawing (graph chooseEdge G) where
  point := Sum.elim D.point (fun e => D.curve e.val PlaneDrawing.half)
  point_injective := by
    rintro (u | e) (v | f) same
    · exact congrArg Sum.inl (D.point_injective same)
    · exact (D.interior_avoids f.val PlaneDrawing.half half_inside u same.symm).elim
    · exact (D.interior_avoids e.val PlaneDrawing.half half_inside v same).elim
    · exact congrArg Sum.inr (Subtype.ext
        (D.interior_injective e.val f.val PlaneDrawing.half PlaneDrawing.half half_inside half_inside same).1)
  curve e := (D.curve (original chooseEdge e)).comp (parameter chooseEdge e)
  curve_zero := by
    rintro (e | e)
    · by_cases h : chooseEdge e
      · simp [parameter,original,graph,h,D.curve_zero]
      · simp [parameter,original,graph,h,D.curve_zero]
    · simp [parameter,original,graph]
  curve_one := by
    rintro (e | e)
    · by_cases h : chooseEdge e
      · simp [parameter,original,graph,h]
      · simp [parameter,original,graph,h,D.curve_one]
    · simp [parameter,original,graph,D.curve_one]
  interior_injective := by
    intro e f s t hs ht equal
    obtain ⟨same,arguments⟩ := D.interior_injective
      (original chooseEdge e) (original chooseEdge f)
      (parameter chooseEdge e s) (parameter chooseEdge f t)
      (parameter_inside chooseEdge e s hs) (parameter_inside chooseEdge f t ht) equal
    exact parameter_unique chooseEdge hs ht same arguments
  interior_avoids := by
    intro e t ht v equal
    rcases v with v | f
    · exact D.interior_avoids _ _ (parameter_inside chooseEdge e t ht) v equal
    · obtain ⟨same,argument⟩ := D.interior_injective
        (original chooseEdge e) f.val (parameter chooseEdge e t) PlaneDrawing.half
        (parameter_inside chooseEdge e t ht) half_inside equal
      exact parameter_ne_midpoint chooseEdge e ht (same.symm ▸ f.property) argument

/-- A partial subdivision preserves the same ordered outer
vertices in an upper-half-plane drawing. -/
def orderedDrawing {n : ℕ} {U : Type} {G : MultiGraph (Fin n ⊕ U) E}
    (D : OrderedBoundaryDrawing G) :
    OrderedBoundaryDrawing (reindexOrderedPorts (graph chooseEdge G)
      ((Function.Embedding.inl : Fin n ↪ Fin n ⊕ U).trans Function.Embedding.inl)) := by
  let draw := drawing chooseEdge D.drawing
  apply OrderedBoundaryDrawing.ofPorts draw
  · rintro ((i | v) | e)
    · simp only [draw,drawing,Sum.elim_inl,D.boundaryAxis]
      exact le_rfl
    · exact (D.privateVertices v).le
    · exact (D.privateCurves e.val PlaneDrawing.half half_inside).le
  · intro e t ht
    exact D.privateCurves _ _ (parameter_inside chooseEdge e t ht)
  · exact D.boundaryAxis
  · exact D.boundaryOrder

end SymPlGH.SelectedSubdivision
