module

public import SymPlGH.Problem.Numbered.NumberedOccurrencePath

/-!
# Number a path through literal edge midpoints

The endpoints of the old links occupy the even positions. Each
odd position is the actual shared endpoint of two directed arcs.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.NumberedOccurrencePath

open Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {n : ℕ}

def SplitOccurrencePath.splitVertex (vertex : Fin (n+1) → V) (midpoint : Fin n → V) (i : Fin (2*n+1)) : V :=
  if even : i.val % 2 = 0 then
    vertex ⟨i.val / 2,by have := i.isLt; omega⟩
  else
    midpoint ⟨i.val / 2,by have := i.isLt; omega⟩
open SplitOccurrencePath

def SplitOccurrencePath.splitStep (first second : Fin n → Dart E) (i : Fin (2*n)) : Dart E :=
  if i.val % 2 = 0 then first ⟨i.val / 2,by have := i.isLt; omega⟩
  else second ⟨i.val / 2,by have := i.isLt; omega⟩

/-- A path of subdivided links uses both literal arcs of each link
and retains the midpoint as its own vertex. -/
def ofSplitEdges
    (vertex : Fin (n+1) → V) (midpoint : Fin n → V) (first second : Fin n → Dart E)
    (vertexInjective : Function.Injective vertex) (midpointInjective : Function.Injective midpoint)
    (separate : ∀ i j, vertex i ≠ midpoint j)
    (endsFirst : ∀ i, G.dartPair (first i) = (vertex i.castSucc,midpoint i))
    (endsSecond : ∀ i, G.dartPair (second i) = (midpoint i,vertex i.succ)) :
    NumberedOccurrencePath G (2*n) where
  vertex := splitVertex vertex midpoint
  step := splitStep first second
  simple := by
    intro i j same
    by_cases firstEven : i.val % 2 = 0 <;> by_cases secondEven : j.val % 2 = 0
    · simp only [splitVertex, dite_eq_left firstEven, dite_eq_left secondEven] at same
      have reads := congrArg Fin.val (vertexInjective same)
      change i.val/2 = j.val/2 at reads
      exact Fin.ext (by omega)
    · simp only [splitVertex, dite_eq_left firstEven, dite_eq_right secondEven] at same
      exact (separate _ _ same).elim
    · simp only [splitVertex, dite_eq_right firstEven, dite_eq_left secondEven] at same
      exact (separate _ _ same.symm).elim
    · simp only [splitVertex, dite_eq_right firstEven, dite_eq_right secondEven] at same
      have reads := congrArg Fin.val (midpointInjective same)
      change i.val/2 = j.val/2 at reads
      exact Fin.ext (by omega)
  endpoints := by
    intro i
    let link : Fin n := ⟨i.val/2,by have := i.isLt; omega⟩
    by_cases even : i.val % 2 = 0
    · have left : i.castSucc.val % 2 = 0 := even
      have right : i.succ.val % 2 ≠ 0 := by change (i.val+1)%2 ≠ 0; omega
      simp only [splitStep,ite_eq_left even,splitVertex,dite_eq_left left,dite_eq_right right]
      rw [endsFirst link]
      congr 1
      congr 1
      exact Fin.ext (by change i.val/2 = (i.val+1)/2; omega)
    · have left : i.castSucc.val % 2 ≠ 0 := even
      have right : i.succ.val % 2 = 0 := by change (i.val+1)%2 = 0; omega
      simp only [splitStep,ite_eq_right even,splitVertex,dite_eq_right left,dite_eq_left right]
      rw [endsSecond link]
      congr 1
      congr 1
      exact Fin.ext (by change i.val/2+1 = (i.val+1)/2; omega)

section

variable (vertex : Fin (n+1) → V) (midpoint : Fin n → V) (first second : Fin n → Dart E)
variable (vertexInjective : Function.Injective vertex) (midpointInjective : Function.Injective midpoint)
variable (separate : ∀ i j, vertex i ≠ midpoint j)
variable (endsFirst : ∀ i, G.dartPair (first i) = (vertex i.castSucc,midpoint i))
variable (endsSecond : ∀ i, G.dartPair (second i) = (midpoint i,vertex i.succ))

abbrev SplitOccurrencePath.path :=
  ofSplitEdges vertex midpoint first second vertexInjective midpointInjective separate endsFirst endsSecond

/-- The even vertices of the split path are the original vertices. -/
theorem ofSplitEdges_vertex_even (i : Fin (n+1)) :
    (path vertex midpoint first second vertexInjective midpointInjective separate endsFirst endsSecond).vertex
      ⟨2*i.val,by have := i.isLt; omega⟩ = vertex i := by
  change splitVertex vertex midpoint ⟨2*i.val,by have := i.isLt; omega⟩ = vertex i
  rw [splitVertex,dite_eq_left (by change 2*i.val%2=0; omega)]
  congr 1
  exact Fin.ext (by change 2*i.val/2=i.val; omega)

/-- The odd vertices of the split path are the midpoints. -/
theorem ofSplitEdges_vertex_odd (i : Fin n) :
    (path vertex midpoint first second vertexInjective midpointInjective separate endsFirst endsSecond).vertex
      ⟨2*i.val+1,by have := i.isLt; omega⟩ = midpoint i := by
  change splitVertex vertex midpoint ⟨2*i.val+1,by have := i.isLt; omega⟩ = midpoint i
  rw [splitVertex,dite_eq_right (by change (2*i.val+1)%2≠0; omega)]
  congr 1
  exact Fin.ext (by change (2*i.val+1)/2=i.val; omega)

/-- Each numbered dart comes from one of its displayed two
successive directed arcs. -/
theorem ofSplitEdges_step_mem (used : Set E)
    (firstUsed : ∀ i, (first i).1 ∈ used) (secondUsed : ∀ i, (second i).1 ∈ used)
    (i : Fin (2*n)) :
    ((path vertex midpoint first second vertexInjective midpointInjective separate endsFirst endsSecond).step i).1 ∈ used := by
  change (splitStep first second i).1 ∈ used
  unfold splitStep
  split
  · exact firstUsed _
  · exact secondUsed _

end

end PlanarHom.MultiGraph.NumberedOccurrencePath
