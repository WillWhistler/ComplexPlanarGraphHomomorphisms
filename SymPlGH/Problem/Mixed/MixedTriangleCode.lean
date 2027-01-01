module

public import SymPlGH.Problem.Mixed.MixedTrianglePlanarExpansion
public import PlanarHom.FiniteLabelLookupMachines
public import PlanarHom.MixedPlanarCode

/-!
# Encoded planar instances with cyclic triangle tables

An instance has binary occurrences and ordered ternary occurrences.
The fixed ternary labels specify one binary label on each of the
three directed triangle sides. Planarity is a promise on the
incidence graph with one trivalent vertex per ternary occurrence.
-/

@[expose] public section

namespace SymPlGH.MixedTriangles

open PlanarHom.Complexity PlanarHom.MultiGraph

/-- A binary edge: two endpoints and a label. -/
abbrev EdgeWord := ℕ × (ℕ × ℕ)

/-- A triangle: three ports and a label. -/
abbrev TriangleWord := ℕ × (ℕ × (ℕ × ℕ))

/-- The last coordinate of a triangle word is its fixed label. -/
def trianglePortIndex (w : TriangleWord) : Fin 3 → ℕ := ![w.1,w.2.1,w.2.2.1]

/-- The label of a triangle. -/
def triangleLabel (w : TriangleWord) : ℕ := w.2.2.2

/-- A planar instance with binary edges and cyclic triangle tables. -/
structure Code where
  vertices : ℕ
  binary : List EdgeWord
  triangles : List TriangleWord

namespace Code

/-- The bit encoding of `EdgeWord`. -/
def edgeWordEncoding : PlanarHom.Complexity.BitEncoding EdgeWord :=
  BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)

/-- The bit encoding of `TriangleWord`. -/
def triangleWordEncoding : PlanarHom.Complexity.BitEncoding TriangleWord :=
  BitEncoding.nat.prod edgeWordEncoding

/-- The bit encoding of `Code`. -/
def encoding : PlanarHom.Complexity.BitEncoding Code :=
  (BitEncoding.unaryNat.prod (edgeWordEncoding.list.prod triangleWordEncoding.list)).retract
    (fun g => (g.vertices,g.binary,g.triangles))
    (fun p => ⟨p.1,p.2.1,p.2.2⟩) (by intro g; cases g; rfl)

/-- Every endpoint is a vertex and every label is in range. -/
def Valid (b t : ℕ) (g : Code) : Prop :=
  (∀ e ∈ g.binary, e.1 < g.vertices ∧ e.2.1 < g.vertices ∧ e.2.2 < b) ∧
  (∀ w ∈ g.triangles, (∀ i, trianglePortIndex w i < g.vertices) ∧ triangleLabel w < t)

variable {b t : ℕ}

/-- The source of an edge. -/
def src (g : Code) (h : g.Valid b t) (e : Fin g.binary.length) : Fin g.vertices :=
  ⟨g.binary[e.val].1, (h.1 _ (List.getElem_mem e.isLt)).1⟩

/-- The target of an edge. -/
def dst (g : Code) (h : g.Valid b t) (e : Fin g.binary.length) : Fin g.vertices :=
  ⟨g.binary[e.val].2.1, (h.1 _ (List.getElem_mem e.isLt)).2.1⟩

/-- The ports of a triangle. -/
def ports (g : Code) (h : g.Valid b t) (w : Fin g.triangles.length) (i : Fin 3) :
    Fin g.vertices :=
  ⟨trianglePortIndex g.triangles[w.val] i,(h.2 _ (List.getElem_mem w.isLt)).1 i⟩

/-- The code is valid and its incidence graph is plane. -/
def PlanarValid (b t : ℕ) (g : Code) : Prop :=
  ∃ h : g.Valid b t, (incidenceGraph (g.src h) (g.dst h) (g.ports h)).Planar

/-- The edge labels of side `i` of every triangle label. -/
def sideTable (labels : Fin t → Fin 3 → Fin b) (i : Fin 3) : List (ℕ × ℕ) :=
  List.ofFn (fun j : Fin t => (j.val,(labels j i).val))

private theorem lookup_eq_of_mem
    (table : List (ℕ × ℕ)) (k v : ℕ) (member : (k,v) ∈ table)
    (unique : ∀ p ∈ table, p.1 = k → p.2 = v) :
    PlanarHom.FiniteLabelLookupMachines.lookup table k = v := by
  induction table with
  | nil => simp at member
  | cons p ps ih =>
    by_cases hp : k = p.1
    · simpa only [PlanarHom.FiniteLabelLookupMachines.lookup, ite_eq_left hp] using
        unique p (List.mem_cons_self) hp.symm
    · rw [PlanarHom.FiniteLabelLookupMachines.lookup, ite_eq_right hp]
      apply ih
      · rcases List.mem_cons.mp member with eq | hm
        · exact False.elim (hp (congrArg Prod.fst eq))
        · exact hm
      · intro pair hp head
        exact unique pair (List.mem_cons_of_mem _ hp) head

/-- Looking up position `j` in the `i`-th side table returns the `i`-th side label of triangle `j`. -/
theorem lookup_sideTable (labels : Fin t → Fin 3 → Fin b) (i : Fin 3) (j : Fin t) :
    PlanarHom.FiniteLabelLookupMachines.lookup (sideTable labels i) j.val = (labels j i).val := by
  apply lookup_eq_of_mem
  · exact List.mem_ofFn.mpr ⟨j,rfl⟩
  · intro p hp key
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
    have eq : k = j := Fin.ext key
    subst k
    rfl

/-- The binary edge replacing side `i` of a triangle. -/
def expandedSide (labels : Fin t → Fin 3 → Fin b) (term : TriangleWord) (i : Fin 3) : EdgeWord :=
  (trianglePortIndex term i, trianglePortIndex term (finRotate 3 i),
    PlanarHom.FiniteLabelLookupMachines.lookup (sideTable labels i) (triangleLabel term))

/-- The three binary edges replacing a triangle. -/
def expandedWord (labels : Fin t → Fin 3 → Fin b) (term : TriangleWord) : List EdgeWord :=
  List.ofFn (expandedSide labels term)

/-- Keep all declared vertices and print the three sides of every
ternary occurrence, in their directed cyclic order. -/
def expand (labels : Fin t → Fin 3 → Fin b) (g : Code) : MixedCode :=
  ⟨g.vertices,g.binary ++ g.triangles.flatMap (expandedWord labels),[]⟩

private theorem ofFn_numberedProduct {m n : ℕ} {S : Type}
    (f : Fin m × Fin n → S) :
    List.ofFn (fun i : Fin (m*n) => f (finProdFinEquiv.symm i)) =
      (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => f (i,j)))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  apply List.ofFn_inj.mpr
  funext j
  congr 1
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change i.val * n + j.val = j.val + n * i.val
  ac_rfl

private def indexedEdge (labels : Fin t → Fin 3 → Fin b) (g : Code)
    (i : IncidenceEdge (Fin g.binary.length) (Fin g.triangles.length)) : EdgeWord :=
  match i with
  | .inl e => g.binary[e.val]
  | .inr (term,side) => expandedSide labels g.triangles[term.val] side

private def numberEdges (g : Code) :
    IncidenceEdge (Fin g.binary.length) (Fin g.triangles.length) ≃
      Fin (g.binary.length + g.triangles.length * 3) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private theorem expand_edgeList (labels : Fin t → Fin 3 → Fin b) (g : Code) :
    (g.expand labels).edges =
      List.ofFn (fun i => indexedEdge labels g ((numberEdges g).symm i)) := by
  have split : (fun i => indexedEdge labels g ((numberEdges g).symm i)) =
      Fin.append (fun e : Fin g.binary.length => g.binary[e.val])
        (fun i : Fin (g.triangles.length * 3) =>
          expandedSide labels g.triangles[(finProdFinEquiv.symm i).1.val] (finProdFinEquiv.symm i).2) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [numberEdges,indexedEdge,Fin.append_left]
    · simp [numberEdges,indexedEdge,Fin.append_right]
  rw [split,List.ofFn_fin_append,List.ofFn_getElem]
  rw [ofFn_numberedProduct (fun pair : Fin g.triangles.length × Fin 3 =>
    expandedSide labels g.triangles[pair.1.val] pair.2)]
  change g.binary ++ (g.triangles.map (expandedWord labels)).flatten = _
  congr 1
  apply congrArg List.flatten
  change g.triangles.map (expandedWord labels) =
    List.ofFn (fun i : Fin g.triangles.length => expandedWord labels g.triangles[i.val])
  conv_lhs => rw [← List.ofFn_getElem (xs := g.triangles),List.map_ofFn]
  rfl

private theorem expand_edgeCount (labels : Fin t → Fin 3 → Fin b) (g : Code) :
    (g.expand labels).edges.length = g.binary.length + g.triangles.length * 3 :=
  (congrArg List.length (expand_edgeList labels g)).trans List.length_ofFn

private def expansionEdgeNumber (labels : Fin t → Fin 3 → Fin b) (g : Code) :
    IncidenceEdge (Fin g.binary.length) (Fin g.triangles.length) ≃
      Fin (g.expand labels).edges.length :=
  (numberEdges g).trans (finCongr (expand_edgeCount labels g).symm)

private theorem expand_get (labels : Fin t → Fin 3 → Fin b) (g : Code)
    (e : IncidenceEdge (Fin g.binary.length) (Fin g.triangles.length)) :
    (g.expand labels).edges[(expansionEdgeNumber labels g e).val] = indexedEdge labels g e := by
  have read := congrArg (fun xs => xs[(numberEdges g e).val]?) (expand_edgeList labels g)
  have lt : (numberEdges g e).val < (g.expand labels).edges.length :=
    (expansionEdgeNumber labels g e).isLt
  rw [List.getElem?_eq_getElem lt,List.getElem?_ofFn,dite_eq_left (numberEdges g e).isLt,
    Equiv.symm_apply_apply] at read
  exact Option.some.inj read

end Code

end SymPlGH.MixedTriangles
