module

public import PlanarHom.FixedGadgetNetworkCode
public import PlanarHom.EdgeGadgetTemplateGeometry
public import SymPlGH.Problem.FlattenBlocks

/-!
# Occurrence numbers in the compiler with a list of templates

Each gate receives one consecutive block of private vertices, of the width of
its own template. Its edge word is printed in the template order. The base
vertices and edges are unchanged.
-/

@[expose] public section

namespace SymPlGH.OrderedGateFamily

open PlanarHom.FixedGadgetNetwork PlanarHom.Complexity SymPlGH.FlattenBlocks
open scoped BigOperators

variable (ts : List Template)

/-- The private block width of every gate of a gate list. -/
def privateWidth (gates : List Gate) (g : Fin gates.length) : ℕ :=
  (gateTemplate ts gates[g]).privateCount

/-- The printed edge word of every gate, for a base with `vertices` vertices. -/
def gateEdges (vertices : ℕ) (gates : List Gate) (g : Fin gates.length) : List (ℕ × ℕ × ℕ) :=
  (gateTemplate ts gates[g]).edges.map
    (remapEdge (gateTemplate ts gates[g]) (vertices + offset (privateWidth ts gates) g) gates[g].2)

/-- The compiled graph has the base vertices plus the private widths of the gates. -/
theorem compile_vertices_eq (base : MixedCode) (gates : List Gate) :
    (compile ts ⟨base, gates⟩).vertices = base.vertices + ∑ g, privateWidth ts gates g := by
  rw [compile_vertices]
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [privateWidth]

/-- The edges of the compiled code are the base edges followed by the edges of each gate in order. -/
theorem compile_edges_eq (base : MixedCode) (gates : List Gate) :
    (compile ts ⟨base, gates⟩).edges = base.edges ++ (List.ofFn (gateEdges ts base.vertices gates)).flatten := by
  induction gates generalizing base with
  | nil => simp [compile]
  | cons a tail ih =>
    change (compile ts ⟨compileStep ts base a, tail⟩).edges = _
    rw [ih, List.ofFn_succ, List.flatten_cons, ← List.append_assoc]
    have first : gateEdges ts base.vertices (a :: tail) 0 =
        (gateTemplate ts a).edges.map (remapEdge (gateTemplate ts a) base.vertices a.2) := by
      simp [gateEdges, offset]
    have rest (j : Fin tail.length) : gateEdges ts base.vertices (a :: tail) j.succ =
        gateEdges ts (compileStep ts base a).vertices tail j := by
      unfold gateEdges
      have off := offset_succ (privateWidth ts (a :: tail)) j
      have widths : (fun i : Fin tail.length => privateWidth ts (a :: tail) i.succ) =
          privateWidth ts tail := by
        funext i; rfl
      rw [widths] at off
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] at off ⊢
      rw [off]
      have zero : privateWidth ts (a :: tail) 0 = (gateTemplate ts a).privateCount := rfl
      rw [zero]
      simp only [compileStep, attachTemplate, Nat.add_assoc]
    simp_rw [rest]
    rw [first]
    rfl

/-- The vertex numbering of the compiled code: base vertices first, then the
private block of every gate. -/
noncomputable def vertexNumber (base : MixedCode) (gates : List Gate) :
    (Fin base.vertices ⊕ Σ g : Fin gates.length, Fin (privateWidth ts gates g)) ≃
      Fin (compile ts ⟨base, gates⟩).vertices :=
  (((Equiv.refl _).sumCongr (blockEquiv (privateWidth ts gates))).trans finSumFinEquiv).trans
    (finCongr (compile_vertices_eq ts base gates).symm)

/-- Base vertices keep their numbers. -/
@[simp] theorem vertexNumber_base (base : MixedCode) (gates : List Gate) (v : Fin base.vertices) :
    (vertexNumber ts base gates (.inl v)).val = v.val := rfl

/-- Private vertex `p` of gate `g` is numbered after the base vertices and the private vertices of
    the earlier gates. -/
@[simp] theorem vertexNumber_gate (base : MixedCode) (gates : List Gate) (g : Fin gates.length)
    (p : Fin (privateWidth ts gates g)) :
    (vertexNumber ts base gates (.inr ⟨g, p⟩)).val =
      base.vertices + offset (privateWidth ts gates) g + p.val := by
  simp [vertexNumber, Nat.add_assoc]

/-- The compiled graph has the base edges plus the edges of the gates. -/
theorem length_compile_edges (base : MixedCode) (gates : List Gate) :
    (compile ts ⟨base, gates⟩).edges.length =
      base.edges.length + ∑ g, (gateEdges ts base.vertices gates g).length := by
  rw [compile_edges_eq, List.length_append, length_flatten_ofFn]

/-- The edge numbering of the compiled code: base edges first, then the edge
word of every gate. -/
noncomputable def edgeNumber (base : MixedCode) (gates : List Gate) :
    (Fin base.edges.length ⊕ Σ g : Fin gates.length, Fin (gateEdges ts base.vertices gates g).length) ≃
      Fin (compile ts ⟨base, gates⟩).edges.length :=
  (((Equiv.refl _).sumCongr (blockEquiv _)).trans finSumFinEquiv).trans
    (finCongr (length_compile_edges ts base gates).symm)

/-- The compiled code keeps each base edge at its edge number. -/
theorem edgeNumber_base (base : MixedCode) (gates : List Gate) (e : Fin base.edges.length) :
    (compile ts ⟨base, gates⟩).edges[(edgeNumber ts base gates (.inl e)).val] = base.edges[e.val] := by
  have h : (edgeNumber ts base gates (.inl e)).val = e.val := rfl
  simp only [h]
  rw [List.getElem_of_eq (compile_edges_eq ts base gates), List.getElem_append_left]

set_option backward.proofsInPublic true in
/-- The compiled code has the `j`-th edge of gate `g` at its edge number. -/
theorem edgeNumber_gate (base : MixedCode) (gates : List Gate) (g : Fin gates.length)
    (j : Fin (gateEdges ts base.vertices gates g).length) :
    (compile ts ⟨base, gates⟩).edges[(edgeNumber ts base gates (.inr ⟨g, j⟩)).val] =
      (gateEdges ts base.vertices gates g)[j.val] := by
  have h : (edgeNumber ts base gates (.inr ⟨g, j⟩)).val =
      base.edges.length + (offset (fun i => (gateEdges ts base.vertices gates i).length) g + j.val) := by
    simp [edgeNumber]
  have read := congrArg (fun xs => xs[(edgeNumber ts base gates (.inr ⟨g, j⟩)).val]?)
    (compile_edges_eq ts base gates)

  rw [h, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    getElem?_flatten_ofFn _ g _ j.isLt, ← h, List.getElem?_eq_getElem,
    List.getElem?_eq_getElem j.isLt] at read
  · exact Option.some.inj read
  · exact (edgeNumber ts base gates (.inr ⟨g, j⟩)).isLt

end SymPlGH.OrderedGateFamily
