module

public import PlanarHom.FixedGadgetNetworkCompiler

/-!
# Occurrence numbers in the single-template compiler

Each gate receives one consecutive block of private vertices. Its
edge word is printed in the original template order. The base
vertices, edges and incidence numbers are unchanged.
-/

@[expose] public section

namespace PlanarHom.FixedGadgetNetwork

open PlanarHom.Complexity

private theorem selected_template (T : Template) (a : Gate) (h : a.1 = 0) :
    gateTemplate [T] a = T := by simp [gateTemplate,h]

/-- The private block for each occurrence has the same fixed width. -/
theorem compile_singleton_vertices (T : Template) (w : Network)
    (only : ∀ a ∈ w.gates, a.1 = 0) :
    (compile [T] w).vertices = w.base.vertices + w.gates.length * T.privateCount := by
  cases w with
  | mk base gates =>
    rw [compile_vertices]
    have all : (gates.map (fun a => (gateTemplate [T] a).privateCount)) =
        gates.map (Function.const Gate T.privateCount) :=
      List.map_congr_left (fun a mem => congrArg Template.privateCount (selected_template T a (only a mem)))
    rw [all,List.map_const,List.sum_replicate,nsmul_eq_mul]
    rfl

private def occurrenceEdges (T : Template) (vertices : ℕ) (gates : List Gate)
    (i : Fin gates.length) : List (ℕ × ℕ × ℕ) :=
  T.edges.map (remapEdge T (vertices + i.val * T.privateCount) (gates[i.val]).2)

private theorem compile_singleton_append_edges (T : Template) (w : Network)
    (only : ∀ a ∈ w.gates, a.1 = 0) :
    (compile [T] w).edges = w.base.edges ++
      (List.ofFn (occurrenceEdges T w.base.vertices w.gates)).flatten := by
  obtain ⟨base,gates⟩ := w
  induction gates generalizing base with
  | nil => simp [compile]
  | cons a tail ih =>
    let next := attachTemplate T base a.2
    have zero : a.1 = 0 := only a List.mem_cons_self
    have step : compileStep [T] base a = next := by
      unfold compileStep
      rw [selected_template T a zero]
    change (compile [T] ⟨compileStep [T] base a,tail⟩).edges =
      base.edges ++ (List.ofFn (occurrenceEdges T base.vertices (a :: tail))).flatten
    rw [step,ih next (fun g m => only g (List.mem_cons_of_mem _ m)),List.ofFn_succ,List.flatten_cons]
    have first : occurrenceEdges T base.vertices (a :: tail) 0 =
        T.edges.map (remapEdge T base.vertices a.2) := by simp [occurrenceEdges]
    have rest (j : Fin tail.length) : occurrenceEdges T base.vertices (a :: tail) j.succ =
        occurrenceEdges T next.vertices tail j := by
      unfold occurrenceEdges
      simp only [Fin.val_succ,List.getElem_cons_succ,Nat.add_mul]
      have offset : base.vertices + (j.val * T.privateCount + 1 * T.privateCount) =
          next.vertices + j.val * T.privateCount := by
        simp only [next,attachTemplate,one_mul]
        ac_rfl
      rw [offset]
    simp_rw [rest]
    rw [first, ← List.append_assoc]
    rfl

/-- A template occurrence followed by its local edge number specifies one
entry in the appended edge word. -/
def occurrenceEdgeWord (T : Template) (w : Network)
    (i : Fin w.gates.length × Fin T.edges.length) : ℕ × ℕ × ℕ :=
  remapEdge T (w.base.vertices + i.1.val * T.privateCount) (w.gates[i.1.val]).2 T.edges[i.2.val]

/-- Read exact old and inserted edge occurrences in compiler order. -/
def compileEdgeWord (T : Template) (w : Network) :
    Fin w.base.edges.length ⊕ (Fin w.gates.length × Fin T.edges.length) → ℕ × ℕ × ℕ
  | .inl e => w.base.edges[e.val]
  | .inr i => occurrenceEdgeWord T w i

def orderedEdgeNumber (T : Template) (w : Network) :
    (Fin w.base.edges.length ⊕ (Fin w.gates.length × Fin T.edges.length)) ≃
      Fin (w.base.edges.length + w.gates.length * T.edges.length) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

theorem compile_singleton_ofFn_edges (T : Template) (w : Network)
    (only : ∀ a ∈ w.gates, a.1 = 0) :
    (compile [T] w).edges = List.ofFn (compileEdgeWord T w ∘ (orderedEdgeNumber T w).symm) := by
  have split : compileEdgeWord T w ∘ (orderedEdgeNumber T w).symm =
      Fin.append (fun i : Fin w.base.edges.length => w.base.edges[i.val])
        (occurrenceEdgeWord T w ∘ finProdFinEquiv.symm) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [orderedEdgeNumber,compileEdgeWord,Fin.append_left]
    · simp [orderedEdgeNumber,compileEdgeWord,Fin.append_right]
  rw [split,List.ofFn_fin_append,List.ofFn_getElem,List.ofFn_mul,
    compile_singleton_append_edges T w only]
  apply congrArg (fun xs => w.base.edges ++ xs)
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext g
  unfold occurrenceEdges
  have enumerate : T.edges.map (remapEdge T (w.base.vertices + g.val * T.privateCount)
      (w.gates[g.val]).2) =
      List.ofFn (fun i : Fin T.edges.length => occurrenceEdgeWord T w (g,i)) := by
    let read := remapEdge T (w.base.vertices + g.val * T.privateCount) (w.gates[g.val]).2
    calc
      _ = (List.ofFn (fun i : Fin T.edges.length => T.edges[i.val])).map read :=
        congrArg (List.map read) List.ofFn_getElem.symm
      _ = _ := List.map_ofFn
  rw [enumerate]
  apply List.ofFn_inj.mpr
  funext e
  simp only [Function.comp_apply]
  have pos : finProdFinEquiv.symm ⟨g.val * T.edges.length + e.val,by
      have bound := (finProdFinEquiv (g,e)).isLt
      change e.val + T.edges.length * g.val < w.gates.length * T.edges.length at bound
      simpa only [Nat.mul_comm g.val T.edges.length,Nat.add_comm e.val] using bound⟩ = (g,e) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change g.val * T.edges.length + e.val = e.val + T.edges.length * g.val
    ac_rfl
  rw [pos]

/-- This is a bijection on actual edge occurrences, even when edge words
coincide because one original variable occurs more than once. -/
def compileEdgeNumber (T : Template) (w : Network) (only : ∀ a ∈ w.gates, a.1 = 0) :
    Fin w.base.edges.length ⊕ (Fin w.gates.length × Fin T.edges.length) ≃
      Fin (compile [T] w).edges.length :=
  (orderedEdgeNumber T w).trans (finCongr
    (((congrArg List.length (compile_singleton_ofFn_edges T w only)).trans List.length_ofFn).symm))

theorem compileEdgeNumber_word (T : Template) (w : Network) (only : ∀ a ∈ w.gates, a.1 = 0)
    (i : Fin w.base.edges.length ⊕ (Fin w.gates.length × Fin T.edges.length)) :
    (compile [T] w).edges[(compileEdgeNumber T w only i).val] = compileEdgeWord T w i := by
  have read := congrArg (fun xs => xs[(orderedEdgeNumber T w i).val]?)
    (compile_singleton_ofFn_edges T w only)
  have lt : (orderedEdgeNumber T w i).val < (compile [T] w).edges.length :=
    (compileEdgeNumber T w only i).isLt
  rw [List.getElem?_eq_getElem lt,List.getElem?_ofFn,dite_eq_left (orderedEdgeNumber T w i).isLt,
    Function.comp_apply,Equiv.symm_apply_apply] at read
  exact Option.some.inj read

end PlanarHom.FixedGadgetNetwork
