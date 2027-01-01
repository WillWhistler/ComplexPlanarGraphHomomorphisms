module

public import SymPlGH.Paper.Section15LegsClosedBridge

/-!
# The record of the diagram of an instance

The record of the diagram of an instance is read off the record of the instance: the numbers of
its vertices and of its edges, its weights row after row, two wires for every edge and one wire
for every weight.

* `ofFn_finSigmaFinEquiv`: the list of a function on the places of rows, in the order of
  `finSigmaFinEquiv`, is the concatenation of the rows;
* `closedDiagramRecord`: the record of the diagram of an instance, as a function of the record of
  the instance;
* `CyclicTaggedInput.closedDiagram_record`: it is the record of the diagram of the instance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH PlanarCounting.Statement
open scoped BigOperators

/-! ### Concatenated rows -/

theorem getElem_flatten_take {β : Type*} : ∀ (Ls : List (List β)) (v : ℕ) (hv : v < Ls.length) (k : ℕ)
    (hk : k < Ls[v].length) (h : ((Ls.take v).map List.length).sum + k < Ls.flatten.length),
    Ls.flatten[((Ls.take v).map List.length).sum + k] = Ls[v][k]
  | [], _, hv, _, _, _ => absurd hv (by simp)
  | L :: Ls, 0, _, k, hk, h => by
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons]
    rw [List.getElem_append_left (by simpa using hk)]
    rfl
  | L :: Ls, v + 1, hv, k, hk, h => by
    have hv' : v < Ls.length := by simpa using hv
    have hk' : k < Ls[v].length := by simpa using hk
    have rest := getElem_flatten_take Ls v hv' k hk' (by
      have : ((Ls.take v).map List.length).sum + k < (Ls.map List.length).sum := by
        have h2 := h
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
          List.length_append, List.length_flatten] at h2
        omega
      simpa [List.length_flatten] using this)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons]
    rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_cons_succ]
    rw [← rest]
    congr 1
    omega

theorem sum_take_ofFn_castLE {m : ℕ} (n : Fin m → ℕ) : ∀ (v : ℕ) (hv : v ≤ m),
    ((List.ofFn n).take v).sum = ∑ i : Fin v, n (Fin.castLE hv i)
  | 0, _ => by simp
  | v + 1, hv => by
    have hlt : v < (List.ofFn n).length := by simp; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.sum_append,
      sum_take_ofFn_castLE n v (by omega), Fin.sum_univ_castSucc, List.sum_singleton, List.getElem_ofFn]
    rfl

/-- The list of a function on the places of rows, in the order of `finSigmaFinEquiv`, is the
concatenation of its rows. -/
theorem ofFn_finSigmaFinEquiv {β : Type*} {m : ℕ} (n : Fin m → ℕ) (f : (Σ i : Fin m, Fin (n i)) → β) :
    List.ofFn (fun j => f (finSigmaFinEquiv.symm j)) =
      (List.ofFn fun i => List.ofFn fun k => f ⟨i, k⟩).flatten := by
  apply List.ext_getElem
  · simp [List.length_flatten, List.sum_ofFn]
  · intro j h1 h2
    rw [List.getElem_ofFn]
    have hlen : (List.ofFn fun i => List.ofFn fun k => f ⟨i, k⟩).map List.length = List.ofFn n := by
      simp [List.map_ofFn, Function.comp_def]
    have hq := finSigmaFinEquiv_apply (finSigmaFinEquiv.symm (⟨j, by simpa using h1⟩ : Fin (∑ i, n i)))
    rw [Equiv.apply_symm_apply] at hq
    generalize hp : finSigmaFinEquiv.symm (⟨j, by simpa using h1⟩ : Fin (∑ i, n i)) = p at hq ⊢
    have hj : j = ∑ i : Fin p.1, n (Fin.castLE p.1.isLt.le i) + p.2 := hq
    have hs : (((List.ofFn fun i => List.ofFn fun k => f ⟨i, k⟩).take p.1).map List.length).sum =
        ∑ i : Fin p.1, n (Fin.castLE p.1.isLt.le i) := by
      rw [List.map_take, hlen]
      exact sum_take_ofFn_castLE n p.1 p.1.isLt.le
    have key := getElem_flatten_take (List.ofFn fun i => List.ofFn fun k => f ⟨i, k⟩) p.1 (by simp)
      p.2 (by simp) (by rw [hs, ← hj]; exact h2)
    simp only [List.getElem_ofFn] at key
    have e : (List.ofFn fun i => List.ofFn fun k => f ⟨i, k⟩).flatten[j] =
        (List.ofFn fun i => List.ofFn fun k => f ⟨i, k⟩).flatten[
          (((List.ofFn fun i => List.ofFn fun k => f ⟨i, k⟩).take p.1).map List.length).sum + p.2]'(by
            rw [hs, ← hj]; exact h2) := by
      congr 1
      rw [hs, ← hj]
    rw [e, key]

/-- A list mapped with its indices, as a list of a function. -/
theorem closedMapIdx_ofFn {α β : Type*} {m : ℕ} (g : Fin m → α) (h : ℕ → α → β) :
    (List.ofFn g).mapIdx h = List.ofFn fun i => h i.val (g i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-! ### The record of the diagram of an instance -/

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {T : ℕ}

/-- The weights of rows with the numbers of their rows, row after row. -/
def rowPlaces {α : Type} (rows : List (List α)) : List (ℕ × α) :=
  (rows.mapIdx fun v row => row.map fun x => (v, x)).flatten

/-- The wires at the weights of rows: from the copying tensor of the row to the weight. -/
def weightWires {A : Type} (rows : List (List (A × Fin T))) : List (LegWireRecord T) :=
  (rowPlaces rows).mapIdx fun j p => (p.2.2, ((0, p.1), (2, j)))

/-- **The record of the diagram of an instance**, from the record of the instance: the numbers of
vertices and of edges, the weights row after row, and for the left side the wire from the left end
of every edge to it and from every left vertex to each of its weights, for the right side the wire
from every edge to its right end and from every right vertex to each of its weights. -/
def closedDiagramRecord (positive : 0 < T) (g : GraphCode)
    (left : List (List (Fin P.leftFields.length × Fin T)))
    (right : List (List (Fin P.rightFields.length × Fin T))) : LegDiagramRecord P T :=
  ((g.leftVertices, (g.rightVertices, g.edges.length)), ((left.flatten, right.flatten),
    (g.edges.mapIdx (fun k e => (negOneTag positive, ((0, e.1), (1, k)))) ++ weightWires left,
      g.edges.mapIdx (fun k e => (oneTag positive, ((1, k), (0, e.2)))) ++ weightWires right)))

theorem ofFn_rows_flatten {α : Type} {m : ℕ} (rows : Fin m → List α) :
    List.ofFn (fun j : Fin (∑ v, (rows v).length) => (rows (finSigmaFinEquiv.symm j).1).get (finSigmaFinEquiv.symm j).2) =
      (List.ofFn rows).flatten := by
  rw [ofFn_finSigmaFinEquiv (fun v => (rows v).length) (fun p => (rows p.1).get p.2)]
  congr 1
  congr 1
  funext v
  exact List.ofFn_get (rows v)

theorem ofFn_rows_places {α : Type} {m : ℕ} (rows : Fin m → List α) :
    List.ofFn (fun j : Fin (∑ v, (rows v).length) =>
      (((finSigmaFinEquiv.symm j).1 : ℕ), (rows (finSigmaFinEquiv.symm j).1).get (finSigmaFinEquiv.symm j).2)) =
      rowPlaces (List.ofFn rows) := by
  rw [ofFn_finSigmaFinEquiv (fun v => (rows v).length) (fun p => ((p.1 : ℕ), (rows p.1).get p.2)),
    rowPlaces, closedMapIdx_ofFn]
  congr 1
  congr 1
  funext v
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem finSumFinEquiv_symm_castLE {a b : ℕ} (i : Fin a) (h : a ≤ a + b) :
    finSumFinEquiv.symm (Fin.castLE h i : Fin (a + b)) = Sum.inl i := by
  rw [show (Fin.castLE h i : Fin (a + b)) = Fin.castAdd b i from rfl]
  simp

theorem finSumFinEquiv_symm_natAdd' {a b : ℕ} (i : Fin b) :
    finSumFinEquiv.symm (Fin.natAdd a i : Fin (a + b)) = Sum.inr i := by
  simp

namespace CyclicTaggedInput

/-- **The record of the diagram of an instance** is read off the record of the instance. -/
theorem closedDiagram_record (positive : 0 < T) (I : CyclicTaggedInput R T) :
    (I.closedDiagram positive).record =
      closedDiagramRecord positive I.graph.val (List.ofFn I.left) (List.ofFn I.right) := by
  simp only [ClosedLegDiagram.record, closedDiagramRecord, CyclicTaggedInput.closedDiagram,
    CyclicBoundaryGadget.legShape]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;> dsimp only
  · exact ofFn_rows_flatten I.left
  · exact ofFn_rows_flatten I.right
  · rw [List.ofFn_add]
    congr 1
    · rw [List.mapIdx_eq_ofFn]
      congr 1
      funext k
      erw [finSumFinEquiv_symm_castLE]
      simp [CyclicBoundaryGadget.leftLegWire, LegWire.leftRecord, LeftLegNode.record,
        GraphCode.leftEnd, toClosedGadget]
    · rw [weightWires, ← ofFn_rows_places I.left, closedMapIdx_ofFn]
      congr 1
      funext j
      erw [finSumFinEquiv_symm_natAdd']
      simp [CyclicBoundaryGadget.leftLegWire, LegWire.leftRecord, LeftLegNode.record,
        CyclicBoundaryGadget.leftMark, CyclicBoundaryGadget.leftMarkAt, CyclicBoundaryGadget.leftMarkRow,
        toClosedGadget]
      exact ⟨rfl, rfl⟩
  · rw [List.ofFn_add]
    congr 1
    · rw [List.mapIdx_eq_ofFn]
      congr 1
      funext k
      erw [finSumFinEquiv_symm_castLE]
      simp [CyclicBoundaryGadget.rightLegWire, LegWire.rightRecord, RightLegNode.record,
        GraphCode.rightEnd, toClosedGadget]
    · rw [weightWires, ← ofFn_rows_places I.right, closedMapIdx_ofFn]
      congr 1
      funext j
      erw [finSumFinEquiv_symm_natAdd']
      simp [CyclicBoundaryGadget.rightLegWire, LegWire.rightRecord, RightLegNode.record,
        CyclicBoundaryGadget.rightMark, CyclicBoundaryGadget.rightMarkAt, CyclicBoundaryGadget.rightMarkRow,
        toClosedGadget]
      exact ⟨rfl, rfl⟩

end CyclicTaggedInput

end SymPlGH.TwoSorted
