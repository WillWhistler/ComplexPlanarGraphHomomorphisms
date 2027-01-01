module

public import SymPlGH.Even.Direct.RecordPlanarValue
public import SymPlGH.Even.Direct.RecordInsertions

/-!
# The record of a plane drawing lies in every planar class of its read node states

Lemma 14.35 (the reading is a native test with
the variables `x_τ` and the slot variables of the occurrences; tests are glued from actual gadgets) and Lemma 14.23.

The record `F(z)` (`Macro.readingValue` with the reading of every variable at its label) is
read here as one element of the ring of functions of the labels, `(Fin N → Fin d) → K`: the
value of the drawing whose node states are the node states with their readings inserted,
each a function of the labels. Planarity then places it in every planar class of such
states:

* `Macro.planarClass_nodeStates`: for a well-formed drawing with a planar map, the
  contraction of any node states lies, as a constant, in every planar class containing them.
* `Macro.planarClass_record`: the record, as a function of the labels, lies in every planar
  class (over the functions of the labels) containing the read node states.
* `Macro.record_mem`: hence the record lies in every family that contains the constants of
  the class on the empty word (the step in which the reading is a native test, Lemma 14.35, with
  the class of compressed anchored placed operators).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.NativeOwner
open scoped Classical BigOperators

section Apply

variable {K Z : Type} [CommRing K]

/-- An entry of a sum over assignments is the sum of the entries. -/
theorem sumOver_apply (dim : ℕ → ℕ) (w : Word) (g : List ℕ → Z → K) (z : Z) :
    sumOver dim w g z = sumOver dim w (fun l => g l z) := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
      simp only [sumOver,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- An entry of a column sum is the column sum of the entries. -/
theorem sumCol_apply (dim : ℕ → ℕ) (word : ℕ → Word) (es : List ℕ) (F : (ℕ → List ℕ) → Z → K)
    (c : ℕ → List ℕ) (z : Z) :
    sumCol dim word es F c z = sumCol dim word es (fun c' => F c' z) c := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
      simp only [sumCol]
      rw [sumOver_apply]
      exact sumOver_congr dim _ fun l _ => ih _

end Apply

/-- **The contraction of node states lies in every planar class containing them**
(Section 14): for a well-formed drawing whose map is planar, with any pairing of the two ends of
a ribbon that the drawing satisfies. -/
theorem Macro.planarClass_nodeStates_of_labels {K : Type} [CommRing K] (dim : ℕ → ℕ) (m : Macro)
    (well : m.WellFormed) (plane : m.toMap.IsPlanar) (Paired : ℕ × Bool → ℕ × Bool → Prop)
    (labels : NetworkLabels Prod.fst Paired m.toMap m.dartPort)
    (C : List (ℕ × Bool) → ((ℕ → List ℕ) → K) → Prop)
    (cls : PlanarClass (fun e => sumOverLinear dim (macroWord m e)) Prod.fst Paired C)
    (state : Fin m.2.2.length → List ℕ → K)
    (nodes : ∀ n, C m.2.2[n].2 fun c => state n (m.2.2[n].2.flatMap (portColour c))) :
    C [] fun _ => sumCol dim (macroWord m) (m.2.1.map Prod.fst)
      (fun c => ∏ n, state n (m.2.2[n].2.flatMap (portColour c))) (fun _ => []) := by
  have lengths : m.nodeRows.length = m.2.2.length := by
    unfold Macro.nodeRows
    clear nodes
    generalize (0 : ℕ) = o
    induction m.2.2 generalizing o with
    | nil => rfl
    | cons v vs ih => simp [Macro.rowsFrom,ih]
  let net : List (List (Fin m.toMap.dartCount) × ((ℕ → List ℕ) → K)) :=
    List.ofFn fun n : Fin m.2.2.length =>
      (m.nodeRows[n.val]'(by rw [lengths]; exact n.isLt),fun c => state n (m.2.2[n].2.flatMap (portColour c)))
  have rows : net.map Prod.fst = m.nodeRows := by
    apply List.ext_getElem
    · simp [net,lengths]
    · intro i _ _
      simp [net]
  have members : ∀ p ∈ net, C (p.1.map m.dartPort) p.2 := by
    intro p hp
    obtain ⟨n,rfl⟩ := List.mem_ofFn.mp hp
    have hrow := (List.forall₂_iff_get.mp m.nodeRows_ports).2 n.val (by rw [lengths]; exact n.isLt) n.isLt
    change List.map m.dartPort m.nodeRows[n.val] = m.2.2[n.val].2 at hrow
    simp only
    rw [hrow]
    exact nodes n
  have value := planarClass_value_of_isPlanar (fun e => sumOverLinear dim (macroWord m e)) Prod.fst
    Paired cls (fun e e' g => sumOverLinear_comm dim _ _ g) plane m.dartPort
    labels net (rows ▸ m.nodeRows_vertexRows) members (m.2.1.map Prod.fst) well.names (fun e => by
      constructor
      · intro he
        have pos : 0 < m.portNames.count e := by
          have two := well.twice e he
          change m.portNames.count e = 2 at two
          omega
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.count_pos_iff.mp pos)
        exact ⟨⟨i,hi⟩,by rw [m.dartPort_fst]; exact List.getD_eq_getElem _ _ hi⟩
      · rintro ⟨a,rfl⟩
        rw [m.dartPort_fst]
        have ha : a.val < m.portNames.length := a.isLt
        rw [List.getD_eq_getElem _ _ ha]
        obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp (List.getElem_mem ha)
        obtain ⟨port,hport,eq⟩ := List.mem_map.mp he
        exact eq ▸ well.ports v hv port hport)
  have constant := cls.isLocal _ _ value
  have same : ∀ c, sumCol dim (macroWord m) (m.2.1.map Prod.fst)
      (fun c => ∏ n, state n (m.2.2[n].2.flatMap (portColour c))) (fun _ => []) =
      edgeSum (fun e => sumOverLinear dim (macroWord m e)) (m.2.1.map Prod.fst)
        (fun c' => (net.map fun p => p.2 c').prod) c := by
    intro c
    have atEmpty := constant c (fun _ => []) (by simp)
    dsimp only at atEmpty
    rw [atEmpty,sumCol_eq_edgeSum]
    congr 1
    funext c'
    simp only [net,List.map_ofFn,Function.comp_def,List.prod_ofFn]
  have funs : (fun _ : ℕ → List ℕ => sumCol dim (macroWord m) (m.2.1.map Prod.fst)
      (fun c => ∏ n, state n (m.2.2[n].2.flatMap (portColour c))) (fun _ => [])) =
      fun c => edgeSum (fun e => sumOverLinear dim (macroWord m e)) (m.2.1.map Prod.fst)
        (fun c' => (net.map fun p => p.2 c').prod) c := funext same
  rw [funs]
  exact value

end SymPlGH.Record.Direct
