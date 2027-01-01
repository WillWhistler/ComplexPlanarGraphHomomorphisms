module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerOutputInput
public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerWords

/-!
# The record of the sorted graph with pins at the ports, read off the graph code

The pinned plane input `Double.outInput` of the bipartite double depends on the drawing only
through proofs. Its record is a plain function of the graph code, the list of ports and the pins
(`Double.outInput_pinRecord`): the apex code joins one new vertex to every port and once more to
the first; the rows of the left-right planarity test of the apex code, without the darts of the
spokes, are the rotation; the face is named by the first dart of the graph after a spoke in the
row of the first port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

namespace Double

/-! ### The record as a function of the codes -/

/-- The apex code of a graph code at a list of vertices: one more vertex, joined to every listed
vertex in order and once more to the first. -/
def rawApex (g : GraphCode) (ports : List ℕ) : GraphCode :=
  ⟨g.vertices + 1, g.edges ++ (ports ++ [ports.headD 0]).map fun v => (v, g.vertices)⟩

/-- The pairs of a cyclic row with a dart of an edge `≥ m` followed by a dart of an edge `< m`. -/
def spokeKeptPairs (m : ℕ) (L : List (ℕ × Bool)) : List ((ℕ × Bool) × (ℕ × Bool)) :=
  (L.zip (L.rotate 1)).filter fun ab => !decide (ab.1.1 < m) && decide (ab.2.1 < m)

/-- The first dart of an edge `< m` that follows a dart of an edge `≥ m` in a cyclic row. -/
def rawNext (m : ℕ) (L : List (ℕ × Bool)) : ℕ × Bool :=
  ((spokeKeptPairs m L).headD ((0, false), (0, false))).2

/-- **The record of the sorted graph with pins at the ports**, computed from the graph code `g`,
the ports and the pins: the code `g`; the rows of the left-right planarity test of the apex code
at the vertices of `g`, without the darts of the spokes; the first dart of `g` after a spoke in
the row of the first port; and the pins. -/
def rawOutRecord (g : GraphCode) (ports : List ℕ) (pins : List (ℕ × ℕ)) : FaceRecord :=
  (g, (((embedRows (rawApex g ports).toPlanarHomMixedCode).take g.vertices).map
      (List.filter fun a => decide (a.1 < g.edges.length)),
    (rawNext g.edges.length ((embedRows (rawApex g ports).toPlanarHomMixedCode).getD (ports.headD 0)
        []),
      pins)))

/-- The statement word of the record `rawOutRecord`. -/
def rawOutInput (g : GraphCode) (ports : List ℕ) (pins : List (ℕ × ℕ)) : List Alphabet :=
  pinRecordWord (rawOutRecord g ports pins)

/-! ### Darts as pairs of numbers -/

/-- A dart as the pair of its edge index and its side. -/
def dartPairNat {n : ℕ} (a : Dart (Fin n)) : ℕ × Bool := (a.1.val, a.2)

theorem filterMap_keepDart_map {m k : ℕ} (L : List (Dart (Fin (m + k)))) :
    (L.filterMap Apex.keepDart).map dartPairNat = (L.map dartPairNat).filter fun a => decide
        (a.1 < m) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases h : Apex.Kept a
    · have e : Apex.keepDart a = some (Apex.lower a h) := by simp [Apex.keepDart, h]
      have h' : a.1.val < m := h
      rw [List.filterMap_cons, e, List.map_cons, ih, List.map_cons]
      simp [dartPairNat, h', Apex.lower]
    · have e : Apex.keepDart a = none := by simp [Apex.keepDart, h]
      have h' : ¬ a.1.val < m := h
      rw [List.filterMap_cons, e, ih, List.map_cons]
      simp [dartPairNat, h']

theorem findSome_spokeKept {α : Type*} (P : α → Prop) [DecidablePred P] (l : List (α × α)) :
    l.findSome? (fun ab => if P ab.1 then none else if P ab.2 then some ab.2 else none) =
      ((l.filter fun ab => !decide (P ab.1) && decide (P ab.2)).head?).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons ab t ih =>
    by_cases h1 : P ab.1
    · simp [h1, ih]
    · by_cases h2 : P ab.2
      · simp [h1, h2]
      · simp [h1, h2, ih]

theorem nextKept_map {m k : ℕ} (L : List (Dart (Fin (m + k)))) :
    (Apex.nextKept L).map dartPairNat = ((spokeKeptPairs m (L.map dartPairNat)).head?).map
        Prod.snd := by
  unfold Apex.nextKept spokeKeptPairs
  rw [findSome_spokeKept (fun a : Dart (Fin (m + k)) => Apex.Kept a), ← List.map_rotate,
      List.zip_map,
    List.filter_map, Option.map_map, List.head?_map, Option.map_map]
  rfl

/-! ### The rows of the apex graph are the rows of the planarity test -/

variable {Q : SymPlGH.TwoSorted.GraphCode} {p : ℕ} (h : Q.Valid)
    (P : Fin (p + 1) ↪ Fin Q.leftVertices)

theorem headD_ports : (List.ofFn fun i : Fin (p + 1) => (P i).val).headD 0 = (P 0).val := by
  rw [List.ofFn_succ]
  rfl

theorem apex_eq_rawApex : apex Q (portList P) = rawApex (code Q)
    (List.ofFn fun i => (P i).val) := by
  unfold apex rawApex portList
  rw [headD_ports]
  rfl

theorem apexRows_row_map (w : Fin (Q.leftVertices + Q.rightVertices + 1)) :
    ((apexRows h P).row w).map dartPairNat = (embedRows (apexMixed P)).getD w.val [] := by
  have hraw := mixedRows_raw (apexMixed_valid h P)
  have hlen : w.val < (embedRows (apexMixed P)).length := by
    simp only [embedRows, List.length_map, List.length_range]
    exact w.isLt
  rw [List.getD_eq_getElem _ _ hlen]
  have e : (embedRows (apexMixed P))[w.val] =
      ((List.ofFn (mixedRows (apexMixed_valid h P)).row).map
        (List.map fun a => (a.1.val, a.2)))[w.val]'(by rw [hraw]; exact hlen) := by
    simp only [hraw]
  rw [e, List.getElem_map, List.getElem_ofFn]
  unfold apexRows
  change (((mixedRows (apexMixed_valid h P)).row w).map (apexGraphEquiv h P).darts).map dartPairNat
      = _
  rw [List.map_map]
  rfl

attribute [local irreducible] Apex.nextKept apexRows embedRows

theorem outRows_row_map (v : Fin (Q.leftVertices + Q.rightVertices)) :
    ((outRows h P).row v).map dartPairNat =
      ((embedRows (apexMixed P)).getD v.val []).filter fun a => decide
          (a.1 < (code Q).edges.length) := by
  change ((Apex.row (apexRows h P) v).map dartPairNat) = _
  unfold Apex.row
  rw [filterMap_keepDart_map, apexRows_row_map]
  rfl

theorem outRows_rows :
    (List.ofFn (outRows h P).row).map (List.map fun a => (a.1.val, a.2)) =
      ((embedRows (apexMixed P)).take (code Q).vertices).map
        (List.filter fun a => decide (a.1 < (code Q).edges.length)) := by
  have hv : (code Q).vertices = Q.leftVertices + Q.rightVertices := rfl
  have hlen : (embedRows (apexMixed P)).length = Q.leftVertices + Q.rightVertices + 1 := by
    unfold embedRows
    simp only [List.length_map, List.length_range]
    rfl
  apply List.ext_getElem
  · simp only [List.length_map, List.length_ofFn, List.length_take, hlen, hv]
    omega
  · intro i h1 h2
    have hi : i < Q.leftVertices + Q.rightVertices := by simpa [hv] using h1
    rw [List.getElem_map, List.getElem_ofFn, List.getElem_map, List.getElem_take]
    have := outRows_row_map h P ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at this
    exact this

variable (hconn : ∀ u v, (codeGraph (code Q) (code_valid h)).componentSetoid Finset.univ u v)
  (hm : 0 < (code Q).edges.length)

theorem headD_snd_of {β γ : Type*} {l : List (β × γ)} {d : β × γ} {x : γ}
    (hx : l.head?.map Prod.snd = some x) : (l.headD d).2 = x := by
  cases l <;> simp_all

theorem faceDart_pair :
    ((faceDart h P hconn hm).1.val, (faceDart h P hconn hm).2) =
      rawNext (code Q).edges.length ((embedRows (apexMixed P)).getD (P 0).val []) := by
  have e : Apex.nextKept (m := (code Q).edges.length) (k := p + 1 + 1) (firstRow h P) =
      some (firstNext h P hconn hm) :=
    Option.eq_some_of_isSome (firstRow_isSome h P hconn hm)
  have hmap := nextKept_map (firstRow h P)
  rw [e, show (firstRow h P).map dartPairNat = _ from apexRows_row_map h P (portVertex P 0)] at hmap
  exact (headD_snd_of hmap.symm).symm

/-- **The record of the sorted graph with pins at the ports is computed from the codes**: the
record of `Double.outInput` is `rawOutRecord` of the code of the bipartite double, the ports in
order and the pins as pairs of numbers. -/
theorem outInput_pinRecord {q' : ℕ} (D : SymPlGH.OrderedPortDrawing
    (toPlanarHomGraph (Q.toGraph h))
      (P.trans Function.Embedding.inl)) (pins : List
          (Fin (Q.leftVertices + Q.rightVertices) × Fin q'))
    (hpins : ∀ x ∈ pins, ∃ i, x.1 = Fin.castAdd Q.rightVertices (P i)) :
    (outInput h P hconn hm D pins hpins).pinRecord =
      rawOutRecord (code Q) (List.ofFn fun i => (P i).val)
          (pins.map fun x => (x.1.val, x.2.val)) := by
  have ha : apexMixed P = (rawApex (code Q)
      (List.ofFn fun i => (P i).val)).toPlanarHomMixedCode := by
    rw [apexMixed, apex_eq_rawApex]
  unfold PinnedFaceInput.pinRecord rawOutRecord
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · have hr := outRows_rows h P
    rw [ha] at hr
    exact hr
  · have hf := faceDart_pair h P hconn hm
    rw [ha, ← headD_ports P] at hf
    exact hf

/-- **The input word of the sorted graph with pins at the ports** is the word `rawOutInput` of
the code of the bipartite double, the ports in order and the pins. -/
theorem encode_outInput {q' : ℕ} (D : SymPlGH.OrderedPortDrawing (toPlanarHomGraph (Q.toGraph h))
      (P.trans Function.Embedding.inl)) (pins : List
          (Fin (Q.leftVertices + Q.rightVertices) × Fin q'))
    (hpins : ∀ x ∈ pins, ∃ i, x.1 = Fin.castAdd Q.rightVertices (P i)) :
    encodePinnedFaceInput (outInput h P hconn hm D pins hpins) =
      rawOutInput (code Q) (List.ofFn fun i => (P i).val)
          (pins.map fun x => (x.1.val, x.2.val)) := by
  rw [encodePinnedFaceInput_eq_pinRecordWord, outInput_pinRecord]
  rfl

end Double

end SymPlGH.Paper.Witnesses

