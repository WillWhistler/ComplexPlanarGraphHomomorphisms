module

public import SymPlGH.Hardness.Sorted.ThreadGadget
public import SymPlGH.Hardness.Sorted.PumpNative
public import PlanarHom.PottsRandomCluster
public import PlanarHom.PlanarityLRRealizationGermPieces

/-!
# Thread: the network of a sorted exact gadget

Theorem 29.2 and Section 28, with Section 28. A nonzero table of `sortedExactTables B h` is the value of a plane,
connected two-terminal gadget all of whose edges join opposite shores
(`exists_sortedGadget`). Such a gadget (`SortedGadget`) is read as the
network `GadgetNet` of the threaded walk: rows are the terminals and the
private vertices of the row shore, columns the private vertices of the
other shore, and every edge joins its row end to its column end.

The old rows carry the phase moments of their charges: with a moment
function `pm : Fin 2 → ℤ → ι → ℂ` and a nonzero width `W`, the weight of
the row `n` is `W⁻¹ · pm sh (deg n)` and the field of the column `c` is
`W⁻¹ · pm (1 - sh) (-(deg c))`, where `deg` counts the edges. These are the
moment hypotheses of the drawing theorems for Theorem 29.2
(`hrow_net`, `htrunk_net`), and the terminals have charge `h`
(`rowCharge_terminal`), divisible by the period when `h` is
(`hr_net`). The net keeps the drawing, the connectivity and the
terminal edges of the gadget (`net_graph`, `connected_of_graphConnected`,
`terminal_dart`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Hardness.Sorted.Channel
open scoped BigOperators Classical

/-- **A sorted two-terminal gadget**: a graph on the two terminals and the
private vertices with their shores, every edge joining opposite shores
(the terminals lie on the row shore `0`). -/
structure SortedGadget where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  graph : MultiGraph (Fin 2 ⊕ V) E
  sort : V → Fin 2
  cross : ∀ ε, Sum.elim (fun _ => (0 : Fin 2)) sort (graph.src ε) ≠
    Sum.elim (fun _ => (0 : Fin 2)) sort (graph.dst ε)

attribute [instance] SortedGadget.fintypeV SortedGadget.fintypeE

namespace SortedGadget

variable (S : SortedGadget)

/-- The shore of a vertex. -/
def shoreAt : Fin 2 ⊕ S.V → Fin 2 := Sum.elim (fun _ => 0) S.sort

/-- In `Fin 2`, an element different from a nonzero `a` is zero. -/
theorem fin2_other {a b : Fin 2} (hab : a ≠ b) (ha : a ≠ 0) : b = 0 := by
  revert a b; decide

/-- A vertex of the row shore as a row end. -/
def toRow : (x : Fin 2 ⊕ S.V) → S.shoreAt x = 0 → Fin 2 ⊕ GRows S.sort
  | .inl i, _ => .inl i
  | .inr v, hv => .inr ⟨v, hv⟩

/-- A vertex of the other shore as a column. -/
def toCol : (x : Fin 2 ⊕ S.V) → S.shoreAt x ≠ 0 → GCols S.sort
  | .inl _, h => absurd rfl h
  | .inr v, hv => ⟨v, hv⟩

/-- The row of a shore-zero vertex maps back to the vertex. -/
theorem map_toRow (x : Fin 2 ⊕ S.V) (hx : S.shoreAt x = 0) :
    Sum.map id Subtype.val (S.toRow x hx) = x := by
  cases x <;> rfl

/-- The column of a non-zero-shore vertex maps back to the vertex. -/
theorem inr_toCol (x : Fin 2 ⊕ S.V) (hx : S.shoreAt x ≠ 0) : (.inr (S.toCol x hx).1 : Fin 2 ⊕ S.V) = x := by
  cases x with
  | inl i => exact absurd rfl hx
  | inr v => rfl

/-- An edge whose source is off shore zero ends on shore zero. -/
theorem dst_shore {ε : S.E} (h : ¬ S.shoreAt (S.graph.src ε) = 0) : S.shoreAt (S.graph.dst ε) = 0 :=
  fin2_other (S.cross ε) h

/-- An edge whose source is on shore zero ends off shore zero. -/
theorem dst_shore' {ε : S.E} (h : S.shoreAt (S.graph.src ε) = 0) : S.shoreAt (S.graph.dst ε) ≠ 0 := by
  intro h'
  exact S.cross ε (h.trans h'.symm)

/-- The row end of an edge. -/
def rowEnd (ε : S.E) : Fin 2 ⊕ GRows S.sort :=
  if h : S.shoreAt (S.graph.src ε) = 0 then S.toRow _ h else S.toRow _ (S.dst_shore h)

/-- The column end of an edge. -/
def colEnd (ε : S.E) : GCols S.sort :=
  if h : S.shoreAt (S.graph.src ε) = 0 then S.toCol _ (S.dst_shore' h) else S.toCol _ h

/-- Every edge joins its row end and its column end, in one of the two orientations. -/
theorem ends (ε : S.E) :
    (S.graph.src ε = Sum.map id Subtype.val (S.rowEnd ε) ∧ S.graph.dst ε = .inr (S.colEnd ε).1) ∨
      (S.graph.src ε = .inr (S.colEnd ε).1 ∧ S.graph.dst ε = Sum.map id Subtype.val (S.rowEnd ε)) := by
  unfold rowEnd colEnd
  by_cases h : S.shoreAt (S.graph.src ε) = 0
  · left
    simp only [h, ↓reduceDIte, map_toRow, inr_toCol, and_self]
  · right
    simp only [h, ↓reduceDIte, map_toRow, inr_toCol, and_self]

/-- The rows numbered. -/
def rowEq : Fin 2 ⊕ GRows S.sort ≃ Fin (Fintype.card (Fin 2 ⊕ GRows S.sort)) :=
  Fintype.equivFin _

/-- The number of edges at a row end. -/
def rowDeg (t : Fin 2 ⊕ GRows S.sort) : ℕ := (univ.filter fun ε => S.rowEnd ε = t).card

/-- The number of edges at a column. -/
def colDeg (c : GCols S.sort) : ℕ := (univ.filter fun ε => S.colEnd ε = c).card

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The old rows of the gadget**, weighted by the phase moments of their
charges divided by the width. -/
def oldRows (pm : Fin 2 → ℤ → ι → ℂ) (W : ℂ) (sh : Fin 2) : OldRows ι where
  base := Fintype.card (Fin 2 ⊕ GRows S.sort)
  r₁ := (S.rowEq (.inl 0)).val
  r₂ := (S.rowEq (.inl 1)).val
  r₁_lt := (S.rowEq (.inl 0)).isLt
  r₂_lt := (S.rowEq (.inl 1)).isLt
  r₁_ne := by
    intro h
    have := S.rowEq.injective (Fin.ext h)
    simp at this
  weight n c := if h : n < Fintype.card (Fin 2 ⊕ GRows S.sort) then
    W⁻¹ * pm sh (S.rowDeg (S.rowEq.symm ⟨n, h⟩)) c else 0

/-- **The network of the gadget** over its old rows. -/
def net (pm : Fin 2 → ℤ → ι → ℂ) (W : ℂ) (sh : Fin 2) : GadgetNet (S.oldRows pm W sh) where
  V := S.V
  E := S.E
  graph := S.graph
  sort := S.sort
  rowEnd := S.rowEnd
  colEnd := S.colEnd
  ends := S.ends
  rowEq := S.rowEq
  rowEq_r₁ := rfl
  rowEq_r₂ := rfl

/-- The fields of the columns: the phase moments of their charges divided
by the width. -/
def colWeight (pm : Fin 2 → ℤ → ι → ℂ) (W : ℂ) (sh : Fin 2) : GCols S.sort → ι → ℂ :=
  fun c x => W⁻¹ * pm (1 - sh) (-(S.colDeg c : ℤ)) x

/-- The row charge of the gadget network at a row is its degree. -/
theorem rowCharge_net (pm : Fin 2 → ℤ → ι → ℂ) (W : ℂ) (sh : Fin 2) (cw : GCols S.sort → ι → ℂ)
    (t : Fin 2 ⊕ GRows S.sort) :
    rowCharge ((S.net pm W sh).initParts cw) (S.rowEq t).val = (S.rowDeg t : ℤ) :=
  (S.net pm W sh).rowCharge_initParts cw t

/-- The weight of each old row is the inverse scale times the phase moment of its degree. -/
theorem oldRows_weight (pm : Fin 2 → ℤ → ι → ℂ) (W : ℂ) (sh : Fin 2) (n : ℕ)
    (hn : n < Fintype.card (Fin 2 ⊕ GRows S.sort)) :
    (S.oldRows pm W sh).weight n = fun c => W⁻¹ * pm sh (S.rowDeg (S.rowEq.symm ⟨n, hn⟩)) c := by
  funext c
  unfold oldRows
  dsimp only
  split_ifs
  rfl

/-- **The row moments** (`hrow` of the drawing theorems). -/
theorem hrow_net (pm : Fin 2 → ℤ → ι → ℂ) {W : ℂ} (hW : W ≠ 0) (sh : Fin 2)
    (cw : GCols S.sort → ι → ℂ) (r : (S.oldRows pm W sh).Inner) :
    pm sh (rowCharge ((S.net pm W sh).initParts cw) r.1) =
      fun c => W * (S.oldRows pm W sh).weight r.1 c := by
  have hlt : (r.1 : ℕ) < Fintype.card (Fin 2 ⊕ GRows S.sort) := r.1.isLt
  generalize (r.1 : ℕ) = n at hlt ⊢
  have hn : n = (S.rowEq (S.rowEq.symm ⟨n, hlt⟩)).val := by simp
  rw [S.oldRows_weight pm W sh n hlt]
  conv_lhs => rw [hn, S.rowCharge_net pm W sh cw]
  funext c
  field_simp

/-- The trunk part of a column has charge equal to the degree of the column. -/
theorem colEdges_length (pm : Fin 2 → ℤ → ι → ℂ) (W : ℂ) (sh : Fin 2) (c : GCols S.sort) :
    (Part.trunk (ι := ι) c (fun _ => 0) ((S.net pm W sh).colEdges c)).charge = (S.colDeg c : ℤ) := by
  simp [Part.charge, Part.edgesOf, GadgetNet.colEdges, edgeSign, Function.comp_def, colDeg]
  rfl

/-- **The column moments** (`htrunk` of the drawing theorems). -/
theorem htrunk_net (pm : Fin 2 → ℤ → ι → ℂ) {W : ℂ} (hW : W ≠ 0) (sh : Fin 2) :
    ∀ col fld es, Part.trunk col fld es ∈ (S.net pm W sh).initParts (S.colWeight pm W sh) →
      pm (1 - sh) (-(Part.trunk col fld es : Part ι (GCols S.sort)).charge) =
        fun c => W * fld c := by
  intro col fld es hmem
  obtain ⟨c, -, hc⟩ := List.mem_map.mp hmem
  simp only [Part.trunk.injEq] at hc
  obtain ⟨rfl, rfl, rfl⟩ := hc
  have hch : (Part.trunk c (S.colWeight pm W sh c) ((S.net pm W sh).colEdges c) :
      Part ι (GCols S.sort)).charge = (S.colDeg c : ℤ) := by
    rw [← S.colEdges_length pm W sh c]
    rfl
  rw [hch]
  funext x
  simp only [colWeight]
  field_simp

/-- The network of the gadget consists of trunks (`hN0`). -/
theorem trunks_net (pm : Fin 2 → ℤ → ι → ℂ) (W : ℂ) (sh : Fin 2) (cw : GCols S.sort → ι → ℂ) :
    ∀ p ∈ (S.net pm W sh).initParts cw, ∃ col fld es, p = .trunk col fld es :=
  (S.net pm W sh).initParts_trunk cw

/-- The row of a shore-zero vertex is the port `i` exactly when the vertex is that port. -/
theorem toRow_eq_inl (x : Fin 2 ⊕ S.V) (hx : S.shoreAt x = 0) (i : Fin 2) :
    S.toRow x hx = .inl i ↔ x = .inl i := by
  cases x <;> simp [toRow]

/-- The edges at a terminal are its incidences in the graph. -/
theorem rowDeg_terminal (i : Fin 2) : S.rowDeg (.inl i) = S.graph.degree (.inl i) := by
  have hiff : ∀ ε, S.rowEnd ε = .inl i ↔ S.graph.src ε = .inl i ∨ S.graph.dst ε = .inl i := by
    intro ε
    unfold rowEnd
    by_cases h : S.shoreAt (S.graph.src ε) = 0
    · simp only [h, ↓reduceDIte, toRow_eq_inl]
      have h' := S.dst_shore' h
      constructor
      · exact Or.inl
      · rintro (hs | hd)
        · exact hs
        · rw [hd] at h'
          exact absurd rfl h'
    · simp only [h, ↓reduceDIte, toRow_eq_inl]
      constructor
      · exact Or.inr
      · rintro (hs | hd)
        · rw [hs] at h
          exact absurd rfl h
        · exact hd
  have hset : univ.filter (fun ε => S.rowEnd ε = .inl i) =
      univ.filter (fun ε => S.graph.src ε = .inl i) ∪ univ.filter (fun ε => S.graph.dst ε = .inl i) := by
    ext ε
    simp [hiff]
  have hdisj : Disjoint (univ.filter (fun ε => S.graph.src ε = .inl i))
      (univ.filter (fun ε => S.graph.dst ε = .inl i)) := by
    rw [Finset.disjoint_filter]
    intro ε _ hs hd
    apply S.cross ε
    rw [hs, hd]
  unfold rowDeg
  rw [hset, Finset.card_union_of_disjoint hdisj]
  unfold MultiGraph.degree
  congr

/-- The charge of a terminal is its degree. -/
theorem rowCharge_terminal (pm : Fin 2 → ℤ → ι → ℂ) (W : ℂ) (sh : Fin 2)
    (cw : GCols S.sort → ι → ℂ) (i : Fin 2) :
    rowCharge ((S.net pm W sh).initParts cw) (S.rowEq (.inl i)).val =
      (S.graph.degree (.inl i) : ℤ) := by
  rw [S.rowCharge_net pm W sh cw, S.rowDeg_terminal]

/-- **The terminal charges** (`hr₁`, `hr₂` of the drawing theorems): the
terminals have degree `h`, a multiple of the period. -/
theorem hr_net (pm : Fin 2 → ℤ → ι → ℂ) (W : ℂ) (sh : Fin 2) (cw : GCols S.sort → ι → ℂ)
    {h period : ℕ} (hdeg : ∀ i, S.graph.degree (.inl i) = h) (hp : period ∣ h) :
    (period : ℤ) ∣ rowCharge ((S.net pm W sh).initParts cw) (S.oldRows pm W sh).r₁ ∧
      (period : ℤ) ∣ rowCharge ((S.net pm W sh).initParts cw) (S.oldRows pm W sh).r₂ := by
  have hp' : (period : ℤ) ∣ (h : ℤ) := Int.natCast_dvd_natCast.mpr hp
  constructor
  · change (period : ℤ) ∣ rowCharge _ (S.rowEq (.inl 0)).val
    rw [S.rowCharge_terminal, hdeg]
    exact hp'
  · change (period : ℤ) ∣ rowCharge _ (S.rowEq (.inl 1)).val
    rw [S.rowCharge_terminal, hdeg]
    exact hp'

/-- The connectivity of `sortedExactTables` is the component connectivity
of all edges. -/
theorem connected_of_graphConnected (hc : GraphConnected S.graph) :
    ∀ a b, S.graph.componentSetoid Finset.univ a b := by
  have key : ∀ a b, Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep S.graph.src
      S.graph.dst) a b → Relation.EqvGen (S.graph.selectedPair Finset.univ) a b := by
    intro a b h
    induction h with
    | rel x y hxy =>
      obtain ⟨ε, hs, hd⟩ := hxy
      exact .rel _ _ ⟨ε, Finset.mem_univ _, hs, hd⟩
    | refl x => exact .refl x
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  intro a b
  exact key a b (hc a b)

/-- **The moment hypotheses of the drawing theorems** (for
Theorem 29.2) for a threaded walk starting at the network of the gadget:
the terminal charges are multiples of the period, the old rows and the
trunks carry `W` times their weights and fields as phase moments, and the
starting network consists of trunks. -/
theorem net_drawingHypotheses {k e a : ℕ} {lab : ι ≃ Lab k e × Fin a} {ρ : Fin e → ℝ}
    {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} (pm : Fin 2 → ℤ → ι → ℂ) {W : ℂ} (hW : W ≠ 0)
    (sh : Fin 2) {h period : ℕ} (hdeg : ∀ i, S.graph.degree (.inl i) = h) (hp : period ∣ h)
    {m : ℕ} (H : History (GCols S.sort) R m (S.oldRows pm W sh).base)
    (hH : H.N 0 = (S.net pm W sh).initParts (S.colWeight pm W sh)) :
    (period : ℤ) ∣ rowCharge (H.N 0) (S.oldRows pm W sh).r₁ ∧
      (period : ℤ) ∣ rowCharge (H.N 0) (S.oldRows pm W sh).r₂ ∧
      (∀ r : (S.oldRows pm W sh).Inner,
        pm sh (rowCharge (H.N 0) r.1) = fun c => W * (S.oldRows pm W sh).weight r.1 c) ∧
      (∀ col fld es, Part.trunk col fld es ∈ H.N 0 →
        pm (1 - sh) (-(Part.trunk col fld es : Part ι (GCols S.sort)).charge) =
          fun c => W * fld c) ∧
      (∀ p ∈ H.N 0, ∃ col fld es, p = .trunk col fld es) := by
  rw [hH]
  obtain ⟨h1, h2⟩ := S.hr_net pm W sh (S.colWeight pm W sh) hdeg hp
  exact ⟨h1, h2, S.hrow_net pm hW sh _, S.htrunk_net pm hW sh, S.trunks_net pm W sh _⟩

end SortedGadget

variable {l r : ℕ}

/-- **A nonzero sorted exact table is the value of a sorted gadget**: a
plane, connected two-terminal gadget with both terminals of degree `h`,
every edge joining opposite shores. -/
theorem exists_sortedGadget {K : Type} [Field K] {B : Fin l → Fin r → K} {h : ℕ}
    {t : Matrix (Fin l) (Fin l) K} (ht : t ∈ sortedExactTables (Matrix.of B) h)
    (live : ∃ a b, t a b ≠ 0) :
    ∃ S : SortedGadget, Nonempty (OrderedBoundaryDrawing S.graph) ∧ GraphConnected S.graph ∧
      (∀ i, S.graph.degree (.inl i) = h) ∧
      t = Matrix.of fun x y => typedBoundaryGraphValue S.graph (fun _ => doubleTable (Matrix.of B))
        shoreOf (Sum.elim (fun _ => 0) S.sort) ![Sum.inl x, Sum.inl y] := by
  obtain ⟨V, E, _, _, G, hd, hconn, hdeg, sort, rfl⟩ := ht
  let s : Fin 2 ⊕ V → Fin 2 := Sum.elim (fun _ => 0) sort
  have cross : ∀ e, s (G.src e) ≠ s (G.dst e) := by
    intro e same
    obtain ⟨a, b, hx⟩ := live
    apply hx
    simp only [Matrix.of_apply]
    have fits : ∀ i, shoreOf ((![Sum.inl a, Sum.inl b] : Fin 2 → Fin l ⊕ Fin r) i) =
        s (.inl i) := fun i => by fin_cases i <;> rfl
    rw [SymPlGH.typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
    refine Finset.sum_eq_zero fun fc _ => ?_
    by_cases good : ∀ v, shoreOf (fc v) = sort v
    · apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      apply SymPlGH.Structure.Rectangular.doubleTable_sameShore
      have agree (w : Fin 2 ⊕ V) :
          shoreOf (Sum.elim (![Sum.inl a, Sum.inl b] : Fin 2 → Fin l ⊕ Fin r) fc w) = s w := by
        rcases w with i | v
        · exact fits i
        · exact good v
      rw [agree, agree, same]
    · obtain ⟨v, hv⟩ := not_forall.mp good
      apply mul_eq_zero_of_left
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by split_ifs with h; exacts [absurd h hv, rfl])
  exact ⟨⟨V, E, G, sort, cross⟩, hd, hconn, hdeg, rfl⟩

end SymPlGH.Hardness.Sorted.Thread
