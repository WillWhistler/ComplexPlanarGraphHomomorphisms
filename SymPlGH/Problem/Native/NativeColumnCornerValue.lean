module

public import SymPlGH.Problem.Native.NativeColumnProbeLanguage
public import SymPlGH.Problem.ColumnSectorFiniteQuery

/-!
# Native typing of the corner word and its exact value

The new corner edges use only column endpoints. All old vertex degrees
and ordinary incidences are retained. In the value calculation, the
ordinary cross edges force the declared shore at every vertex, so
entries of the logical projector outside the column block cannot
contribute.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open SymPlGH.IsingAmbient SymPlGH.TwoSorted.ColumnCorners
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open scoped Classical BigOperators

/-- The written corner cells add no new ordinary incidences. -/
theorem crossDegree_addCornerArcs (g : MixedCode) (v : ℕ) :
    crossDegree (addCornerArcs g) v = crossDegree g v := by
  have fresh (i : ℕ) : crossIncidence v (cornerArc g i) = 0 := rfl
  simp [crossDegree, addCornerArcs, List.map_map, Function.comp_def, fresh]

theorem oldColumn_read {permitted : Bool → ℕ → Prop} {g : MixedCode}
    (word : ColumnWord permitted g) (valid : g.Valid 1 0) (i : Fin g.edges.length) :
    word.shore (g.edges.get i).2.1 = true := by
  have mem := List.get_mem g.edges i
  have label : (g.edges.get i).2.2 = 0 := by
    have below := (valid.1 _ mem).2.2
    omega
  have h := word.typed (g.edges.get i) mem
  rw [EdgeTyped, ite_eq_left label] at h
  exact h.2

/-- Actual corner writing preserves the native declaration. -/
def ColumnWord.addCornerArcs {permitted : Bool → ℕ → Prop} {g : MixedCode}
    (word : ColumnWord permitted g) (valid : g.Valid 1 0) :
    ColumnWord permitted (addCornerArcs g) where
  shore := word.shore
  typed edge member := by
    rcases List.mem_append.mp member with old | fresh
    · exact word.typed edge old
    · obtain ⟨i, mem, rfl⟩ := List.mem_map.mp fresh
      let e : Fin g.edges.length := ⟨i, List.mem_range.mp mem⟩
      have read := cornerArc_read g valid e
      change cornerArc g i =
        ((g.edges.get e).2.1, (g.edges.get ((SymPlGH.Medial.computedRotation g valid (e, true)).1)).2.1, 1) at read
      rw [read]
      change word.shore (g.edges.get e).2.1 = true ∧
        word.shore (g.edges.get ((SymPlGH.Medial.computedRotation g valid (e, true)).1)).2.1 = true
      exact ⟨oldColumn_read word valid _, oldColumn_read word valid _⟩
  degree v bound := by
    rw [crossDegree_addCornerArcs]
    exact word.degree v bound
  covered v bound := by
    obtain ⟨e, mem, label, endpoint⟩ := word.covered v bound
    exact ⟨e, List.mem_append_left _ mem, label, endpoint⟩

/-- The actual first-column root is a legal native probe root. -/
theorem rootedCornerCode_nativeValid {permitted : Bool → ℕ → Prop}
    (g : MixedCode) (legal : ConnectedCornerValid 0 g) (word : ColumnWord permitted g) :
    NativeRootedValid permitted (rootedCornerCode g) := by
  refine ⟨rootedCornerCode_valid g legal, word.addCornerArcs legal.1.1, ?_⟩
  change word.shore (columnRootIndex g) = true
  rw [columnRootIndex_read g legal.2.2.1]
  exact oldColumn_read word legal.1.1 _

variable {C K : Type} [Fintype C] [CommSemiring K]

omit [Fintype C] in
private theorem edgeValue_zeroLabel (g : MixedCode) (valid : g.Valid 2 0)
    (A Q : Matrix C C K) (colour : Fin g.vertices → C)
    (edge : RawEdge) (mem : edge ∈ g.edges) (zero : edge.2.2 = 0) :
    binaryValue g.vertices 2 (cornerTables A Q) colour edge =
      A (colour ⟨edge.1, (valid.1 edge mem).1⟩) (colour ⟨edge.2.1, (valid.1 edge mem).2.1⟩) := by
  unfold binaryValue cornerTables
  rw [dite_eq_left (valid.1 edge mem)]
  rw [ite_eq_left (Fin.ext zero : (⟨edge.2.2, (valid.1 edge mem).2.2⟩ : Fin 2) = 0)]

omit [Fintype C] in
private theorem edgeValue_otherLabel (g : MixedCode) (valid : g.Valid 2 0)
    (A Q : Matrix C C K) (colour : Fin g.vertices → C)
    (edge : RawEdge) (mem : edge ∈ g.edges) (nonzero : edge.2.2 ≠ 0) :
    binaryValue g.vertices 2 (cornerTables A Q) colour edge =
      Q (colour ⟨edge.1, (valid.1 edge mem).1⟩) (colour ⟨edge.2.1, (valid.1 edge mem).2.1⟩) := by
  unfold binaryValue cornerTables
  rw [dite_eq_left (valid.1 edge mem)]
  have nonzeroFin : (⟨edge.2.2, (valid.1 edge mem).2.2⟩ : Fin 2) ≠ 0 :=
    fun eq => nonzero (congrArg Fin.val eq)
  rw [ite_eq_right nonzeroFin]

/-- The printed native word only uses the column block of the coupon
table. Agreement on that block is enough for equality of the exact
values, including when the logical table was extended to row colours
for the interpolation argument. -/
theorem evaluate_agrees_on_columnCoupon
    {permitted : Bool → ℕ → Prop} (g : MixedCode) (valid : g.Valid 2 0)
    (word : ColumnWord permitted g) (A Q Q' : Matrix C C K) (colourShore : C → Bool)
    (crossSupport : ∀ x y, A x y ≠ 0 → colourShore x = false ∧ colourShore y = true)
    (agree : ∀ x y, colourShore x = true → colourShore y = true → Q x y = Q' x y) :
    g.evaluate valid (cornerTables A Q) Fin.elim0 (fun _ => 1) =
      g.evaluate valid (cornerTables A Q') Fin.elim0 (fun _ => 1) := by
  rw [evaluate_eq_sum_binaryWeight, evaluate_eq_sum_binaryWeight]
  apply Finset.sum_congr rfl
  intro colour _
  by_cases correct : ∀ v : Fin g.vertices, colourShore (colour v) = word.shore v.val
  · unfold binaryWeight
    apply congrArg List.prod
    apply List.map_congr_left
    intro edge mem
    by_cases cross : edge.2.2 = 0
    · rw [edgeValue_zeroLabel g valid A Q colour edge mem cross,
        edgeValue_zeroLabel g valid A Q' colour edge mem cross]
    · rw [edgeValue_otherLabel g valid A Q colour edge mem cross,
        edgeValue_otherLabel g valid A Q' colour edge mem cross]
      have typed := word.typed edge mem
      rw [EdgeTyped, ite_eq_right cross] at typed
      exact agree _ _ ((correct _).trans typed.1) ((correct _).trans typed.2)
  · obtain ⟨vertex, wrong⟩ := not_forall.mp correct
    obtain ⟨edge, mem, zero, incident⟩ := word.covered vertex.val vertex.isLt
    let a : Fin g.vertices := ⟨edge.1, (valid.1 edge mem).1⟩
    let b : Fin g.vertices := ⟨edge.2.1, (valid.1 edge mem).2.1⟩
    have entryZero : A (colour a) (colour b) = 0 := by
      by_contra nonzero
      have supported := crossSupport (colour a) (colour b) nonzero
      have typed := word.typed edge mem
      rw [EdgeTyped, ite_eq_left zero] at typed
      rcases incident with src | dst
      · have hv : a = vertex := Fin.ext src
        exact wrong (by rw [← hv]; exact supported.1.trans typed.1.symm)
      · have hv : b = vertex := Fin.ext dst
        exact wrong (by rw [← hv]; exact supported.2.trans typed.2.symm)
    have valueZero (P : Matrix C C K) : binaryWeight g (cornerTables A P) colour = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨edge, mem, (edgeValue_zeroLabel g valid A P colour edge mem zero).trans
        entryZero⟩
    exact (valueZero Q).trans (valueZero Q').symm

end SymPlGH.TwoSorted.NativeColumnCoupon
