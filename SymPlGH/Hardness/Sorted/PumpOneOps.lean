module

public import SymPlGH.FiniteType.SortedOps
public import SymPlGH.Problem.Ordered.OrderedGraphPrimitives
public import SymPlGH.Problem.Native.NativeBoundarySeam

/-!
# Ordered operations on sorted tensors with marks on both shores

Section 28 (the plane annulus of `Φ`) uses intermediate
plane pieces whose marks lie on the column shore. The
operations of `SymPlGH.FiniteType.SortedOps` and `Powers` are stated for
row-shore marks only; here they are stated for an arbitrary word of
shores (`sortedMarkedTensors B w`). The drawings are the ordered ones:
cut rotation, reflection, copy gathering of a final interval, the
interval join (seam) of two ordered pieces, bundles of parallel copies,
and the single boundary edge.

* `mem_rotate`, `mem_reflect`, `mem_gather`, `mem_joinSeam`,
  `mem_juxtaposeRev`, `mem_edgePow`;
* `eq_zero_of_wrong`: a sorted tensor vanishes at pins of the wrong
  shore.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarHom SymPlGH SymPlGH.FiniteType
open scoped BigOperators Classical

variable {L R K : Type} [Fintype L] [Fintype R] [Field K] (B : Matrix L R K)

/-- A sorted tensor vanishes at pins of the wrong shore. -/
theorem eq_zero_of_wrong {n : ℕ} {w : Fin n → Fin 2} {f : (Fin n → L ⊕ R) → K}
    (hf : f ∈ sortedMarkedTensors B w) (p : Fin n → L ⊕ R) (i : Fin n)
    (bad : shoreOf (p i) ≠ w i) : f p = 0 := by
  obtain ⟨V, E, _, _, G, -, sort, rfl⟩ := hf
  exact typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i bad

/-- Relabelling the marks along a drawing operation. -/
theorem mem_portMap {n m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (G' : MultiGraph (Fin m ⊕ V) E)
    (hG' : Nonempty (OrderedBoundaryDrawing G')) (π : Fin n → Fin m) (hπ : Function.Surjective π)
    (hsrc : ∀ e, G'.src e = Sum.map π id (G.src e))
    (hdst : ∀ e, G'.dst e = Sum.map π id (G.dst e)) (w : Fin m → Fin 2) (sort : V → Fin 2) :
    (fun y => typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
      (Sum.elim (w ∘ π) sort) (y ∘ π)) ∈ sortedMarkedTensors B w :=
  ⟨V, E, inferInstance, inferInstance, G', hG', sort,
    funext fun y => (typedBoundaryGraphValue_portMap G G' π hπ hsrc hdst
      (fun _ => doubleTable B) shoreOf w sort y).symm⟩

/-- Moving the cut by one mark. -/
theorem mem_rotate {a : ℕ} {w : Fin (a + 2) → Fin 2} {f : (Fin (a + 2) → L ⊕ R) → K}
    (hf : f ∈ sortedMarkedTensors B (w ∘ finRotate (a + 2))) :
    (fun p => f (p ∘ finRotate (a + 2))) ∈ sortedMarkedTensors B w := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  exact mem_portMap B G (cyclicBoundaryGraph G) ⟨D.rotateCut⟩ (finRotate (a + 2))
    (finRotate (a + 2)).surjective (fun _ => rfl) (fun _ => rfl) w sort

/-- Reflecting the drawing. -/
theorem mem_reflect {a : ℕ} {w : Fin a → Fin 2} {f : (Fin a → L ⊕ R) → K}
    (hf : f ∈ sortedMarkedTensors B (w ∘ Fin.rev)) :
    (fun p => f (p ∘ Fin.rev)) ∈ sortedMarkedTensors B w := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  exact mem_portMap B G (reflectedBoundaryGraph G) ⟨D.reflectBoundary⟩ Fin.rev
    Fin.rev_surjective (fun _ => rfl) (fun _ => rfl) w sort

/-- The gathering map of a final interval of `b + 1` marks into one. -/
def gatherMap (a b : ℕ) : Fin (a + (b + 1)) → Fin (a + 1) :=
  Fin.addCases (Fin.castAdd 1) (fun _ => Fin.last a)

/-- Identifying a final interval of marks (copy gathering). -/
theorem mem_gather {a b : ℕ} {w : Fin (a + 1) → Fin 2} {f : (Fin (a + (b + 1)) → L ⊕ R) → K}
    (hf : f ∈ sortedMarkedTensors B (w ∘ gatherMap a b)) :
    (fun pins : Fin (a + 1) → L ⊕ R => f (copyGatherPins (b := b) pins)) ∈
      sortedMarkedTensors B w := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  let π := gatherMap a b
  have hmap (v : Fin (a + (b + 1)) ⊕ V) : copyGatherVertex v = Sum.map π id v := by
    rcases v with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [copyGatherVertex_kept, Sum.map_inl, π, gatherMap, Fin.addCases_left]
      · simp only [copyGatherVertex_merged, Sum.map_inl, π, gatherMap, Fin.addCases_right]
    · rfl
  have hπ : Function.Surjective π := by
    intro k
    refine Fin.lastCases ⟨Fin.natAdd a 0, by simp [π, gatherMap]⟩
      (fun j => ⟨Fin.castAdd (b + 1) j, ?_⟩) k
    simp only [π, gatherMap, Fin.addCases_left]
    rfl
  have hpins (pins : Fin (a + 1) → L ⊕ R) : copyGatherPins (b := b) pins = pins ∘ π := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [copyGatherPins, π, gatherMap]
    · simp [copyGatherPins, π, gatherMap]
  have := mem_portMap B G (copyGatherGraph G) ⟨D.gatherCopyTail⟩ π hπ
    (fun e => hmap _) (fun e => hmap _) w sort
  simpa only [hpins] using this

/-- **The interval join** of two sorted pieces with matching shores on
the shared interval. -/
theorem mem_joinSeam {a b c : ℕ} {u : Fin (a + b) → Fin 2} {v : Fin (c + b) → Fin 2}
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    {f : (Fin (a + b) → L ⊕ R) → K} {g : (Fin (c + b) → L ⊕ R) → K}
    (hf : f ∈ sortedMarkedTensors B u) (hg : g ∈ sortedMarkedTensors B v) :
    boundarySeamContraction f g ∈ sortedMarkedTensors B (boundarySeamWord u v) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sG, rfl⟩ := hf
  obtain ⟨W, F, _, _, H, ⟨T⟩, sH, rfl⟩ := hg
  let Ls := Sum.elim u sG ∘ splitBoundaryVertexEquiv
  let Rs := Sum.elim v sH ∘ splitBoundaryVertexEquiv
  let S := boundarySeamGraph (splitBoundaryGraph (a := a) (b := b) G)
    (splitBoundaryGraph (a := c) (b := b) H)
  have hsort : boundarySeamSort Ls Rs =
      Sum.elim (boundarySeamWord u v) (fun v => boundarySeamSort Ls Rs (.inr v)) := by
    funext x
    rcases x with i | y
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [boundarySeamSort, Ls, Fin.addCases_left, Function.comp_apply,
          boundarySeamWord, Sum.elim_inl, Fin.append_left]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
      · simp only [boundarySeamSort, Rs, Fin.addCases_right, Function.comp_apply,
          boundarySeamWord, Sum.elim_inl, Fin.append_right]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
    · rfl
  have hmatch : ∀ j, Ls (.inr (.inl j)) = Rs (.inr (.inl j)) := by
    intro j
    simp only [Ls, Rs, Function.comp_apply, splitBoundaryVertexEquiv_shared, Sum.elim_inl]
    exact matched j
  refine ⟨Fin b ⊕ (V ⊕ W), E ⊕ F, inferInstance, inferInstance, S,
    ⟨SplitBoundaryDrawing.joinOrderedSeam D T⟩, fun v => boundarySeamSort Ls Rs (.inr v), ?_⟩
  funext pins
  let x (i : Fin a) := pins (Fin.castAdd c i)
  let y (j : Fin c) := pins (Fin.natAdd a j.rev)
  have order : Fin.append x (y ∘ Fin.rev) = pins := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply, x, y, Fin.rev_rev]
  have read := typedBoundaryGraphValue_boundarySeam_all Ls Rs
    (splitBoundaryGraph (a := a) (b := b) G) (splitBoundaryGraph (a := c) (b := b) H)
    (fun _ => doubleTable B) (fun _ => doubleTable B) shoreOf hmatch x y
  rw [order, hsort] at read
  have labels : (Sum.elim (fun _ : E => doubleTable B) (fun _ : F => doubleTable B)) =
      fun _ => doubleTable B := funext fun e => by rcases e with e | e <;> rfl
  rw [labels] at read
  rw [read]
  simp only [boundarySeamContraction]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [splitTypedSeamValue_splitBoundaryGraph, splitTypedSeamValue_splitBoundaryGraph]

/-- Two pieces side by side, the second read in reverse (the interval
join along the empty interval). -/
theorem mem_juxtaposeRev {a c : ℕ} {u : Fin a → Fin 2} {v : Fin c → Fin 2}
    {f : (Fin a → L ⊕ R) → K} {g : (Fin c → L ⊕ R) → K}
    (hf : f ∈ sortedMarkedTensors B u) (hg : g ∈ sortedMarkedTensors B v) :
    (fun pins : Fin (a + c) → L ⊕ R =>
      f (fun i => pins (Fin.castAdd c i)) * g (fun j => pins (Fin.natAdd a j.rev))) ∈
        sortedMarkedTensors B (Fin.append u (fun j => v j.rev)) := by
  have hf' : (fun p : Fin (a + 0) → L ⊕ R => f p) ∈ sortedMarkedTensors B (u : Fin (a + 0) → Fin 2) := hf
  have hg' : (fun p : Fin (c + 0) → L ⊕ R => g p) ∈ sortedMarkedTensors B (v : Fin (c + 0) → Fin 2) := hg
  have h := mem_joinSeam B (a := a) (b := 0) (c := c) (fun j => j.elim0) hf' hg'
  have word : boundarySeamWord (a := a) (b := 0) (c := c) u v = Fin.append u (fun j => v j.rev) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [boundarySeamWord, Fin.append_left]; rfl
    · simp only [boundarySeamWord, Fin.append_right]; rfl
  rw [word] at h
  convert h using 1
  funext pins
  simp only [boundarySeamContraction, Fintype.sum_unique]
  congr 1
  · congr 1
    funext i
    rw [Fin.append_right_nil _ _ rfl]; rfl
  · congr 1
    funext i
    rw [Fin.append_right_nil _ _ rfl]; rfl

/-- The value of a bundle of `k` parallel boundary edges. -/
def edgePow (k : ℕ) (p : Fin 2 → L ⊕ R) : K :=
  typedBoundaryGraphValue (boundaryEdgeGraph.replicateOccurrences (fun _ => k))
    (fun _ => doubleTable B) shoreOf (Sum.elim (![(0 : Fin 2), 1] ∘ id) Empty.elim) p

/-- **A bundle of `k` parallel edges** between a row mark and a column
mark. -/
theorem mem_edgePow (k : ℕ) : edgePow B k ∈ sortedMarkedTensors B ![0, 1] := by
  let D := boundaryEdgeOrderedDrawing
  have nonnegative : ∀ v, 0 ≤ (D.drawing.point v).2 := by
    rintro (i | v)
    · rw [D.boundaryAxis i]
    · exact v.elim
  obtain ⟨out, same, inside⟩ := D.drawing.exists_replicateDrawing_upperHalfPlane nonnegative
    D.privateCurves (fun _ => k)
  let placed : OrderedBoundaryDrawing (boundaryEdgeGraph.replicateOccurrences (fun _ => k)) :=
    ⟨out, fun i => by rw [same]; exact D.boundaryAxis i,
      by rw [same]; exact D.boundaryOrder,
      fun v => by rw [same]; exact D.privateVertices v, inside⟩
  exact ⟨Empty, (Σ _ : Unit, Fin k), inferInstance, inferInstance,
    boundaryEdgeGraph.replicateOccurrences (fun _ => k), ⟨placed⟩, Empty.elim, rfl⟩

/-- The value of the bundle at a row and a column colour. -/
theorem edgePow_apply (k : ℕ) (x : L) (y : R) :
    edgePow B k ![Sum.inl x, Sum.inr y] = B x y ^ k := by
  unfold edgePow
  rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ (fun i => by fin_cases i <;> rfl)]
  rw [Fintype.sum_unique]
  simp [MultiGraph.replicateOccurrences, boundaryEdgeGraph, doubleTable, Fintype.prod_sigma]

/-- The edge power is the `k`-th power of the double table from shore zero to shore one and zero
    otherwise. -/
theorem edgePow_eq (k : ℕ) (p : Fin 2 → L ⊕ R) :
    edgePow B k p = (if shoreOf (p 0) = 0 ∧ shoreOf (p 1) = 1 then doubleTable B (p 0) (p 1) ^ k
      else 0) := by
  split_ifs with h
  · unfold edgePow
    rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ (fun i => by fin_cases i <;> simp [h.1, h.2])]
    rw [Fintype.sum_unique]
    simp [MultiGraph.replicateOccurrences, boundaryEdgeGraph, Fintype.prod_sigma]
  · rw [not_and_or] at h
    rcases h with h | h
    · exact eq_zero_of_wrong B (mem_edgePow B k) p 0 h
    · exact eq_zero_of_wrong B (mem_edgePow B k) p 1 h

end SymPlGH.Hardness.Sorted.PumpOne
