module

public import SymPlGH.FiniteType.Neutral
public import SymPlGH.Problem.Ordered.OrderedCopyGathering
public import SymPlGH.Problem.Ordered.OrderedCopyGatheringValue
public import SymPlGH.Problem.Ordered.OrderedBoundaryOperations
public import SymPlGH.Problem.Ordinary.OrdinaryBoundarySeam
public import SymPlGH.Problem.Ordered.OrderedBoundarySeamValue
public import SymPlGH.Problem.Ordered.OrderedBoundaryCutRotate

/-!
# Parallel powers at two marks

Section 7. Two ordinary ordered two-mark tensors multiply
pointwise inside the ordered graph values: place the second reflected
beside the first, rotate the cut, identify the two inner marks by a
COPY gathering, rotate again, identify the two outer marks, and
reflect. Every step is an ordered-drawing operation of the library, so the
product is again a plane graph value with the same edge labels. Hence
`OrdinaryPowers M h` holds for every matrix and every `h`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped Classical

variable {C K : Type} [Fintype C] [Field K]

/-- Identifying a final interval of marks into one exposed mark. -/
theorem copyGatherTensor_actual (tables : Set (Matrix C C K)) {a b : ℕ}
    {f : (Fin (a + (b + 1)) → C) → K}
    (hf : f ∈ orderedBoundaryGraphValues tables (a + (b + 1))) :
    (fun pins : Fin (a + 1) → C => f (copyGatherPins (b := b) pins)) ∈
      orderedBoundaryGraphValues tables (a + 1) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, A, hA, rfl⟩ := hf
  refine ⟨V, E, inferInstance, inferInstance, copyGatherGraph G, ⟨D.gatherCopyTail⟩, A, hA, ?_⟩
  funext pins
  have colour (f : V → C) (v : Fin (a + (b + 1)) ⊕ V) :
      Sum.elim pins f (copyGatherVertex v) = Sum.elim (copyGatherPins (b := b) pins) f v := by
    rcases v with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [copyGatherVertex_kept, Sum.elim_inl, copyGatherPins, Fin.append_left,
          Function.comp_apply]
      · simp only [copyGatherVertex_merged, Sum.elim_inl, copyGatherPins, Fin.append_right]
    · rfl
  simp only [boundaryGraphValue, copyGatherGraph, Function.comp_apply, colour]

/-- Pointwise products of two-mark ordered graph values are ordered
graph values over the same labels. -/
theorem mul_mem_orderedBoundaryGraphValues_two (tables : Set (Matrix C C K))
    {f g : (Fin 2 → C) → K} (hf : f ∈ orderedBoundaryGraphValues tables 2)
    (hg : g ∈ orderedBoundaryGraphValues tables 2) :
    (fun x => f x * g x) ∈ orderedBoundaryGraphValues tables 2 := by
  have h1 := juxtaposeBoundaryTensors_actual tables hf (reflectBoundaryTensor_actual tables hg)
  have h2 := rotateBoundaryTensor_actual (a := 2) tables h1
  have h3 := copyGatherTensor_actual (a := 2) (b := 1) tables h2
  have h4 := rotateBoundaryTensor_actual (a := 1) tables h3
  have h5 := copyGatherTensor_actual (a := 1) (b := 1) tables h4
  have h6 := reflectBoundaryTensor_actual tables h5
  convert h6 using 1
  funext x
  simp only [juxtaposeBoundaryTensors]
  congr 1
  · congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- Positive pointwise powers of a two-mark ordered graph value. -/
theorem pow_mem_orderedBoundaryGraphValues_two (tables : Set (Matrix C C K))
    {f : (Fin 2 → C) → K} (hf : f ∈ orderedBoundaryGraphValues tables 2) :
    ∀ j : ℕ, (fun x => f x ^ (j + 1)) ∈ orderedBoundaryGraphValues tables 2
  | 0 => by simpa using hf
  | j + 1 => by
    have := mul_mem_orderedBoundaryGraphValues_two tables
      (pow_mem_orderedBoundaryGraphValues_two tables hf j) hf
    simpa only [← pow_succ] using this

/-- **Parallel powers, ordinary mode**: holds for every matrix and
every degree `h`. -/
theorem ordinary_powers (M : Matrix C C K) (h : ℕ) : OrdinaryPowers M h := by
  rintro t ⟨V, E, _, _, G, hD, -, -, rfl⟩ j
  have base : (fun x : Fin 2 → C => boundaryGraphValue G (fun _ => M) (fun _ => 1) x) ∈
      ordinaryMarkedTensors M 2 :=
    ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M, fun _ => rfl, rfl⟩
  have := pow_mem_orderedBoundaryGraphValues_two _ base j
  convert this using 2 with x
  simp only [Matrix.of_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

section Sorted

variable {L R : Type} [Fintype L] [Fintype R]

/-- A typed value is unchanged by a surjective relabelling of the marks
that keeps the private vertices. -/
theorem typedBoundaryGraphValue_portMap {I J V E S D : Type} [Fintype I] [Fintype J] [Fintype V]
    [Fintype E] [Fintype D] (G : MultiGraph (I ⊕ V) E) (G' : MultiGraph (J ⊕ V) E) (π : I → J)
    (hπ : Function.Surjective π) (hsrc : ∀ e, G'.src e = Sum.map π id (G.src e))
    (hdst : ∀ e, G'.dst e = Sum.map π id (G.dst e)) (W : E → Matrix D D K) (tag : D → S)
    (sortJ : J → S) (sortV : V → S) (y : J → D) :
    typedBoundaryGraphValue G' W tag (Sum.elim sortJ sortV) y =
      typedBoundaryGraphValue G W tag (Sum.elim (fun i => sortJ (π i)) sortV) (y ∘ π) := by
  by_cases fits : ∀ j, tag (y j) = Sum.elim sortJ sortV (.inl j)
  · rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits,
      typedBoundaryGraphValue_eq_pinned _ _ _ _ _ (fun i => fits (π i))]
    apply Finset.sum_congr rfl
    intro f _
    have colour (v : I ⊕ V) : Sum.elim y f (Sum.map π id v) = Sum.elim (y ∘ π) f v := by
      rcases v with i | v <;> rfl
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.prod_congr rfl fun e _ => by rw [hsrc, hdst, colour, colour]
  · obtain ⟨j, wrong⟩ := not_forall.mp fits
    obtain ⟨i, rfl⟩ := hπ j
    rw [typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ (π i) wrong,
      typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i wrong]

/-- Sorted tensors with every mark on the row shore. -/
abbrev rowTensors (B : Matrix L R K) (n : ℕ) : Set ((Fin n → L ⊕ R) → K) :=
  sortedMarkedTensors B (fun _ : Fin n => (0 : Fin 2))

/-- Row tensors are closed under port maps. -/
theorem rowTensors_portMap (B : Matrix L R K) {n m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (G' : MultiGraph (Fin m ⊕ V) E)
    (hG' : Nonempty (OrderedBoundaryDrawing G')) (π : Fin n → Fin m) (hπ : Function.Surjective π)
    (hsrc : ∀ e, G'.src e = Sum.map π id (G.src e))
    (hdst : ∀ e, G'.dst e = Sum.map π id (G.dst e)) (sort : V → Fin 2) :
    (fun y => typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
      (Sum.elim (fun _ => 0) sort) (y ∘ π)) ∈ rowTensors B m :=
  ⟨V, E, inferInstance, inferInstance, G', hG', sort,
    funext fun y => (typedBoundaryGraphValue_portMap G G' π hπ hsrc hdst
      (fun _ => doubleTable B) shoreOf (fun _ => (0 : Fin 2)) sort y).symm⟩

/-- Row tensors are closed under rotation. -/
theorem rowTensors_rotate (B : Matrix L R K) {a : ℕ} {f : (Fin (a + 2) → L ⊕ R) → K}
    (hf : f ∈ rowTensors B (a + 2)) :
    (fun p => f (p ∘ finRotate (a + 2))) ∈ rowTensors B (a + 2) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  exact rowTensors_portMap B G (cyclicBoundaryGraph G) ⟨D.rotateCut⟩ (finRotate (a + 2))
    (finRotate (a + 2)).surjective (fun _ => rfl) (fun _ => rfl) sort

/-- Row tensors are closed under reflection. -/
theorem rowTensors_reflect (B : Matrix L R K) {a : ℕ} {f : (Fin a → L ⊕ R) → K}
    (hf : f ∈ rowTensors B a) : (fun p => f (p ∘ Fin.rev)) ∈ rowTensors B a := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  exact rowTensors_portMap B G (reflectedBoundaryGraph G) ⟨D.reflectBoundary⟩ Fin.rev
    Fin.rev_surjective (fun _ => rfl) (fun _ => rfl) sort

/-- Row tensors are closed under gathering. -/
theorem rowTensors_gather (B : Matrix L R K) {a b : ℕ} {f : (Fin (a + (b + 1)) → L ⊕ R) → K}
    (hf : f ∈ rowTensors B (a + (b + 1))) :
    (fun pins : Fin (a + 1) → L ⊕ R => f (copyGatherPins (b := b) pins)) ∈ rowTensors B (a + 1) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := hf
  let π : Fin (a + (b + 1)) → Fin (a + 1) := Fin.addCases (Fin.castAdd 1) (fun _ => Fin.last a)
  have hmap (v : Fin (a + (b + 1)) ⊕ V) : copyGatherVertex v = Sum.map π id v := by
    rcases v with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [copyGatherVertex_kept, Sum.map_inl, π, Fin.addCases_left]
      · simp only [copyGatherVertex_merged, Sum.map_inl, π, Fin.addCases_right]
    · rfl
  have hπ : Function.Surjective π := by
    intro k
    refine Fin.lastCases ⟨Fin.natAdd a 0, by simp [π]⟩ (fun j => ⟨Fin.castAdd (b + 1) j, ?_⟩) k
    simp only [π, Fin.addCases_left]
    rfl
  have hpins (pins : Fin (a + 1) → L ⊕ R) : copyGatherPins (b := b) pins = pins ∘ π := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [copyGatherPins, π]
    · simp [copyGatherPins, π]
  have := rowTensors_portMap B G (copyGatherGraph G) ⟨D.gatherCopyTail⟩ π hπ
    (fun e => hmap _) (fun e => hmap _) sort
  simpa only [hpins] using this

/-- Two row-shore pieces side by side, the second read in reverse. -/
theorem rowTensors_juxtaposeRev (B : Matrix L R K) {a c : ℕ} {f : (Fin a → L ⊕ R) → K}
    {g : (Fin c → L ⊕ R) → K} (hf : f ∈ rowTensors B a) (hg : g ∈ rowTensors B c) :
    (fun pins : Fin (a + c) → L ⊕ R =>
      f (fun i => pins (Fin.castAdd c i)) * g (fun j => pins (Fin.natAdd a j.rev))) ∈
        rowTensors B (a + c) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, sG, rfl⟩ := hf
  obtain ⟨W, F, _, _, H, ⟨T⟩, sH, rfl⟩ := hg
  let Ls := Sum.elim (fun _ : Fin (a + 0) => (0 : Fin 2)) sG ∘ splitBoundaryVertexEquiv
  let Rs := Sum.elim (fun _ : Fin (c + 0) => (0 : Fin 2)) sH ∘ splitBoundaryVertexEquiv
  let S := boundarySeamGraph (splitBoundaryGraph (a := a) (b := 0) G)
    (splitBoundaryGraph (a := c) (b := 0) H)
  have hsort : boundarySeamSort Ls Rs =
      Sum.elim (fun _ => (0 : Fin 2)) (fun v => boundarySeamSort Ls Rs (.inr v)) := by
    funext u
    rcases u with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [boundarySeamSort, Ls, Fin.addCases_left, Function.comp_apply]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
      · simp only [boundarySeamSort, Rs, Fin.addCases_right, Function.comp_apply]
        rw [splitBoundaryVertexEquiv_kept]
        rfl
    · rfl
  refine ⟨Fin 0 ⊕ (V ⊕ W), E ⊕ F, inferInstance, inferInstance, S,
    ⟨SplitBoundaryDrawing.joinOrderedSeam D T⟩, fun v => boundarySeamSort Ls Rs (.inr v), ?_⟩
  funext pins
  let x (i : Fin a) := pins (Fin.castAdd c i)
  let y (j : Fin c) := pins (Fin.natAdd a j.rev)
  have order : Fin.append x (y ∘ Fin.rev) = pins := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply, x, y, Fin.rev_rev]
  have read := typedBoundaryGraphValue_boundarySeam_all Ls Rs
    (splitBoundaryGraph (a := a) (b := 0) G) (splitBoundaryGraph (a := c) (b := 0) H)
    (fun _ => doubleTable B) (fun _ => doubleTable B) shoreOf (fun j => Fin.elim0 j) x y
  rw [order, hsort] at read
  have labels : (Sum.elim (fun _ : E => doubleTable B) (fun _ : F => doubleTable B)) =
      fun _ => doubleTable B := funext fun e => by rcases e with e | e <;> rfl
  rw [labels] at read
  rw [read, Fintype.sum_unique, splitTypedSeamValue_splitBoundaryGraph,
    splitTypedSeamValue_splitBoundaryGraph]
  congr 1 <;> congr 1 <;> funext i <;> rw [Fin.append_right_nil _ _ rfl] <;> rfl

/-- Pointwise products of row-shore two-mark tensors. -/
theorem rowTensors_mul (B : Matrix L R K) {f g : (Fin 2 → L ⊕ R) → K}
    (hf : f ∈ rowTensors B 2) (hg : g ∈ rowTensors B 2) :
    (fun x => f x * g x) ∈ rowTensors B 2 := by
  have h1 := rowTensors_juxtaposeRev B hf hg
  have h2 := rowTensors_rotate (a := 2) B h1
  have h3 := rowTensors_gather (a := 2) (b := 1) B h2
  have h4 := rowTensors_rotate (a := 1) B h3
  have h5 := rowTensors_gather (a := 1) (b := 1) B h4
  have h6 := rowTensors_reflect B h5
  convert h6 using 1
  funext x
  congr 1
  · congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- Pointwise powers of a two-mark row tensor are row tensors. -/
theorem rowTensors_pow (B : Matrix L R K) {f : (Fin 2 → L ⊕ R) → K} (hf : f ∈ rowTensors B 2) :
    ∀ j : ℕ, (fun x => f x ^ (j + 1)) ∈ rowTensors B 2
  | 0 => by simpa using hf
  | j + 1 => by
    have := rowTensors_mul B (rowTensors_pow B hf j) hf
    simpa only [← pow_succ] using this

/-- **Parallel powers, sorted mode**: holds for every edge and every `h`. -/
theorem sorted_powers (B : Matrix L R K) (h : ℕ) : SortedPowers B h := by
  rintro t ⟨V, E, _, _, G, hD, -, -, sort, rfl⟩ j
  have base : (fun x : Fin 2 → L ⊕ R => typedBoundaryGraphValue G (fun _ => doubleTable B)
      shoreOf (Sum.elim (fun _ => 0) sort) x) ∈ rowTensors B 2 :=
    ⟨V, E, inferInstance, inferInstance, G, hD, sort, rfl⟩
  refine ⟨_, rowTensors_pow B base j, ?_⟩
  funext x
  simp only [restrictRows, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

end Sorted

end SymPlGH.FiniteType
