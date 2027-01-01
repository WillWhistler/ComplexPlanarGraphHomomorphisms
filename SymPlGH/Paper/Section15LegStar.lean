module

public import SymPlGH.Paper.Section14SmallestGadgetDrawing
public import SymPlGH.Problem.Marked.MarkedSeamCurrent
public import SymPlGH.Problem.TwoSorted.TwoSortedPeriodicBundle
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins

/-!
# A star whose centre is a terminal

The star with one centre and `m` leaves, every edge repeated `w` times, as an ordered gadget
whose terminals are the centre followed by the leaves in order. All its vertices are
terminals and carry no weights, so its value at a colouring of the terminals is the product
of the entries of the edges, each to the power `w`. It is drawn on one page: the vertices on
the axis, the centre first, and the edges as nested arcs (`hasOrderedBoundary_of_arcs`); the
repetition keeps the ordered boundary. There is one star with the centre on the left side
and one with the centre on the right side.

Two such stars glued along their leaves give the bundles of Section 15 that move a weighted
terminal into the corner of a vertex (`Section15LegRelay`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.LegStar

open SymPlGH.Paper.Examples14
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

/-- A weighted value in which every vertex is pinned is the product of the entries of the
edges at the pinned colours. -/
theorem weightedEdgeTableValue_pinned {L R K : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    [DecidableEq R] [CommSemiring K] (g : GraphCode) (h : g.Valid) (A : Fin g.edges.length → L → R → K)
    (a : Fin g.leftVertices → L) (b : Fin g.rightVertices → R) :
    weightedEdgeTableValue g h A (fun v c => if c = a v then 1 else 0)
        (fun v c => if c = b v then 1 else 0) =
      ∏ e, A e (a ⟨(g.edges.get e).1, (h e).1⟩) (b ⟨(g.edges.get e).2, (h e).2⟩) := by
  unfold weightedEdgeTableValue
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ ne
      obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]))
    · simp
  · intro a' _ ne
    obtain ⟨v, hv⟩ := Function.ne_iff.mp ne
    apply Finset.sum_eq_zero
    intro b' _
    exact mul_eq_zero_of_left (mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]))) _
  · simp

/-! ## The graph with the centre on the left -/

/-- The star with one left centre and `m` right leaves, one edge to each leaf. -/
abbrev leftCode (m : ℕ) : GraphCode := ⟨1, m, List.ofFn fun k : Fin m => (0, k.val)⟩

/-- The edges of the star are numbered by its leaves. -/
def leftEdge (m : ℕ) : Fin (leftCode m).edges.length ≃ Fin m := finCongr List.length_ofFn

theorem leftCode_get (m : ℕ) (e : Fin (leftCode m).edges.length) :
    (leftCode m).edges.get e = (0, (leftEdge m e).val) := by
  rw [List.get_ofFn]
  rfl

theorem leftValid (m : ℕ) : (leftCode m).Valid := by
  intro e
  rw [leftCode_get]
  exact ⟨Nat.zero_lt_one, (leftEdge m e).isLt⟩

/-- The positions on the axis: the centre at `0`, the leaf `k` at `k + 1`. -/
def leftPos (m : ℕ) : ShoreVertices (leftCode m) → ℕ :=
  Sum.elim (fun _ => 0) (fun k => k.val + 1)

theorem leftPos_injective (m : ℕ) : Function.Injective (leftPos m) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) a b)
  · simp [leftPos] at h
  · simp [leftPos] at h
  · simp only [leftPos, Sum.elim_inr, Nat.add_right_cancel_iff] at h
    exact congrArg Sum.inr (Fin.ext h)

theorem leftArcStart (m : ℕ) (e : Fin (leftCode m).edges.length) :
    arcStart (leftCode m) (leftValid m) (leftPos m) e = 0 := rfl

theorem leftArcEnd (m : ℕ) (e : Fin (leftCode m).edges.length) :
    arcEnd (leftCode m) (leftValid m) (leftPos m) e = (leftEdge m e).val + 1 := by
  change ((leftCode m).edges.get e).2 + 1 = _
  rw [leftCode_get]

theorem leftArc_ne (m : ℕ) (e : Fin (leftCode m).edges.length) :
    arcStart (leftCode m) (leftValid m) (leftPos m) e ≠ arcEnd (leftCode m) (leftValid m) (leftPos m) e := by
  rw [leftArcStart, leftArcEnd]
  omega

theorem leftLaminar (m : ℕ) : ArcsLaminar (leftCode m) (leftValid m) (leftPos m) := by
  intro e f ne
  have distinct : (leftEdge m e).val ≠ (leftEdge m f).val := fun h =>
    ne ((leftEdge m).injective (Fin.ext h))
  simp only [arcLo, arcHi, leftArcStart, leftArcEnd]
  omega

/-- The terminals: the centre, then the leaves in order. -/
def leftPortMap (m : ℕ) : Fin (1 + m) → ShoreVertices (leftCode m) :=
  Fin.addCases (fun _ => Sum.inl 0) Sum.inr

theorem leftPos_port (m : ℕ) (i : Fin (1 + m)) : leftPos m (leftPortMap m i) = i.val := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [leftPortMap, Fin.addCases_left, leftPos, Sum.elim_inl, Fin.val_castAdd]
    omega
  · simp only [leftPortMap, Fin.addCases_right, leftPos, Sum.elim_inr, Fin.val_natAdd]
    omega

def leftPorts (m : ℕ) : Fin (1 + m) ↪ ShoreVertices (leftCode m) :=
  ⟨leftPortMap m, fun i j h => Fin.ext (by
    have read := congrArg (leftPos m) h
    rwa [leftPos_port, leftPos_port] at read)⟩

@[simp] theorem leftPorts_apply (m : ℕ) (i : Fin (1 + m)) : leftPorts m i = leftPortMap m i := rfl

/-- The one-page drawing of the star. -/
abbrev leftFrame (m : ℕ) : PlaneInput :=
  arcPlane (g := leftCode m) (h := leftValid m) (pos := leftPos m) (leftPos_injective m) (leftArc_ne m) (leftLaminar m)

theorem leftFrame_ordered (m : ℕ) : (leftFrame m).HasOrderedBoundary (leftPorts m) :=
  hasOrderedBoundary_of_arcs (g := leftCode m) (h := leftValid m) (pos := leftPos m) (leftPos_injective m)
    (leftArc_ne m) (leftLaminar m) (leftPorts m) (by
      intro i j lt
      change leftPos m (leftPortMap m i) < leftPos m (leftPortMap m j)
      rw [leftPos_port, leftPos_port]
      exact lt)

/-- The star with every edge repeated `w` times. -/
abbrev leftPlane (m w : ℕ) : PlaneInput := (leftFrame m).replicateEdgeOccurrences fun _ => w

theorem leftPlane_leftDegree (m w : ℕ) (v : Fin 1) : (leftPlane m w).val.leftDegree v = m * w := by
  change ((leftCode m).replicateEdgeOccurrences fun _ => w).leftDegree v = _
  rw [GraphCode.leftDegree_replicateEdgeOccurrences, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Finset.filter_true_of_mem (fun e _ => by rw [leftCode_get]; exact (Fin.fin_one_eq_zero v ▸ rfl)),
    Finset.card_univ, Fintype.card_fin]
  exact List.length_ofFn

theorem leftPlane_rightDegree (m w : ℕ) (k : Fin m) : (leftPlane m w).val.rightDegree k = w := by
  change ((leftCode m).replicateEdgeOccurrences fun _ => w).rightDegree k = _
  rw [GraphCode.rightDegree_replicateEdgeOccurrences, Finset.sum_filter, ← (leftEdge m).symm.sum_comp]
  simp [leftCode_get, leftEdge, Fin.val_inj]

/-- The word of sides of the star with a left centre. -/
def leftWord (m : ℕ) : Fin (1 + m) → Bool := Fin.append (fun _ : Fin 1 => false) (fun _ : Fin m => true)

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- The star with a left centre as an ordered gadget without weights. -/
def leftGadget (m w : ℕ) : ResidueBoundaryGadget R (leftWord m) where
  input := ⟨leftPlane m w, fun _ => [], fun _ => []⟩
  ports := leftPorts m
  typed i := by
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · change shoreSide (leftPortMap m (Fin.castAdd m j)) = leftWord m (Fin.castAdd m j)
      simp [leftPortMap, leftWord, shoreSide]
    · change shoreSide (leftPortMap m (Fin.natAdd 1 k)) = leftWord m (Fin.natAdd 1 k)
      simp [leftPortMap, leftWord, shoreSide]
  ordered := (leftFrame_ordered m).replicateEdgeOccurrences _ _
  legal := by
    constructor
    · intro v off
      exact (off ⟨Fin.castAdd m 0, by
        change leftPortMap m (Fin.castAdd m 0) = Sum.inl v
        simp only [leftPortMap, Fin.addCases_left]
        exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)⟩).elim
    · intro k off
      obtain ⟨k', rfl⟩ : ∃ k' : Fin m, k' = k := ⟨k, rfl⟩
      exact (off ⟨Fin.natAdd 1 k', by
        change leftPortMap m (Fin.natAdd 1 k') = Sum.inr k'
        simp only [leftPortMap, Fin.addCases_right]⟩).elim

/-- The entry of an edge from a left colour to a right colour, to the power `w`; zero at
colours of the wrong sides. -/
def leftEntry (P : Presentation l r) (w : ℕ) : Fin l ⊕ Fin r → Fin l ⊕ Fin r → P.field.K
  | .inl x, .inr y => P.block x y ^ w
  | _, _ => 0

/-- One at a left colour, zero at a right colour. -/
def leftIndicator (P : Presentation l r) : Fin l ⊕ Fin r → P.field.K
  | .inl _ => 1
  | .inr _ => 0

theorem leftGadget_ports_castAdd (m w : ℕ) (v : Fin 1) :
    Sum.inl v = (leftGadget R m w).ports (Fin.castAdd m 0) := by
  change Sum.inl v = leftPortMap m (Fin.castAdd m 0)
  simp only [leftPortMap, Fin.addCases_left]
  exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)

theorem leftGadget_ports_natAdd (m w : ℕ) (k : Fin m) :
    Sum.inr k = (leftGadget R m w).ports (Fin.natAdd 1 k) := by
  change Sum.inr k = leftPortMap m (Fin.natAdd 1 k)
  simp only [leftPortMap, Fin.addCases_right]

set_option backward.isDefEq.respectTransparency false in
/-- The value of the star at a colouring of its centre and leaves: the product of the
entries of its edges to the power `w`. -/
theorem leftGadget_tensor (m w : ℕ) (c : Fin l ⊕ Fin r) (z : Fin m → Fin l ⊕ Fin r) :
    (leftGadget R m w).tensor (Fin.append (fun _ => c) z) =
      leftIndicator P c * ∏ k, leftEntry P w c (z k) := by
  by_cases typed : ∃ x y, c = Sum.inl x ∧ z = Sum.inr ∘ y
  · obtain ⟨x, y, rfl, rfl⟩ := typed
    have good : ∀ i, shoreSide (Fin.append (fun _ : Fin 1 => (Sum.inl x : Fin l ⊕ Fin r))
        (Sum.inr ∘ y) i) = leftWord m i := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simp [leftWord, shoreSide]
      · simp [leftWord, shoreSide]
    have hl (v : Fin 1) : (portState (leftGadget R m w).ports (Fin.append (fun _ => (Sum.inl x : Fin l ⊕ Fin r))
        (Sum.inr ∘ y)) (Sum.inl v)).bind leftState = some x := by
      rw [leftGadget_ports_castAdd R m w v, portState_atPort]
      simp [leftState]
    have hr (k : Fin m) : (portState (leftGadget R m w).ports (Fin.append (fun _ => (Sum.inl x : Fin l ⊕ Fin r))
        (Sum.inr ∘ y)) (Sum.inr k)).bind rightState = some (y k) := by
      rw [leftGadget_ports_natAdd R m w k, portState_atPort]
      simp [rightState]
    change (if _ then (leftGadget R m w).input.pinnedValue _ _ else 0) = _
    rw [if_pos good]
    have eL : (fun v => pinnedMarkWeight P.leftFields.get ((leftGadget R m w).input.leftMarks v)
        ((portState (leftGadget R m w).ports (Fin.append (fun _ => (Sum.inl x : Fin l ⊕ Fin r))
          (Sum.inr ∘ y)) (Sum.inl v)).bind leftState)) = fun _ a => if a = x then (1 : P.field.K) else 0 := by
      funext v a
      obtain ⟨v', rfl⟩ : ∃ v' : Fin 1, v' = v := ⟨v, rfl⟩
      rw [hl v']
      simp [pinnedMarkWeight, leftGadget]
    have eR : (fun k => pinnedMarkWeight P.rightFields.get ((leftGadget R m w).input.rightMarks k)
        ((portState (leftGadget R m w).ports (Fin.append (fun _ => (Sum.inl x : Fin l ⊕ Fin r))
          (Sum.inr ∘ y)) (Sum.inr k)).bind rightState)) = fun k b => if b = y k then (1 : P.field.K) else 0 := by
      funext k b
      obtain ⟨k', rfl⟩ : ∃ k' : Fin m, k' = k := ⟨k, rfl⟩
      rw [hr k']
      simp [pinnedMarkWeight, leftGadget]
    refine (congrArg₂ (weightedEdgeTableValue (leftGadget R m w).input.graph.val
      (Classical.choose (leftGadget R m w).input.graph.property) (fun _ => P.block)) eL eR).trans ?_
    refine (weightedEdgeTableValue_replicateEdgeOccurrences (leftFrame m) (fun _ => w) P.block _ _).trans ?_
    refine (weightedEdgeTableValue_pinned (leftFrame m).val _ _ (fun _ => x) y).trans ?_
    simp only [leftIndicator, one_mul, leftEntry, Function.comp_apply]
    exact Fintype.prod_equiv (leftEdge m) _ _ (fun e =>
      congrArg (fun k => P.block x (y k) ^ w) (Fin.ext (congrArg Prod.snd (leftCode_get m e))))
  · have bad : ¬ ∀ i, shoreSide (Fin.append (fun _ : Fin 1 => c) z i) = leftWord m i := by
      intro all
      apply typed
      have side0 := all (Fin.castAdd m 0)
      simp only [Fin.append_left, leftWord] at side0
      rcases c with x | y
      · have right (k : Fin m) : ∃ b, z k = Sum.inr b := by
          have sidek := all (Fin.natAdd 1 k)
          simp only [Fin.append_right, leftWord] at sidek
          rcases hz : z k with a | b
          · rw [hz] at sidek
            simp [shoreSide] at sidek
          · exact ⟨b, rfl⟩
        exact ⟨x, fun k => Classical.choose (right k), rfl,
          funext fun k => Classical.choose_spec (right k)⟩
      · simp [shoreSide] at side0
    change (if _ then (leftGadget R m w).input.pinnedValue _ _ else 0) = _
    rw [ite_eq_right_iff.mpr (fun h => (bad h).elim)]
    rcases c with x | y
    · have : ∃ k, ∃ a, z k = Sum.inl a := by
        by_contra none
        push Not at none
        have right (k : Fin m) : ∃ b, z k = Sum.inr b := by
          rcases hz : z k with a | b
          · exact (none k a hz).elim
          · exact ⟨b, rfl⟩
        exact typed ⟨x, fun k => Classical.choose (right k), rfl,
          funext fun k => Classical.choose_spec (right k)⟩
      obtain ⟨k, a, hk⟩ := this
      symm
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, leftEntry])
    · simp [leftIndicator]

theorem leftGadget_current_centre (m w : ℕ) :
    (leftGadget R m w).portCurrent (Fin.castAdd m 0) = R.currentAt (m * w) [] [] := by
  change R.vertexCurrent _ ((leftGadget R m w).ports (Fin.castAdd m 0)) = _
  rw [← leftGadget_ports_castAdd R m w (0 : Fin 1)]
  change R.currentAt ((leftPlane m w).val.leftDegree (0 : Fin 1)) [] [] = _
  rw [leftPlane_leftDegree]

theorem leftGadget_current_leaf (m w : ℕ) (k : Fin m) :
    (leftGadget R m w).portCurrent (Fin.natAdd 1 k) = R.currentAt w [] [] := by
  change R.vertexCurrent _ ((leftGadget R m w).ports (Fin.natAdd 1 k)) = _
  rw [← leftGadget_ports_natAdd R m w k]
  change R.currentAt ((leftPlane m w).val.rightDegree k) [] [] = _
  rw [leftPlane_rightDegree]

theorem leftGadget_unmarked (m w : ℕ) : (leftGadget R m w).UnmarkedTerminals :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## The graph with the centre on the right -/

/-- The star with one right centre and `m` left leaves, one edge to each leaf. -/
abbrev rightCode (m : ℕ) : GraphCode := ⟨m, 1, List.ofFn fun k : Fin m => (k.val, 0)⟩

/-- The edges of the star are numbered by its leaves. -/
def rightEdge (m : ℕ) : Fin (rightCode m).edges.length ≃ Fin m := finCongr List.length_ofFn

theorem rightCode_get (m : ℕ) (e : Fin (rightCode m).edges.length) :
    (rightCode m).edges.get e = ((rightEdge m e).val, 0) := by
  rw [List.get_ofFn]
  rfl

theorem rightValid (m : ℕ) : (rightCode m).Valid := by
  intro e
  rw [rightCode_get]
  exact ⟨(rightEdge m e).isLt, Nat.zero_lt_one⟩

/-- The positions on the axis: the centre at `0`, the leaf `k` at `k + 1`. -/
def rightPos (m : ℕ) : ShoreVertices (rightCode m) → ℕ :=
  Sum.elim (fun k => k.val + 1) (fun _ => 0)

theorem rightPos_injective (m : ℕ) : Function.Injective (rightPos m) := by
  rintro (a | a) (b | b) h
  · simp only [rightPos, Sum.elim_inl, Nat.add_right_cancel_iff] at h
    exact congrArg Sum.inl (Fin.ext h)
  · simp [rightPos] at h
  · simp [rightPos] at h
  · exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) a b)

theorem rightArcStart (m : ℕ) (e : Fin (rightCode m).edges.length) :
    arcStart (rightCode m) (rightValid m) (rightPos m) e = (rightEdge m e).val + 1 := by
  change ((rightCode m).edges.get e).1 + 1 = _
  rw [rightCode_get]

theorem rightArcEnd (m : ℕ) (e : Fin (rightCode m).edges.length) :
    arcEnd (rightCode m) (rightValid m) (rightPos m) e = 0 := rfl

theorem rightArc_ne (m : ℕ) (e : Fin (rightCode m).edges.length) :
    arcStart (rightCode m) (rightValid m) (rightPos m) e ≠ arcEnd (rightCode m) (rightValid m) (rightPos m) e := by
  rw [rightArcStart, rightArcEnd]
  omega

theorem rightLaminar (m : ℕ) : ArcsLaminar (rightCode m) (rightValid m) (rightPos m) := by
  intro e f ne
  have distinct : (rightEdge m e).val ≠ (rightEdge m f).val := fun h =>
    ne ((rightEdge m).injective (Fin.ext h))
  simp only [arcLo, arcHi, rightArcStart, rightArcEnd]
  omega

/-- The terminals: the centre, then the leaves in order. -/
def rightPortMap (m : ℕ) : Fin (1 + m) → ShoreVertices (rightCode m) :=
  Fin.addCases (fun _ => Sum.inr 0) Sum.inl

theorem rightPos_port (m : ℕ) (i : Fin (1 + m)) : rightPos m (rightPortMap m i) = i.val := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [rightPortMap, Fin.addCases_left, rightPos, Sum.elim_inr, Fin.val_castAdd]
    omega
  · simp only [rightPortMap, Fin.addCases_right, rightPos, Sum.elim_inl, Fin.val_natAdd]
    omega

def rightPorts (m : ℕ) : Fin (1 + m) ↪ ShoreVertices (rightCode m) :=
  ⟨rightPortMap m, fun i j h => Fin.ext (by
    have read := congrArg (rightPos m) h
    rwa [rightPos_port, rightPos_port] at read)⟩

/-- The one-page drawing of the star. -/
abbrev rightFrame (m : ℕ) : PlaneInput :=
  arcPlane (g := rightCode m) (h := rightValid m) (pos := rightPos m) (rightPos_injective m)
    (rightArc_ne m) (rightLaminar m)

theorem rightFrame_ordered (m : ℕ) : (rightFrame m).HasOrderedBoundary (rightPorts m) :=
  hasOrderedBoundary_of_arcs (g := rightCode m) (h := rightValid m) (pos := rightPos m) (rightPos_injective m)
    (rightArc_ne m) (rightLaminar m) (rightPorts m) (by
      intro i j lt
      change rightPos m (rightPortMap m i) < rightPos m (rightPortMap m j)
      rw [rightPos_port, rightPos_port]
      exact lt)

/-- The star with every edge repeated `w` times. -/
abbrev rightPlane (m w : ℕ) : PlaneInput := (rightFrame m).replicateEdgeOccurrences fun _ => w

theorem rightPlane_rightDegree (m w : ℕ) (v : Fin 1) : (rightPlane m w).val.rightDegree v = m * w := by
  change ((rightCode m).replicateEdgeOccurrences fun _ => w).rightDegree v = _
  rw [GraphCode.rightDegree_replicateEdgeOccurrences, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Finset.filter_true_of_mem (fun e _ => by rw [rightCode_get]; exact (Fin.fin_one_eq_zero v ▸ rfl)),
    Finset.card_univ, Fintype.card_fin]
  exact List.length_ofFn

theorem rightPlane_leftDegree (m w : ℕ) (k : Fin m) : (rightPlane m w).val.leftDegree k = w := by
  change ((rightCode m).replicateEdgeOccurrences fun _ => w).leftDegree k = _
  rw [GraphCode.leftDegree_replicateEdgeOccurrences, Finset.sum_filter, ← (rightEdge m).symm.sum_comp]
  simp [rightCode_get, rightEdge, Fin.val_inj]

/-- The word of sides of the star with a right centre. -/
def rightWord (m : ℕ) : Fin (1 + m) → Bool := Fin.append (fun _ : Fin 1 => true) (fun _ : Fin m => false)

/-- The star with a right centre as an ordered gadget without weights. -/
def rightGadget (m w : ℕ) : ResidueBoundaryGadget R (rightWord m) where
  input := ⟨rightPlane m w, fun _ => [], fun _ => []⟩
  ports := rightPorts m
  typed i := by
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · change shoreSide (rightPortMap m (Fin.castAdd m j)) = rightWord m (Fin.castAdd m j)
      simp [rightPortMap, rightWord, shoreSide]
    · change shoreSide (rightPortMap m (Fin.natAdd 1 k)) = rightWord m (Fin.natAdd 1 k)
      simp [rightPortMap, rightWord, shoreSide]
  ordered := (rightFrame_ordered m).replicateEdgeOccurrences _ _
  legal := by
    constructor
    · intro k off
      obtain ⟨k', rfl⟩ : ∃ k' : Fin m, k' = k := ⟨k, rfl⟩
      exact (off ⟨Fin.natAdd 1 k', by
        change rightPortMap m (Fin.natAdd 1 k') = Sum.inl k'
        simp only [rightPortMap, Fin.addCases_right]⟩).elim
    · intro v off
      exact (off ⟨Fin.castAdd m 0, by
        change rightPortMap m (Fin.castAdd m 0) = Sum.inr v
        simp only [rightPortMap, Fin.addCases_left]
        exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) _ _)⟩).elim

/-- The entry of an edge from a right colour to a left colour, to the power `w`; zero at
colours of the wrong sides. -/
def rightEntry (P : Presentation l r) (w : ℕ) : Fin l ⊕ Fin r → Fin l ⊕ Fin r → P.field.K
  | .inr y, .inl x => P.block x y ^ w
  | _, _ => 0

/-- One at a right colour, zero at a left colour. -/
def rightIndicator (P : Presentation l r) : Fin l ⊕ Fin r → P.field.K
  | .inl _ => 0
  | .inr _ => 1

theorem rightGadget_ports_castAdd (m w : ℕ) (v : Fin 1) :
    Sum.inr v = (rightGadget R m w).ports (Fin.castAdd m 0) := by
  change Sum.inr v = rightPortMap m (Fin.castAdd m 0)
  simp only [rightPortMap, Fin.addCases_left]
  exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) _ _)

theorem rightGadget_ports_natAdd (m w : ℕ) (k : Fin m) :
    Sum.inl k = (rightGadget R m w).ports (Fin.natAdd 1 k) := by
  change Sum.inl k = rightPortMap m (Fin.natAdd 1 k)
  simp only [rightPortMap, Fin.addCases_right]

set_option backward.isDefEq.respectTransparency false in
/-- The value of the star at a colouring of its centre and leaves: the product of the
entries of its edges to the power `w`. -/
theorem rightGadget_tensor (m w : ℕ) (c : Fin l ⊕ Fin r) (z : Fin m → Fin l ⊕ Fin r) :
    (rightGadget R m w).tensor (Fin.append (fun _ => c) z) =
      rightIndicator P c * ∏ k, rightEntry P w c (z k) := by
  by_cases typed : ∃ y x, c = Sum.inr y ∧ z = Sum.inl ∘ x
  · obtain ⟨y, x, rfl, rfl⟩ := typed
    have good : ∀ i, shoreSide (Fin.append (fun _ : Fin 1 => (Sum.inr y : Fin l ⊕ Fin r))
        (Sum.inl ∘ x) i) = rightWord m i := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simp [rightWord, shoreSide]
      · simp [rightWord, shoreSide]
    have hr (v : Fin 1) : (portState (rightGadget R m w).ports (Fin.append (fun _ => (Sum.inr y : Fin l ⊕ Fin r))
        (Sum.inl ∘ x)) (Sum.inr v)).bind rightState = some y := by
      rw [rightGadget_ports_castAdd R m w v, portState_atPort]
      simp [rightState]
    have hl (k : Fin m) : (portState (rightGadget R m w).ports (Fin.append (fun _ => (Sum.inr y : Fin l ⊕ Fin r))
        (Sum.inl ∘ x)) (Sum.inl k)).bind leftState = some (x k) := by
      rw [rightGadget_ports_natAdd R m w k, portState_atPort]
      simp [leftState]
    change (if _ then (rightGadget R m w).input.pinnedValue _ _ else 0) = _
    rw [if_pos good]
    have eL : (fun k => pinnedMarkWeight P.leftFields.get ((rightGadget R m w).input.leftMarks k)
        ((portState (rightGadget R m w).ports (Fin.append (fun _ => (Sum.inr y : Fin l ⊕ Fin r))
          (Sum.inl ∘ x)) (Sum.inl k)).bind leftState)) = fun k a => if a = x k then (1 : P.field.K) else 0 := by
      funext k a
      obtain ⟨k', rfl⟩ : ∃ k' : Fin m, k' = k := ⟨k, rfl⟩
      rw [hl k']
      simp [pinnedMarkWeight, rightGadget]
    have eR : (fun v => pinnedMarkWeight P.rightFields.get ((rightGadget R m w).input.rightMarks v)
        ((portState (rightGadget R m w).ports (Fin.append (fun _ => (Sum.inr y : Fin l ⊕ Fin r))
          (Sum.inl ∘ x)) (Sum.inr v)).bind rightState)) = fun _ b => if b = y then (1 : P.field.K) else 0 := by
      funext v b
      obtain ⟨v', rfl⟩ : ∃ v' : Fin 1, v' = v := ⟨v, rfl⟩
      rw [hr v']
      simp [pinnedMarkWeight, rightGadget]
    refine (congrArg₂ (weightedEdgeTableValue (rightGadget R m w).input.graph.val
      (Classical.choose (rightGadget R m w).input.graph.property) (fun _ => P.block)) eL eR).trans ?_
    refine (weightedEdgeTableValue_replicateEdgeOccurrences (rightFrame m) (fun _ => w) P.block _ _).trans ?_
    refine (weightedEdgeTableValue_pinned (rightFrame m).val _ _ x (fun _ => y)).trans ?_
    simp only [rightIndicator, one_mul, rightEntry, Function.comp_apply]
    exact Fintype.prod_equiv (rightEdge m) _ _ (fun e =>
      congrArg (fun k => P.block (x k) y ^ w) (Fin.ext (congrArg Prod.fst (rightCode_get m e))))
  · have bad : ¬ ∀ i, shoreSide (Fin.append (fun _ : Fin 1 => c) z i) = rightWord m i := by
      intro all
      apply typed
      have side0 := all (Fin.castAdd m 0)
      simp only [Fin.append_left, rightWord] at side0
      rcases c with x | y
      · simp [shoreSide] at side0
      · have left (k : Fin m) : ∃ a, z k = Sum.inl a := by
          have sidek := all (Fin.natAdd 1 k)
          simp only [Fin.append_right, rightWord] at sidek
          rcases hz : z k with a | b
          · exact ⟨a, rfl⟩
          · rw [hz] at sidek
            simp [shoreSide] at sidek
        exact ⟨y, fun k => Classical.choose (left k), rfl,
          funext fun k => Classical.choose_spec (left k)⟩
    change (if _ then (rightGadget R m w).input.pinnedValue _ _ else 0) = _
    rw [ite_eq_right_iff.mpr (fun h => (bad h).elim)]
    rcases c with x | y
    · simp [rightIndicator]
    · have : ∃ k, ∃ b, z k = Sum.inr b := by
        by_contra none
        push Not at none
        have left (k : Fin m) : ∃ a, z k = Sum.inl a := by
          rcases hz : z k with a | b
          · exact ⟨a, rfl⟩
          · exact (none k b hz).elim
        exact typed ⟨y, fun k => Classical.choose (left k), rfl,
          funext fun k => Classical.choose_spec (left k)⟩
      obtain ⟨k, b, hk⟩ := this
      symm
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, rightEntry])

theorem rightGadget_current_centre (m w : ℕ) :
    (rightGadget R m w).portCurrent (Fin.castAdd m 0) = R.currentAt (m * w) [] [] := by
  change R.vertexCurrent _ ((rightGadget R m w).ports (Fin.castAdd m 0)) = _
  rw [← rightGadget_ports_castAdd R m w (0 : Fin 1)]
  change R.currentAt ((rightPlane m w).val.rightDegree (0 : Fin 1)) [] [] = _
  rw [rightPlane_rightDegree]

theorem rightGadget_current_leaf (m w : ℕ) (k : Fin m) :
    (rightGadget R m w).portCurrent (Fin.natAdd 1 k) = R.currentAt w [] [] := by
  change R.vertexCurrent _ ((rightGadget R m w).ports (Fin.natAdd 1 k)) = _
  rw [← rightGadget_ports_natAdd R m w k]
  change R.currentAt ((rightPlane m w).val.leftDegree k) [] [] = _
  rw [rightPlane_leftDegree]

theorem rightGadget_unmarked (m w : ℕ) : (rightGadget R m w).UnmarkedTerminals :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end SymPlGH.TwoSorted.LegStar
