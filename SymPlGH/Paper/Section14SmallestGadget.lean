module

public import SymPlGH.Paper.Section14SmallestGadgetDrawing
public import SymPlGH.Paper.Section14SmallestGadgetPhases
public import SymPlGH.Problem.Native.NativeChannelChoiProjection

/-!
# The channel of the weight of the smallest instance as a native plane gadget

For the instance `C = (i^{xy})` on `ℤ/4` with sides and the weight `f = i^{x²}`
(`EvenWeights.evenWeightsPresentation`, `EvenWeights.evenWeightsPalette`), Step 5 of the proof of
Lemma 14.13 with `a = 3`, `b = 1` gives the family of matrices

  `V_y(x, z) = (1/4) Σ_k f(k) C³(x, k) C̄(z, k) C̄³(x, y) C(z, y)`,

the value of a four-cycle with the weight at the vertex `k` and the terminal `y` opposite, and the
channel `Φ(Y) = (1/4) Σ_y V_y Y V_y^*`. Its matrix on the colour wire of a shore,
`Φ((a,b),(c,d)) = (1/4) Σ_y V_y(a,c) V̄_y(b,d)`, is the value of two such four-cycles sharing the
vertex `y`: one on the colours `a, c` with the weight at `k`, one, conjugated, on the colours `b, d`
with the conjugate weight at `k'`. The conjugates are written with the period: `C̄ = C⁷`,
`C̄³ = C⁵`, `f̄ = f³` (three marks of the field), so that every vertex obeys the residue law and
every terminal has the degree `8`.

As a native gadget (`channelOperator`): an official graph with the four terminals on the shore, in
the contour order `d, c, a, b` of an operator with the input `(c, d)` and the output `(a, b)`, and
the three vertices `k, y, k'` on the other shore; the eight edges of the two four-cycles carry the
multiplicities `3, 7, 5, 1` and `5, 1, 3, 7`. Its drawing puts the terminals at `0, 2, 4, 6` and
`k, y, k'` at `3, 5, 7` on the axis, with one-page arcs. The adjoint channel
`Φ^*(Y) = (1/4) Σ_y V_y^* Y V_y` is the same graph with the multiplicities `1, 5, 7, 3`, `7, 3, 1, 5`
and the marks exchanged (`channelOperatorStar`).

Their tables at the colours `(a, b)`, `(c, d)` of the shore are `32 [a + c = b + d, a + c even]`
(`table_channelOperator`, `table_channelOperatorStar`), from the three sums of
`Section14SmallestGadgetPhases`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Examples14

open SymPlGH.TwoSorted SymPlGH.Paper.EvenWeights SymPlGH.Paper.OrderEight

/-! ### Pinned values with every vertex of one shore pinned -/

section Pinned

variable {l r : ℕ} {P : Presentation l r}

theorem pinnedMarkWeight_some {V F K : Type*} [DecidableEq V] [MulZeroOneClass K] (read : F → V → K)
    (a c : V) : pinnedMarkWeight read [] (some a) c = if c = a then 1 else 0 := by
  unfold pinnedMarkWeight
  simp

theorem pinnedMarkWeight_none {V F K : Type*} [DecidableEq V] [MulZeroOneClass K] (read : F → V → K)
    (marks : List F) (c : V) :
    pinnedMarkWeight read marks none c = (marks.map fun mark => read mark c).prod := by
  unfold pinnedMarkWeight
  simp

/-- The pinned value of a replicated input with every left vertex pinned and unmarked. -/
theorem pinnedValue_replicate_leftPinned (input : FieldedInput P)
    (count : Fin input.graph.val.edges.length → ℕ) (hm : ∀ v, input.leftMarks v = [])
    (x : Fin input.graph.val.leftVertices → Fin l) :
    (input.replicateEdgeOccurrences count).pinnedValue (fun v => some (x v)) (fun _ => none) =
      ∑ right : Fin input.graph.val.rightVertices → Fin r,
        (∏ e : Fin input.graph.val.edges.length,
          P.block (x ⟨(input.graph.val.edges.get e).1, (Classical.choose input.graph.property e).1⟩)
            (right ⟨(input.graph.val.edges.get e).2, (Classical.choose input.graph.property e).2⟩) ^ count e) *
        ∏ v, ((input.rightMarks v).map fun mark => P.rightFields.get mark (right v)).prod := by
  classical
  unfold FieldedInput.pinnedValue
  refine (weightedEdgeTableValue_replicateEdgeOccurrences input.graph count P.block _ _).trans ?_
  unfold weightedEdgeTableValue
  rw [Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro right _
    change _ * (∏ v, pinnedMarkWeight _ (input.leftMarks v) (some (x v)) (x v)) *
      (∏ v, pinnedMarkWeight _ (input.rightMarks v) none (right v)) = _
    simp only [hm, pinnedMarkWeight_some, ↓reduceIte, Finset.prod_const_one, mul_one,
      pinnedMarkWeight_none]
  · intro left _ ne
    apply Finset.sum_eq_zero
    intro right _
    obtain ⟨v, hv⟩ : ∃ v, left v ≠ x v := by
      by_contra! all
      exact ne (funext all)
    change _ * (∏ w, pinnedMarkWeight _ (input.leftMarks w) (some (x w)) (left w)) * _ = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hm, pinnedMarkWeight_some]; exact ite_eq_right_iff.mpr fun h => absurd h hv),
      mul_zero, zero_mul]
  · simp

/-- The pinned value of a replicated input with every right vertex pinned and unmarked. -/
theorem pinnedValue_replicate_rightPinned (input : FieldedInput P)
    (count : Fin input.graph.val.edges.length → ℕ) (hm : ∀ v, input.rightMarks v = [])
    (y : Fin input.graph.val.rightVertices → Fin r) :
    (input.replicateEdgeOccurrences count).pinnedValue (fun _ => none) (fun v => some (y v)) =
      ∑ left : Fin input.graph.val.leftVertices → Fin l,
        (∏ e : Fin input.graph.val.edges.length,
          P.block (left ⟨(input.graph.val.edges.get e).1, (Classical.choose input.graph.property e).1⟩)
            (y ⟨(input.graph.val.edges.get e).2, (Classical.choose input.graph.property e).2⟩) ^ count e) *
        ∏ v, ((input.leftMarks v).map fun mark => P.leftFields.get mark (left v)).prod := by
  classical
  unfold FieldedInput.pinnedValue
  refine (weightedEdgeTableValue_replicateEdgeOccurrences input.graph count P.block _ _).trans ?_
  unfold weightedEdgeTableValue
  apply Finset.sum_congr rfl
  intro left _
  rw [Finset.sum_eq_single y]
  · change _ * (∏ v, pinnedMarkWeight _ (input.leftMarks v) none (left v)) *
      (∏ v, pinnedMarkWeight _ (input.rightMarks v) (some (y v)) (y v)) = _
    simp only [hm, pinnedMarkWeight_some, ↓reduceIte, Finset.prod_const_one, mul_one,
      pinnedMarkWeight_none]
  · intro right _ ne
    obtain ⟨v, hv⟩ : ∃ v, right v ≠ y v := by
      by_contra! all
      exact ne (funext all)
    change _ * (∏ w, pinnedMarkWeight _ (input.rightMarks w) (some (y w)) (right w)) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hm, pinnedMarkWeight_some]; exact ite_eq_right_iff.mpr fun h => absurd h hv),
      mul_zero]
  · simp

end Pinned

/-! ### The graphs and their drawings -/

/-- The two four-cycles with the terminals on the left shore: left vertices `d, c, a, b`
(`0, 1, 2, 3`), right vertices `k, y, k'` (`0, 1, 2`); the edges `a k, c k, a y, c y` of the first
four-cycle and `b k', d k', b y, d y` of the second. -/
def codeL : GraphCode where
  leftVertices := 4
  rightVertices := 3
  edges := [(2, 0), (1, 0), (2, 1), (1, 1), (3, 2), (0, 2), (3, 1), (0, 1)]

/-- The same two four-cycles with the terminals on the right shore. -/
def codeR : GraphCode where
  leftVertices := 3
  rightVertices := 4
  edges := [(0, 2), (0, 1), (1, 2), (1, 1), (2, 3), (2, 0), (1, 3), (1, 0)]

theorem codeL_valid : codeL.Valid := by
  intro e
  fin_cases e <;> decide

theorem codeR_valid : codeR.Valid := by
  intro e
  fin_cases e <;> decide

/-- The positions on the axis: the terminals at `0, 2, 4, 6`, the vertices `k, y, k'` at `3, 5, 7`. -/
def posL : ShoreVertices codeL → ℕ := Sum.elim (fun i => 2 * i.val) (fun j => ![3, 5, 7] j)

/-- The positions on the axis, terminals on the right shore. -/
def posR : ShoreVertices codeR → ℕ := Sum.elim (fun j => ![3, 5, 7] j) (fun i => 2 * i.val)

theorem posL_injective : Function.Injective posL := by decide

theorem posR_injective : Function.Injective posR := by decide

theorem posL_ends : ∀ e, arcStart codeL codeL_valid posL e ≠ arcEnd codeL codeL_valid posL e := by
  decide

theorem posR_ends : ∀ e, arcStart codeR codeR_valid posR e ≠ arcEnd codeR codeR_valid posR e := by
  decide

theorem posL_laminar : ArcsLaminar codeL codeL_valid posL := by
  unfold ArcsLaminar
  decide

theorem posR_laminar : ArcsLaminar codeR codeR_valid posR := by
  unfold ArcsLaminar
  decide

/-- The plane graph with the terminals on the left shore. -/
def planeL : PlaneInput := arcPlane posL_injective posL_ends posL_laminar

/-- The plane graph with the terminals on the right shore. -/
def planeR : PlaneInput := arcPlane posR_injective posR_ends posR_laminar

/-- The four terminals on the left shore, in their order. -/
def portsL : Fin 4 ↪ ShoreVertices planeL.val := ⟨fun i => .inl i, Sum.inl_injective⟩

/-- The four terminals on the right shore, in their order. -/
def portsR : Fin 4 ↪ ShoreVertices planeR.val := ⟨fun i => .inr i, Sum.inr_injective⟩

theorem planeL_ordered : planeL.HasOrderedBoundary portsL :=
  hasOrderedBoundary_of_arcs posL_injective posL_ends posL_laminar portsL (by
    intro i j h
    change 2 * i.val < 2 * j.val
    have : i.val < j.val := h
    omega)

theorem planeR_ordered : planeR.HasOrderedBoundary portsR :=
  hasOrderedBoundary_of_arcs posR_injective posR_ends posR_laminar portsR (by
    intro i j h
    change 2 * i.val < 2 * j.val
    have : i.val < j.val := h
    omega)

/-! ### The fielded inputs and the gadgets -/

/-- The field `i^{x²}`, the only field of either shore. -/
def theField : Fin evenWeightsPresentation.leftFields.length := ⟨0, by decide⟩

/-- The field `i^{x²}` on the right shore. -/
def theFieldR : Fin evenWeightsPresentation.rightFields.length := ⟨0, by decide⟩

/-- The two four-cycles with the terminals on the left shore, the multiplicities `count` of the eight
edges and `marks j` copies of the field at the vertex `j` of `k, y, k'`. -/
def inputL (count : Fin codeL.edges.length → ℕ) (marks : Fin 3 → ℕ) : FieldedInput evenWeightsPresentation :=
  FieldedInput.replicateEdgeOccurrences
    ⟨planeL, fun _ => [], fun j => List.replicate (marks j) theFieldR⟩ count

/-- The two four-cycles with the terminals on the right shore. -/
def inputR (count : Fin codeR.edges.length → ℕ) (marks : Fin 3 → ℕ) : FieldedInput evenWeightsPresentation :=
  FieldedInput.replicateEdgeOccurrences
    ⟨planeR, fun j => List.replicate (marks j) theField, fun _ => []⟩ count

/-- The multiplicities of the edges of the channel `Φ`: `C³(a,k)`, `C̄(c,k) = C⁷`, `C̄³(a,y) = C⁵`,
`C(c,y)`, and conjugated, `C̄³(b,k') = C⁵`, `C(d,k')`, `C³(b,y)`, `C̄(d,y) = C⁷`. -/
def phiCount : Fin 8 → ℕ := ![3, 7, 5, 1, 5, 1, 3, 7]

/-- The marks of `Φ`: the weight `f` at `k`, its conjugate `f³` at `k'`. -/
def phiMarks : Fin 3 → ℕ := ![1, 0, 3]

/-- The multiplicities of the edges of the adjoint channel `Φ^*`, the conjugate family on `c, a` and
the family on `d, b`. -/
def phiStarCount : Fin 8 → ℕ := ![1, 5, 7, 3, 7, 3, 1, 5]

/-- The marks of `Φ^*`. -/
def phiStarMarks : Fin 3 → ℕ := ![3, 0, 1]

/-- The word of the contour of a four-port operator on one shore. -/
abbrev channelContour (side : Bool) : Fin (2 + 2) → Bool :=
  operatorContour (MarkedRectangularOperator.neutralChannelWord side)
    (MarkedRectangularOperator.neutralChannelWord side)

theorem channelContour_eq (side : Bool) (i : Fin (2 + 2)) : channelContour side i = side := by
  fin_cases i <;> rfl

/-- The degree laws of a choice of multiplicities and marks, terminals on the left shore: the
vertices `k, y, k'` obey the residue law, the terminals have the degree `8`. -/
def LegalCounts (count : Fin codeL.edges.length → ℕ) (marks : Fin 3 → ℕ) : Prop :=
  (∀ j : Fin 3, (2 * marks j) % 8 =
      (∑ e ∈ Finset.univ.filter (fun e : Fin codeL.edges.length => (codeL.edges.get e).2 = j.val), count e) % 8) ∧
    ∀ i : Fin 4, (∑ e ∈ Finset.univ.filter (fun e : Fin codeL.edges.length => (codeL.edges.get e).1 = i.val),
      count e) = 8

/-- The same degree laws read on the code with the terminals on the right shore. -/
def LegalCountsR (count : Fin codeR.edges.length → ℕ) (marks : Fin 3 → ℕ) : Prop :=
  (∀ j : Fin 3, (2 * marks j) % 8 =
      (∑ e ∈ Finset.univ.filter (fun e : Fin codeR.edges.length => (codeR.edges.get e).1 = j.val), count e) % 8) ∧
    ∀ i : Fin 4, (∑ e ∈ Finset.univ.filter (fun e : Fin codeR.edges.length => (codeR.edges.get e).2 = i.val),
      count e) = 8

theorem phi_legal : LegalCounts phiCount phiMarks := by
  unfold LegalCounts; decide

theorem phiStar_legal : LegalCounts phiStarCount phiStarMarks := by
  unfold LegalCounts; decide

theorem phi_legalR : LegalCountsR phiCount phiMarks := by
  unfold LegalCountsR; decide

theorem phiStar_legalR : LegalCountsR phiStarCount phiStarMarks := by
  unfold LegalCountsR; decide

theorem sum_replicate_grade (n : ℕ) :
    ((List.replicate n theFieldR).map evenWeightsPalette.right_grade).sum = 2 * n := by
  rw [List.map_replicate, List.sum_replicate, smul_eq_mul, mul_comm]; rfl

theorem sum_replicate_gradeL (n : ℕ) :
    ((List.replicate n theField).map evenWeightsPalette.left_grade).sum = 2 * n := by
  rw [List.map_replicate, List.sum_replicate, smul_eq_mul, mul_comm]; rfl

/-- The gadget with the terminals on the left shore. -/
def gadgetL (count : Fin codeL.edges.length → ℕ) (marks : Fin 3 → ℕ) (legal : LegalCounts count marks) :
    ResidueBoundaryGadget evenWeightsPalette (channelContour false) where
  input := inputL count marks
  ports := portsL
  typed i := (channelContour_eq false i).symm
  ordered := planeL_ordered.replicateEdgeOccurrences planeL count
  legal := by
    refine ⟨fun v hv => absurd ⟨v, rfl⟩ hv, fun (v : Fin 3) _ => ?_⟩
    have d := GraphCode.rightDegree_replicateEdgeOccurrences codeL count v
    have m := sum_replicate_grade (marks v)
    exact (congrArg (· % 8) m).trans ((legal.1 v).trans (congrArg (· % 8) d.symm))

/-- The gadget with the terminals on the right shore. -/
def gadgetR (count : Fin codeR.edges.length → ℕ) (marks : Fin 3 → ℕ) (legal : LegalCountsR count marks) :
    ResidueBoundaryGadget evenWeightsPalette (channelContour true) where
  input := inputR count marks
  ports := portsR
  typed i := (channelContour_eq true i).symm
  ordered := planeR_ordered.replicateEdgeOccurrences planeR count
  legal := by
    refine ⟨fun (v : Fin 3) _ => ?_, fun v hv => absurd ⟨v, rfl⟩ hv⟩
    have d := GraphCode.leftDegree_replicateEdgeOccurrences codeR count v
    have m := sum_replicate_gradeL (marks v)
    exact (congrArg (· % 8) m).trans ((legal.1 v).trans (congrArg (· % 8) d.symm))

theorem gadgetL_current (count : Fin codeL.edges.length → ℕ) (marks : Fin 3 → ℕ) (legal : LegalCounts count marks)
    (i : Fin (2 + 2)) : evenWeightsPalette.CurrentNeutral false ((gadgetL count marks legal).portCurrent i) := by
  unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
    ResiduePalette.CurrentNeutral
  have d : (codeL.replicateEdgeOccurrences count).leftDegree (i : Fin 4) = 8 :=
    (GraphCode.leftDegree_replicateEdgeOccurrences codeL count i).trans (legal.2 i)
  change ((((codeL.replicateEdgeOccurrences count).leftDegree (i : Fin 4) : ℕ) : ZMod 8) -
    (([] : List (Fin 1)).map evenWeightsPalette.left_grade).sum) = 0
  rw [d]
  rfl

theorem gadgetR_current (count : Fin codeR.edges.length → ℕ) (marks : Fin 3 → ℕ) (legal : LegalCountsR count marks)
    (i : Fin (2 + 2)) : evenWeightsPalette.CurrentNeutral true ((gadgetR count marks legal).portCurrent i) := by
  unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
    ResiduePalette.CurrentNeutral
  have d : (codeR.replicateEdgeOccurrences count).rightDegree (i : Fin 4) = 8 :=
    (GraphCode.rightDegree_replicateEdgeOccurrences codeR count i).trans (legal.2 i)
  change ((((codeR.replicateEdgeOccurrences count).rightDegree (i : Fin 4) : ℕ) : ZMod 8) -
    (([] : List (Fin 1)).map evenWeightsPalette.right_grade).sum) = 0
  rw [d]
  rfl

end SymPlGH.Paper.Examples14
