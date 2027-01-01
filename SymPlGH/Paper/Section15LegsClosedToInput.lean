module

public import SymPlGH.Paper.Section15LegsClosedRecords

/-!
# The instance of a closed diagram, explicitly

For a closed diagram the vertices of its gadget are numbered and its edges are listed
explicitly: on the left the copying tensors, the weights, the middles of the left wires and the
bundles of the ends of the right wires; on the right the copying tensors, the weights, the edges,
the middles of the right wires and the bundles of the ends of the left wires. The number of each
vertex and the list of the edges are then read off the record of the diagram.

* `LegShape.closedLeftEquiv`, `LegShape.closedRightEquiv`: the numberings;
* `LegShape.closedEdgeList`, `LegShape.coe_closedEdgeList`: the list of the edges of the gadget;
* `closedLeftRows`, `closedRightRows`, `closedLeftEndNum`, `closedRightEndNum`: the rows of
  weights and the numbered edges, from the record of a diagram;
* `ClosedLegDiagram.closedInput`, `ClosedLegDiagram.closedInput_record`,
  `ClosedLegDiagram.closedInput_value`: the instance of a closed diagram, its record, and its
  value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH PlanarCounting.Statement
open SymPlGH.TwoSorted.LegRelay
open scoped BigOperators

/-! ### Lists and multisets -/

theorem coe_flatMap_sum {α β : Type*} (l : List α) (f : α → List β) :
    ((l.flatMap f : List β) : Multiset β) = (l.map fun x => ((f x : List β) : Multiset β)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ← Multiset.coe_add, ih]

theorem sum_flatMap_list {α A : Type*} [AddMonoid A] (l : List α) (g : α → List A) :
    (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem coe_finRange_flatMap {β : Type*} {n : ℕ} (f : Fin n → List β) :
    (((List.finRange n).flatMap f : List β) : Multiset β) = ∑ j, ((f j : List β) : Multiset β) := by
  rw [coe_flatMap_sum, Fin.sum_univ_def]

theorem coe_replicate_nsmul {β : Type*} (k : ℕ) (x : β) :
    ((List.replicate k x : List β) : Multiset β) = k • ({x} : Multiset β) := by
  rw [Multiset.coe_replicate, Multiset.nsmul_singleton]

theorem ofFn_sum_split {α : Type*} {m n : ℕ} (f : Fin (m + n) → α) :
    List.ofFn f = List.ofFn (fun i => f (finSumFinEquiv (.inl i))) ++ List.ofFn (fun j => f (finSumFinEquiv (.inr j))) := by
  rw [List.ofFn_add]
  rfl

namespace LegShape

variable {l r : ℕ} {P : Presentation l r} {T : ℕ} (S : LegShape P T (Fin.elim0 : Fin 0 → Bool))

instance closedTermL_isEmpty : IsEmpty (TermL (Fin.elim0 : Fin 0 → Bool)) := ⟨fun i => i.1.elim0⟩
instance closedTermR_isEmpty : IsEmpty (TermR (Fin.elim0 : Fin 0 → Bool)) := ⟨fun i => i.1.elim0⟩

/-! ### The numberings -/

/-- The number of the main left vertices: copying tensors, weights, middles of wires. -/
abbrev closedLeftMainCount : ℕ := S.leftCopies + S.leftWeightCount + S.leftWireCount

/-- The number of the main right vertices: copying tensors, weights, edges, middles of wires. -/
abbrev closedRightMainCount : ℕ := S.rightCopies + (S.rightWeightCount + S.edges) + S.rightWireCount

/-- The number of the left vertices of the gadget. -/
abbrev closedLeftCount : ℕ := S.closedLeftMainCount + S.rightWireCount * 2 * T

/-- The number of the right vertices of the gadget. -/
abbrev closedRightCount : ℕ := S.closedRightMainCount + S.leftWireCount * 2 * T

/-- The numbering of the main left vertices. -/
def closedLeftMainEquiv : S.LMain ≃ Fin S.closedLeftMainCount :=
  (Equiv.emptySum _ _).trans ((finSumFinEquiv.sumCongr (Equiv.sumEmpty _ _)).trans finSumFinEquiv)

/-- The numbering of the main right vertices. -/
def closedRightMainEquiv : S.RMain ≃ Fin S.closedRightMainCount :=
  (Equiv.emptySum _ _).trans
    ((((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv).sumCongr (Equiv.sumEmpty _ _) |>.trans
      finSumFinEquiv)

/-- The numbering of the bundles at the ends of the wires: the bundle `j` at the end `β` of the
wire `w` is `j + T (β + 2 w)`. -/
def closedSlotEquiv {X : Type} {m : ℕ} (eX : X ≃ Fin m) : (X × Bool) × Fin T ≃ Fin (m * 2 * T) :=
  (((eX.prodCongr finTwoEquiv.symm).trans finProdFinEquiv).prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- **The numbering of the left vertices of the gadget of a closed diagram.** -/
def closedLeftEquiv : S.LV ≃ Fin S.closedLeftCount :=
  (S.closedLeftMainEquiv.sumCongr (closedSlotEquiv (Equiv.sumEmpty _ _))).trans finSumFinEquiv

/-- **The numbering of the right vertices of the gadget of a closed diagram.** -/
def closedRightEquiv : S.RV ≃ Fin S.closedRightCount :=
  (S.closedRightMainEquiv.sumCongr (closedSlotEquiv (Equiv.sumEmpty _ _))).trans finSumFinEquiv

theorem closedSlotEquiv_val {X : Type} {m : ℕ} (eX : X ≃ Fin m) (x : X) (β : Bool) (j : Fin T) :
    ((closedSlotEquiv (T := T) eX ((x, β), j)) : ℕ) = j + T * (β.toNat + 2 * eX x) := by
  cases β <;> simp [closedSlotEquiv, finTwoEquiv]

@[simp] theorem closedLeft_copy (i : Fin S.leftCopies) :
    ((S.closedLeftEquiv (.inl (.inr (.inl (.inl i))))) : ℕ) = i := by
  simp [closedLeftEquiv, closedLeftMainEquiv]

@[simp] theorem closedLeft_weight (j : Fin S.leftWeightCount) :
    ((S.closedLeftEquiv (.inl (.inr (.inl (.inr j))))) : ℕ) = S.leftCopies + j := by
  simp [closedLeftEquiv, closedLeftMainEquiv]

@[simp] theorem closedLeft_mid (w : Fin S.leftWireCount) :
    ((S.closedLeftEquiv (.inl (.inr (.inr (.inl w))))) : ℕ) = S.leftCopies + S.leftWeightCount + w := by
  simp [closedLeftEquiv, closedLeftMainEquiv]

@[simp] theorem closedLeft_slot (w : Fin S.rightWireCount) (β : Bool) (j : Fin T) :
    ((S.closedLeftEquiv (.inr ((.inl w, β), j))) : ℕ) = S.closedLeftMainCount + (j + T * (β.toNat + 2 * w)) := by
  simp only [closedLeftEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
    Fin.val_natAdd, closedSlotEquiv_val]
  rfl

@[simp] theorem closedRight_copy (i : Fin S.rightCopies) :
    ((S.closedRightEquiv (.inl (.inr (.inl (.inl i))))) : ℕ) = i := by
  simp [closedRightEquiv, closedRightMainEquiv]

@[simp] theorem closedRight_weight (j : Fin S.rightWeightCount) :
    ((S.closedRightEquiv (.inl (.inr (.inl (.inr (.inl j)))))) : ℕ) = S.rightCopies + j := by
  simp [closedRightEquiv, closedRightMainEquiv]

@[simp] theorem closedRight_edge (k : Fin S.edges) :
    ((S.closedRightEquiv (.inl (.inr (.inl (.inr (.inr k)))))) : ℕ) = S.rightCopies + (S.rightWeightCount + k) := by
  simp [closedRightEquiv, closedRightMainEquiv]

@[simp] theorem closedRight_mid (w : Fin S.rightWireCount) :
    ((S.closedRightEquiv (.inl (.inr (.inr (.inl w))))) : ℕ) =
      S.rightCopies + (S.rightWeightCount + S.edges) + w := by
  simp [closedRightEquiv, closedRightMainEquiv]

@[simp] theorem closedRight_slot (w : Fin S.leftWireCount) (β : Bool) (j : Fin T) :
    ((S.closedRightEquiv (.inr ((.inl w, β), j))) : ℕ) = S.closedRightMainCount + (j + T * (β.toNat + 2 * w)) := by
  simp only [closedRightEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
    Fin.val_natAdd, closedSlotEquiv_val]
  rfl

/-! ### The list of the edges -/

variable (positive : 0 < T)

/-- The ends of the left wires, wire after wire. -/
def closedLeftEnds : List (S.LL × Bool) :=
  (List.finRange S.leftWireCount).flatMap fun w => [(.inl w, false), (.inl w, true)]

/-- The ends of the right wires, wire after wire. -/
def closedRightEnds : List (S.RL × Bool) :=
  (List.finRange S.rightWireCount).flatMap fun w => [(.inl w, false), (.inl w, true)]

/-- The edges of the gadget at an end of a left wire, as a list. -/
def closedLeftEndList (d : S.LL × Bool) : List (S.LV × S.RV) :=
  (if S.leftRelay d then [] else [(.inl (S.leftMid d.1), S.leftFar positive d)]) ++
    (List.finRange T).flatMap fun j =>
      List.replicate (S.leftNearMult Fin.elim0 d j) (.inl (S.leftNear d), .inr (d, j)) ++
        List.replicate (S.leftMidMult Fin.elim0 d j) (.inl (S.leftMid d.1), .inr (d, j))

/-- The edges of the gadget at an end of a right wire, as a list. -/
def closedRightEndList (d : S.RL × Bool) : List (S.LV × S.RV) :=
  (List.finRange T).flatMap fun j =>
    List.replicate (S.rightNearMult Fin.elim0 d j) (.inr (d, j), .inl (S.rightVertex (S.rightTarget d))) ++
      List.replicate (S.rightMidMult Fin.elim0 d j) (.inr (d, j), .inl (S.rightMid d.1))

/-- **The list of the edges of the gadget of a closed diagram.** -/
def closedEdgeList : List (S.LV × S.RV) :=
  S.closedLeftEnds.flatMap (S.closedLeftEndList positive) ++ S.closedRightEnds.flatMap S.closedRightEndList

theorem coe_closedLeftEndList (d : S.LL × Bool) :
    ((S.closedLeftEndList positive d : List _) : Multiset _) = S.leftEndEdges Fin.elim0 positive d := by
  rw [closedLeftEndList, ← Multiset.coe_add, coe_finRange_flatMap, leftEndEdges]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Multiset.coe_add, coe_replicate_nsmul, coe_replicate_nsmul]

theorem coe_closedRightEndList (d : S.RL × Bool) :
    ((S.closedRightEndList d : List _) : Multiset _) = S.rightEndEdges Fin.elim0 d := by
  rw [closedRightEndList, coe_finRange_flatMap, rightEndEdges]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Multiset.coe_add, coe_replicate_nsmul, coe_replicate_nsmul]

theorem sum_closedLeftEnds {A : Type*} [AddCommMonoid A] (f : S.LL × Bool → A) :
    (S.closedLeftEnds.map f).sum = ∑ d, f d := by
  rw [closedLeftEnds, List.map_flatMap, sum_flatMap_list, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fin.sum_univ_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fintype.sum_bool,
    Finset.univ_eq_empty, Finset.sum_empty]
  congr 1
  refine List.map_congr_left fun w _ => add_comm _ _

theorem sum_closedRightEnds {A : Type*} [AddCommMonoid A] (f : S.RL × Bool → A) :
    (S.closedRightEnds.map f).sum = ∑ d, f d := by
  rw [closedRightEnds, List.map_flatMap, sum_flatMap_list, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fin.sum_univ_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fintype.sum_bool,
    Finset.univ_eq_empty, Finset.sum_empty]
  congr 1
  refine List.map_congr_left fun w _ => add_comm _ _

/-- The list of the edges of the gadget has the edges of the gadget. -/
theorem coe_closedEdgeList :
    ((S.closedEdgeList positive : List _) : Multiset _) = S.gadgetEdges Fin.elim0 positive := by
  rw [closedEdgeList, ← Multiset.coe_add, coe_flatMap_sum, coe_flatMap_sum, gadgetEdges,
    sum_closedLeftEnds, sum_closedRightEnds]
  congr 1
  · exact Finset.sum_congr rfl fun d _ => S.coe_closedLeftEndList positive d
  · exact Finset.sum_congr rfl fun d _ => S.coe_closedRightEndList d

/-! ### The rows of weights -/

/-- The rows of weights at the left vertices of the gadget of a closed diagram, from its record. -/
def closedLeftRows {W : Type} (a nl nr : ℕ) (weights : List W) : List (List W) :=
  ((List.replicate a [] ++ weights.map fun x => [x]) ++ List.replicate nl []) ++ List.replicate (nr * 2 * T) []

/-- The rows of weights at the right vertices of the gadget of a closed diagram, from its record. -/
def closedRightRows {W : Type} (b e nr nl : ℕ) (weights : List W) : List (List W) :=
  ((List.replicate b [] ++ (weights.map (fun x => [x]) ++ List.replicate e [])) ++ List.replicate nr []) ++
    List.replicate (nl * 2 * T) []

theorem ofFn_gadgetLeftMarks :
    List.ofFn (fun v => S.gadgetLeftMarks (S.closedLeftEquiv.symm v)) =
      closedLeftRows (T := T) S.leftCopies S.leftWireCount S.rightWireCount (List.ofFn S.leftWeights) := by
  rw [ofFn_sum_split, ofFn_sum_split (m := S.leftCopies + S.leftWeightCount), ofFn_sum_split (m := S.leftCopies)]
  simp [closedLeftRows, closedLeftEquiv, closedLeftMainEquiv, gadgetLeftMarks, List.ofFn_const, List.map_ofFn,
    Function.comp_def]

theorem ofFn_gadgetRightMarks :
    List.ofFn (fun v => S.gadgetRightMarks (S.closedRightEquiv.symm v)) =
      closedRightRows (T := T) S.rightCopies S.edges S.rightWireCount S.leftWireCount (List.ofFn S.rightWeights) := by
  rw [ofFn_sum_split, ofFn_sum_split (m := S.rightCopies + (S.rightWeightCount + S.edges)),
    ofFn_sum_split (m := S.rightCopies), ofFn_sum_split (m := S.rightWeightCount)]
  simp [closedRightRows, closedRightEquiv, closedRightMainEquiv, gadgetRightMarks, List.ofFn_const, List.map_ofFn,
    Function.comp_def]

end LegShape

/-! ### The numbered edges -/

variable {T : ℕ}

/-- The numbered edges at an end of a left wire, from the degree `g` of the wire, the kind `k` of
the tensor at the end, the side `β` of the end, the numbers of the middle of the wire and of the
tensor (as a copying tensor, as a weight and as an edge), and the offset of the bundles. -/
def closedLeftEndNum (g : Fin T) (k : Fin 3) (β : Bool) (mid nearC nearW far M tx : ℕ) : List (ℕ × ℕ) :=
  (if k = 1 then [(mid, far)] else []) ++ (List.finRange T).flatMap fun j =>
    List.replicate (if k ≠ 1 ∧ j.val < LegShape.relayCount g β then T - 1 else 0)
        (if k = 0 then nearC else nearW, M + (j.val + tx)) ++
      List.replicate (if k ≠ 1 ∧ j.val < LegShape.relayCount g β then 1 else T) (mid, M + (j.val + tx))

/-- The numbered edges at an end of a right wire. -/
def closedRightEndNum (g : Fin T) (k : Fin 3) (β : Bool) (vC vW vE mid M tx : ℕ) : List (ℕ × ℕ) :=
  (List.finRange T).flatMap fun j =>
    List.replicate (if j.val < LegShape.relayCount g β then T - 1 else 0)
        (M + (j.val + tx), if k = 0 then vC else if k = 2 then vW else vE) ++
      List.replicate (if j.val < LegShape.relayCount g β then 1 else T) (M + (j.val + tx), mid)

/-- The numbered edges at the two ends of the left wire `w` with the record `x`, for a diagram
with `a` left and `b` right copying tensors, `c` left and `d` right weights, `e` edges and `nr`
right wires. -/
def closedLeftWireNum (a c b d e nr w : ℕ) (x : LegWireRecord T) : List (ℕ × ℕ) :=
  closedLeftEndNum x.1 x.2.1.1 false (a + c + w) x.2.1.2 (a + x.2.1.2) (b + (d + x.2.1.2))
      (b + (d + e) + nr) (T * (false.toNat + 2 * w)) ++
    closedLeftEndNum x.1 x.2.2.1 true (a + c + w) x.2.2.2 (a + x.2.2.2) (b + (d + x.2.2.2))
      (b + (d + e) + nr) (T * (true.toNat + 2 * w))

/-- The numbered edges at the two ends of the right wire `w` with the record `x`, for a diagram
with `a` left and `b` right copying tensors, `c` left and `d` right weights, `e` edges and `nl`
left wires. -/
def closedRightWireNum (a c nl b d e w : ℕ) (x : LegWireRecord T) : List (ℕ × ℕ) :=
  closedRightEndNum x.1 x.2.1.1 false x.2.1.2 (b + x.2.1.2) (b + (d + x.2.1.2)) (b + (d + e) + w)
      (a + c + nl) (T * (false.toNat + 2 * w)) ++
    closedRightEndNum x.1 x.2.2.1 true x.2.2.2 (b + x.2.2.2) (b + (d + x.2.2.2)) (b + (d + e) + w)
      (a + c + nl) (T * (true.toNat + 2 * w))

namespace LegShape

variable {l r : ℕ} {P : Presentation l r} (S : LegShape P T (Fin.elim0 : Fin 0 → Bool)) (positive : 0 < T)

/-- The numbers of the ends of an edge of the gadget. -/
def closedNum (x : S.LV × S.RV) : ℕ × ℕ := ((S.closedLeftEquiv x.1 : ℕ), (S.closedRightEquiv x.2 : ℕ))

theorem closedLeftEndList_num (w : Fin S.leftWireCount) (β : Bool) (u : S.LeftNode)
    (hu : S.leftTarget (.inl w, β) = .inl u) :
    (S.closedLeftEndList positive (.inl w, β)).map S.closedNum =
      closedLeftEndNum (S.leftWires w).degree u.record.1 β (S.leftCopies + S.leftWeightCount + w) u.record.2
        (S.leftCopies + u.record.2) (S.rightCopies + (S.rightWeightCount + u.record.2))
        (S.rightCopies + (S.rightWeightCount + S.edges) + S.rightWireCount) (T * (β.toNat + 2 * w)) := by
  cases u <;>
  simp [closedLeftEndList, closedLeftEndNum, leftRelay, leftNear, leftFar, leftMid, leftVertex, hu,
    leftNearMult, leftMidMult, leftTag, LeftLegNode.record, List.map_append, List.map_flatMap,
    List.map_replicate, closedNum, closedRightMainCount]

theorem closedRightEndList_num (w : Fin S.rightWireCount) (β : Bool) (u : S.RightNode)
    (hu : S.rightTarget (.inl w, β) = .inl u) :
    (S.closedRightEndList (.inl w, β)).map S.closedNum =
      closedRightEndNum (S.rightWires w).degree u.record.1 β u.record.2 (S.rightCopies + u.record.2)
        (S.rightCopies + (S.rightWeightCount + u.record.2)) (S.rightCopies + (S.rightWeightCount + S.edges) + w)
        (S.leftCopies + S.leftWeightCount + S.leftWireCount) (T * (β.toNat + 2 * w)) := by
  cases u <;>
  simp [closedRightEndList, closedRightEndNum, rightVertex, rightMid, hu, rightNearMult, rightMidMult,
    rightTag, RightLegNode.record, List.map_append, List.map_flatMap, List.map_replicate, closedNum,
    closedLeftMainCount] <;> rfl

theorem closedLeftEnds_flatMap {β : Type*} (F : S.LL × Bool → List β) :
    S.closedLeftEnds.flatMap F = (List.finRange S.leftWireCount).flatMap fun w => F (.inl w, false) ++ F (.inl w, true) := by
  simp [closedLeftEnds, List.flatMap_assoc]

theorem closedRightEnds_flatMap {β : Type*} (F : S.RL × Bool → List β) :
    S.closedRightEnds.flatMap F = (List.finRange S.rightWireCount).flatMap fun w => F (.inl w, false) ++ F (.inl w, true) := by
  simp [closedRightEnds, List.flatMap_assoc]

theorem flatten_ofFn {β : Type*} {m : ℕ} (G : Fin m → List β) :
    (List.ofFn G).flatten = (List.finRange m).flatMap G := by
  rw [List.ofFn_eq_map, List.flatMap_def]

/-- **The numbered edges of the gadget of a closed diagram**, read off the records of its wires. -/
theorem closedEdgeList_num :
    (S.closedEdgeList positive).map S.closedNum =
      ((List.ofFn fun w => (S.leftWires w).leftRecord).mapIdx
          (closedLeftWireNum S.leftCopies S.leftWeightCount S.rightCopies S.rightWeightCount S.edges S.rightWireCount)).flatten ++
        ((List.ofFn fun w => (S.rightWires w).rightRecord).mapIdx
          (closedRightWireNum S.leftCopies S.leftWeightCount S.leftWireCount S.rightCopies S.rightWeightCount S.edges)).flatten := by
  rw [closedEdgeList, List.map_append, List.map_flatMap, List.map_flatMap, closedMapIdx_ofFn, closedMapIdx_ofFn, flatten_ofFn,
    flatten_ofFn, closedLeftEnds_flatMap, closedRightEnds_flatMap]
  congr 1
  · refine List.flatMap_congr fun w _ => ?_
    rw [S.closedLeftEndList_num positive w false (S.leftWires w).src rfl,
      S.closedLeftEndList_num positive w true (S.leftWires w).dst rfl]
    rfl
  · refine List.flatMap_congr fun w _ => ?_
    rw [S.closedRightEndList_num w false (S.rightWires w).src rfl,
      S.closedRightEndList_num w true (S.rightWires w).dst rfl]
    rfl

end LegShape

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The code of the graph of the gadget of a closed diagram, from the record of the diagram. -/
def closedInputGraph (x : LegDiagramRecord P T) : GraphCode :=
  let a := x.1.1
  let b := x.1.2.1
  let e := x.1.2.2
  let c := x.2.1.1.length
  let d := x.2.1.2.length
  let nl := x.2.2.1.length
  let nr := x.2.2.2.length
  ⟨a + c + nl + nr * 2 * T, b + (d + e) + nr + nl * 2 * T,
    (x.2.2.1.mapIdx (closedLeftWireNum a c b d e nr)).flatten ++
      (x.2.2.2.mapIdx (closedRightWireNum a c nl b d e)).flatten⟩

namespace ClosedLegDiagram

/-- **The instance of a closed diagram**, with the explicit numbering of the vertices of its
gadget and the explicit list of its edges. -/
def closedInput (positive : 0 < T) (D : ClosedLegDiagram R T) : CyclicTaggedInput R T :=
  D.toTaggedInput positive D.toLegShape.closedLeftEquiv D.toLegShape.closedRightEquiv
    (D.toLegShape.closedEdgeList positive) (D.toLegShape.coe_closedEdgeList positive)

/-- The graph of the instance of a closed diagram is read off the record of the diagram. -/
theorem closedInput_graph (positive : 0 < T) (D : ClosedLegDiagram R T) :
    (D.closedInput positive).graph.val = closedInputGraph D.record := by
  change LegBuild.code D.toLegShape.closedLeftEquiv D.toLegShape.closedRightEquiv
    (D.toLegShape.closedEdgeList positive) = _
  have h := D.toLegShape.closedEdgeList_num positive
  simp only [LegBuild.code, closedInputGraph, record, List.length_ofFn]
  congr 1

/-- The rows of weights of the instance of a closed diagram are read off the record of the
diagram. -/
theorem closedInput_left (positive : 0 < T) (D : ClosedLegDiagram R T) :
    List.ofFn (D.closedInput positive).left =
      LegShape.closedLeftRows (T := T) D.record.1.1 D.record.2.2.1.length D.record.2.2.2.length D.record.2.1.1 := by
  simp only [record, List.length_ofFn]
  exact D.toLegShape.ofFn_gadgetLeftMarks

theorem closedInput_right (positive : 0 < T) (D : ClosedLegDiagram R T) :
    List.ofFn (D.closedInput positive).right =
      LegShape.closedRightRows (T := T) D.record.1.2.1 D.record.1.2.2 D.record.2.2.2.length D.record.2.2.1.length
        D.record.2.1.2 := by
  simp only [record, List.length_ofFn]
  exact D.toLegShape.ofFn_gadgetRightMarks

/-- **The value of the instance of a closed diagram**: the value of the diagram times
`(s_L^T)^{2 w_L} (s_R^T)^{2 w_R}`. -/
theorem closedInput_value (positive : 0 < T) (leftDivides : R.leftOrder ∣ T)
    (rightDivides : R.rightOrder ∣ T) (I : BundleIdentity P T) (D : ClosedLegDiagram R T) :
    (D.closedInput positive).value =
      (I.leftScale ^ T) ^ (2 * D.leftWireCount) * (I.rightScale ^ T) ^ (2 * D.rightWireCount) * D.value :=
  D.toTaggedInput_value positive leftDivides rightDivides I _ _ _ _

end ClosedLegDiagram

end SymPlGH.TwoSorted
