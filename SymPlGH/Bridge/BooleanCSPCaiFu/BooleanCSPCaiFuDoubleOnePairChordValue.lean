module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOnePairChordPlane
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRowReadout

/-!
# Value of the physical double-one pair chord

The new right binary row forces both fresh edge bits to one.  Its
one scalar then multiplies the XOR of the two affected left parity
rows, as calculated for the independent two-unary semantic model.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped BigOperators

variable {F : Type} [Field F]

/-- Inserting one ordered port changes a row's Hamming weight by
exactly the bit carried on that port, independent of the insertion
position. -/
theorem caiFuPairChordWeight_insertIdx
    {e : ℕ} (ports : List (Fin e)) (rename : Fin e → Fin (e + 2))
    (fresh : Fin (e + 2)) (after : ℕ)
    (hpos : after + 1 ≤ ports.length)
    (assignment : Fin (e + 2) → Fin 2) :
    booleanHammingWeight
      (fun i : Fin ((ports.map rename).insertIdx (after + 1) fresh).length =>
        assignment (((ports.map rename).insertIdx (after + 1) fresh).get i)) =
      booleanHammingWeight
        (fun i : Fin ports.length => assignment (rename (ports.get i))) +
        (assignment fresh).val := by
  change (∑ i : Fin ((ports.map rename).insertIdx (after + 1) fresh).length,
      (assignment (((ports.map rename).insertIdx (after + 1) fresh).get i)).val) =
    (∑ i : Fin ports.length, (assignment (rename (ports.get i))).val) +
      (assignment fresh).val
  let mapped := ports.map rename
  let value : Fin (e + 2) → ℕ := fun edge => (assignment edge).val
  calc
    _ = (((mapped.insertIdx (after + 1) fresh).map value)).sum := by
      simpa only [mapped, value, List.get_eq_getElem] using
        (Fin.sum_univ_fun_getElem
          (mapped.insertIdx (after + 1) fresh) value)
    _ = (value fresh) + (mapped.map value).sum := by
      rw [List.map_insertIdx]
      exact List.sum_insertIdx (by simpa [mapped] using hpos)
        (by intro a ha; exact add_comm _ _)
    _ = (mapped.map value).sum + value fresh := by omega
    _ = (ports.map (fun edge => (assignment (rename edge)).val)).sum +
          (assignment fresh).val := by
      simp [mapped, value, List.map_map, Function.comp_def]
    _ = _ := by
      rw [← Fin.sum_univ_fun_getElem]
      rfl

/-- Split the two new pair-chord edge bits from all old edge bits. -/
def caiFuPairChordAssignmentEquiv (base : RawCode) :
    ((Fin base.edgeCount → Fin 2) × (Fin 2 → Fin 2)) ≃
      (Fin (base.edgeCount + 2) → Fin 2) :=
  Fin.appendEquiv base.edgeCount 2

/-- The pair chord assignment equivalence keeps the old edges. -/
@[simp] theorem caiFuPairChordAssignmentEquiv_old
    (base : RawCode) (old : Fin base.edgeCount → Fin 2)
    (fresh : Fin 2 → Fin 2) (edge : Fin base.edgeCount) :
    caiFuPairChordAssignmentEquiv base (old, fresh)
      (pairChordOldEdge base edge) = old edge := by
  simp [caiFuPairChordAssignmentEquiv, pairChordOldEdge]

/-- The pair chord assignment equivalence gives the first fresh edge the first fresh value. -/
@[simp] theorem caiFuPairChordAssignmentEquiv_first
    (base : RawCode) (old : Fin base.edgeCount → Fin 2)
    (fresh : Fin 2 → Fin 2) :
    caiFuPairChordAssignmentEquiv base (old, fresh)
      (pairChordFirstEdge base) = fresh 0 := by
  simp [caiFuPairChordAssignmentEquiv, pairChordFirstEdge]

/-- The pair chord assignment equivalence gives the second fresh edge the second fresh value. -/
@[simp] theorem caiFuPairChordAssignmentEquiv_second
    (base : RawCode) (old : Fin base.edgeCount → Fin 2)
    (fresh : Fin 2 → Fin 2) :
    caiFuPairChordAssignmentEquiv base (old, fresh)
      (pairChordSecondEdge base) = fresh 1 := by
  simp [caiFuPairChordAssignmentEquiv, pairChordSecondEdge]

/-- First selected left row gains one in its Hamming weight when
both new bits are the forced-one values. -/
theorem caiFuPairChordFirstRow_weight_one
    (base : RawCode) (sites : PairChordSelectedRows base)
    (old : Fin base.edgeCount → Fin 2) :
    booleanHammingWeight
      (fun port : Fin (sites.rawCode.left[sites.firstRow.val]'(by
        simpa only [sites.rawCode_left_length] using sites.firstRow.isLt)).ports.length =>
        caiFuPairChordAssignmentEquiv base (old, fun _ => 1)
          ((sites.rawCode.left[sites.firstRow.val]'(by
            simpa only [sites.rawCode_left_length] using sites.firstRow.isLt)).ports.get port)) =
      booleanHammingWeight
        (fun port : Fin (base.left.get sites.firstRow).ports.length =>
          old ((base.left.get sites.firstRow).ports.get port)) + 1 := by
  rw [sites.firstRow_ports]
  simpa only [PairChordSelectedRows.rawCode_edgeCount,
      List.get_eq_getElem,
      caiFuPairChordAssignmentEquiv_old,
      caiFuPairChordAssignmentEquiv_first, Fin.val_one] using
    (caiFuPairChordWeight_insertIdx
      (base.left.get sites.firstRow).ports
      (pairChordOldEdge base) (pairChordFirstEdge base)
      sites.firstPort.val (Nat.succ_le_of_lt sites.firstPort.isLt)
      (caiFuPairChordAssignmentEquiv base (old, fun _ => 1)))

/-- Second selected left row gains the other forced-one bit. -/
theorem caiFuPairChordSecondRow_weight_one
    (base : RawCode) (sites : PairChordSelectedRows base)
    (old : Fin base.edgeCount → Fin 2) :
    booleanHammingWeight
      (fun port : Fin (sites.rawCode.left[sites.secondRow.val]'(by
        simpa only [sites.rawCode_left_length] using sites.secondRow.isLt)).ports.length =>
        caiFuPairChordAssignmentEquiv base (old, fun _ => 1)
          ((sites.rawCode.left[sites.secondRow.val]'(by
            simpa only [sites.rawCode_left_length] using sites.secondRow.isLt)).ports.get port)) =
      booleanHammingWeight
        (fun port : Fin (base.left.get sites.secondRow).ports.length =>
          old ((base.left.get sites.secondRow).ports.get port)) + 1 := by
  rw [sites.secondRow_ports]
  simpa only [PairChordSelectedRows.rawCode_edgeCount,
      List.get_eq_getElem,
      caiFuPairChordAssignmentEquiv_old,
      caiFuPairChordAssignmentEquiv_second, Fin.val_one] using
    (caiFuPairChordWeight_insertIdx
      (base.left.get sites.secondRow).ports
      (pairChordOldEdge base) (pairChordSecondEdge base)
      sites.secondPort.val (Nat.succ_le_of_lt sites.secondPort.isLt)
      (caiFuPairChordAssignmentEquiv base (old, fun _ => 1)))

/-- Every physical left row has exactly the parity shift selected
by its endpoint of the pair chord. -/
theorem caiFuPairChordLeftRow_value_one
    (base : RawCode) (sites : PairChordSelectedRows base)
    (old : Fin base.edgeCount → Fin 2)
    (row : Fin base.left.length) :
    caiFuEvenParityRowValue (F := F)
      (caiFuPairChordAssignmentEquiv base (old, fun _ => 1))
      (sites.rawCode.left[row.val]'(by
        simpa only [sites.rawCode_left_length] using row.isLt)) =
    if (booleanHammingWeight
        (fun port : Fin (base.left.get row).ports.length =>
          old ((base.left.get row).ports.get port)) +
        (if row = sites.firstRow then 1 else 0) +
        (if row = sites.secondRow then 1 else 0)) % 2 = 0
      then (1 : F) else 0 := by
  by_cases hfirst : row = sites.firstRow
  · subst row
    have hsecond : sites.firstRow ≠ sites.secondRow :=
      sites.differentRows
    simp only [ite_true, ite_eq_right hsecond, Nat.add_zero]
    unfold caiFuEvenParityRowValue
    convert congrArg
        (fun weight : ℕ => if weight % 2 = 0 then (1 : F) else 0)
        (caiFuPairChordFirstRow_weight_one base sites old) using 1 <;> rfl
  · by_cases hsecond : row = sites.secondRow
    · subst row
      have hfirst' : sites.secondRow ≠ sites.firstRow :=
        sites.differentRows.symm
      simp only [ite_eq_right hfirst', ite_true, Nat.add_zero]
      unfold caiFuEvenParityRowValue
      convert congrArg
          (fun weight : ℕ => if weight % 2 = 0 then (1 : F) else 0)
          (caiFuPairChordSecondRow_weight_one base sites old) using 1 <;> rfl
    · simp only [ite_eq_right hfirst, ite_eq_right hsecond,
        Nat.add_zero]
      have hports := sites.otherRow_ports row hfirst hsecond
      unfold caiFuEvenParityRowValue
      have hweight :
          booleanHammingWeight
            (fun port : Fin
              (sites.rawCode.left[row.val]'(by
                simpa only [sites.rawCode_left_length] using row.isLt)).ports.length =>
              caiFuPairChordAssignmentEquiv base (old, fun _ => 1)
                ((sites.rawCode.left[row.val]'(by
                  simpa only [sites.rawCode_left_length] using row.isLt)).ports.get port)) =
          booleanHammingWeight
            (fun port : Fin (base.left.get row).ports.length =>
              old ((base.left.get row).ports.get port)) := by
        let value : Fin (base.edgeCount + 2) → ℕ := fun edge =>
          (caiFuPairChordAssignmentEquiv base (old, fun _ => 1) edge).val
        calc
          _ = ((sites.rawCode.left[row.val]'(by
                simpa only [sites.rawCode_left_length] using row.isLt)).ports.map value).sum := by
              convert (Fin.sum_univ_fun_getElem
                (sites.rawCode.left[row.val]'(by
                  simpa only [sites.rawCode_left_length] using row.isLt)).ports value)
                using 1 <;> rfl
          _ = (((base.left.get row).ports.map
              (pairChordOldEdge base)).map value).sum :=
            congrArg (fun ports : List (Fin (base.edgeCount + 2)) =>
              (ports.map value).sum) hports
          _ = ((base.left.get row).ports.map
              (fun edge => (old edge).val)).sum := by
                simp [List.map_map, Function.comp_def, value,
                  caiFuPairChordAssignmentEquiv_old]
          _ = _ := by
            rw [← Fin.sum_univ_fun_getElem]
            rfl
      exact congrArg
        (fun weight : ℕ => if weight % 2 = 0 then (1 : F) else 0)
        hweight

/-- The appended right binary row reads the two fresh edge bits in
the source's fixed order. -/
theorem caiFuPairChordNewRightRow_value
    (right : List (Statement.Signature F 2))
    (base : RawCode) (scalar : F)
    (assignment : Fin (base.edgeCount + 2) → Fin 2) :
    rowValue (right ++ [caiFuScaledDoubleOneSignature scalar])
      assignment
      ({ label := right.length,
         ports := [pairChordFirstEdge base,
           pairChordSecondEdge base] } : Row (base.edgeCount + 2)) =
      if assignment (pairChordFirstEdge base) = 1 ∧
          assignment (pairChordSecondEdge base) = 1
        then scalar else 0 := by
  let sig := caiFuScaledDoubleOneSignature scalar
  let row : Row (base.edgeCount + 2) :=
    { label := right.length,
      ports := [pairChordFirstEdge base, pairChordSecondEdge base] }
  have bound : row.label < (right ++ [sig]).length := by
    simp [row]
  have lookup : (right ++ [sig]).get ⟨row.label, bound⟩ = sig := by
    rw [List.get_eq_getElem, List.getElem_append_right (by simp [row])]
    simp [row]
  let evaluate (s : Statement.Signature F 2) : F :=
    if h : row.ports.length = s.arity then
      s.table (fun port => assignment
        (row.ports.get ⟨port.val, by simp [h, port.isLt]⟩))
    else 0
  have eval : rowValue (right ++ [sig]) assignment row =
      evaluate sig := by
    rw [rowValue, dite_eq_left bound]
    exact congrArg evaluate lookup
  rw [eval]
  simp [evaluate, row, sig, caiFuScaledDoubleOneSignature]

/-- Each old right row keeps its table and ordered ports under the
two-edge embedding. -/
theorem caiFuPairChordOldRightRow_value
    (right : List (Statement.Signature F 2))
    (base : RawCode) (row : Row base.edgeCount)
    (hrow : row.Valid right) (scalar : F)
    (old : Fin base.edgeCount → Fin 2)
    (fresh : Fin 2 → Fin 2) :
    rowValue (right ++ [caiFuScaledDoubleOneSignature scalar])
      (caiFuPairChordAssignmentEquiv base (old, fresh))
      (row.mapEdges (pairChordOldEdge base)) =
      rowValue right old row := by
  rw [rowValue_append right _ _ _
    ((Row.valid_mapEdges right (pairChordOldEdge base) row).2 hrow),
    rowValue_mapEdges]
  congr 1
  funext edge
  exact caiFuPairChordAssignmentEquiv_old base old fresh edge

/-- The right shore contributes the old right product times exactly
one new scalar at the forced-one pair. -/
theorem caiFuPairChordRightProduct_one
    (right : List (Statement.Signature F 2))
    (base : RawCode) (sites : PairChordSelectedRows base)
    (hvalid : ∀ row ∈ base.right, row.Valid right)
    (scalar : F) (old : Fin base.edgeCount → Fin 2) :
    ((caiFuDoubleOnePairChordCode base sites right.length).right.map
      (rowValue (right ++ [caiFuScaledDoubleOneSignature scalar])
        (caiFuPairChordAssignmentEquiv base (old, fun _ => 1)))).prod =
      scalar * (base.right.map (rowValue right old)).prod := by
  rw [caiFuDoubleOnePairChordCode_right]
  change (List.map
      (rowValue (right ++ [caiFuScaledDoubleOneSignature scalar])
        (caiFuPairChordAssignmentEquiv base (old, fun _ => 1)))
      (base.right.map (Row.mapEdges (pairChordOldEdge base)) ++
        [({ label := right.length,
            ports := [pairChordFirstEdge base,
              pairChordSecondEdge base] } : Row (base.edgeCount + 2))])).prod = _
  rw [List.map_append, List.prod_append, List.map_map]
  simp only [List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Function.comp_def]
  have hprefix :
      (base.right.map fun row =>
        rowValue (right ++ [caiFuScaledDoubleOneSignature scalar])
          (caiFuPairChordAssignmentEquiv base (old, fun _ => 1))
          (row.mapEdges (pairChordOldEdge base))).prod =
        (base.right.map (rowValue right old)).prod := by
    congr 1
    apply List.map_congr_left
    intro row hrow
    exact caiFuPairChordOldRightRow_value right base row
      (hvalid row hrow) scalar old (fun _ => 1)
  rw [hprefix, caiFuPairChordNewRightRow_value]
  simp [caiFuPairChordAssignmentEquiv_first,
    caiFuPairChordAssignmentEquiv_second]
  ring

/-- If either fresh endpoint is zero, the sole new binary row
annihilates the entire physical right product. -/
theorem caiFuPairChordRightProduct_zero
    (right : List (Statement.Signature F 2))
    (base : RawCode) (sites : PairChordSelectedRows base)
    (scalar : F) (old : Fin base.edgeCount → Fin 2)
    (fresh : Fin 2 → Fin 2)
    (hzero : ¬(fresh 0 = 1 ∧ fresh 1 = 1)) :
    ((caiFuDoubleOnePairChordCode base sites right.length).right.map
      (rowValue (right ++ [caiFuScaledDoubleOneSignature scalar])
        (caiFuPairChordAssignmentEquiv base (old, fresh)))).prod = 0 := by
  rw [caiFuDoubleOnePairChordCode_right]
  change (List.map
      (rowValue (right ++ [caiFuScaledDoubleOneSignature scalar])
        (caiFuPairChordAssignmentEquiv base (old, fresh)))
      (base.right.map (Row.mapEdges (pairChordOldEdge base)) ++
        [({ label := right.length,
            ports := [pairChordFirstEdge base,
              pairChordSecondEdge base] } : Row (base.edgeCount + 2))])).prod = 0
  rw [List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [caiFuPairChordNewRightRow_value]
  simp [caiFuPairChordAssignmentEquiv_first,
    caiFuPairChordAssignmentEquiv_second, hzero]

end SymPlGH.Bridge
