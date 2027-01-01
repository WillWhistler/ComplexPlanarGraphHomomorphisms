module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAllOccurrenceMaskReindex

/-!
# Ordered right-row readout after an arbitrary original pair list

The global assignment reindexing changes only physical edge bits.
Here each right row reads those changed bits in its original ordered
port list. The result is a product of explicit per-occurrence tables,
with no appeal to palette-label uniqueness or left-row separation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped BigOperators

/-- Pointwise bit action of an original pair list on one physical
edge, independent of every other edge. -/
def caiFuOriginalEdgeBitAfterPairs
    (base : RawCode)
    (pairs : List (CaiFuOriginalAdjacentRightPair base))
    (edge : Fin base.edgeCount) (bit : Fin 2) : Fin 2 :=
  pairs.foldr (fun pair current =>
    if edge = edgeAt base.right pair.first ∨
        edge = edgeAt base.right pair.second then
      caiFuPairFlipBit current else current) bit

/-- The assignment-level fold reads a single edge exactly through
its pointwise sequence of toggles. -/
theorem caiFuOriginalAdjacentEdgeFlipFold_apply
    (base : RawCode)
    (pairs : List (CaiFuOriginalAdjacentRightPair base))
    (bits : Fin base.edgeCount → Fin 2)
    (edge : Fin base.edgeCount) :
    caiFuOriginalAdjacentEdgeFlipFold base pairs bits edge =
      caiFuOriginalEdgeBitAfterPairs base pairs edge (bits edge) := by
  induction pairs with
  | nil => rfl
  | cons pair tail ih =>
      change caiFuPairFlipEdgeAssignment
          (edgeAt base.right pair.first)
          (edgeAt base.right pair.second)
          (caiFuOriginalAdjacentEdgeFlipFold base tail bits) edge =
        (if edge = edgeAt base.right pair.first ∨
            edge = edgeAt base.right pair.second then
          caiFuPairFlipBit
            (caiFuOriginalEdgeBitAfterPairs base tail edge (bits edge))
        else caiFuOriginalEdgeBitAfterPairs base tail edge (bits edge))
      unfold caiFuPairFlipEdgeAssignment
      rw [ih]

/-- A computable Boolean predicate records whether one original
adjacent pair touches a physical edge. -/
def caiFuOriginalAdjacentPairTouchesEdge
    (base : RawCode) (edge : Fin base.edgeCount)
    (pair : CaiFuOriginalAdjacentRightPair base) : Bool :=
  decide (edge = edgeAt base.right pair.first ∨
    edge = edgeAt base.right pair.second)

/-- The pointwise fold depends only on the parity of the number of
touches at the named physical edge. -/
theorem caiFuOriginalEdgeBitAfterPairs_eq_countP
    (base : RawCode)
    (pairs : List (CaiFuOriginalAdjacentRightPair base))
    (edge : Fin base.edgeCount) (bit : Fin 2) :
    caiFuOriginalEdgeBitAfterPairs base pairs edge bit =
      if (pairs.countP
          (caiFuOriginalAdjacentPairTouchesEdge base edge)) % 2 = 0
      then bit else caiFuPairFlipBit bit := by
  induction pairs with
  | nil => rfl
  | cons pair tail ih =>
      by_cases htouch : caiFuOriginalAdjacentPairTouchesEdge
          base edge pair = true
      · have hprop : edge = edgeAt base.right pair.first ∨
            edge = edgeAt base.right pair.second := by
          simpa [caiFuOriginalAdjacentPairTouchesEdge] using htouch
        simp only [caiFuOriginalEdgeBitAfterPairs,
          List.foldr_cons, hprop, ite_true]
        change caiFuPairFlipBit
          (caiFuOriginalEdgeBitAfterPairs base tail edge bit) = _
        rw [ih]
        rw [List.countP_cons_of_pos htouch]
        by_cases hparity : (tail.countP
          (caiFuOriginalAdjacentPairTouchesEdge base edge)) % 2 = 0
        · simp [hparity]
          omega
        · have hone : (tail.countP
              (caiFuOriginalAdjacentPairTouchesEdge base edge)) % 2 = 1 := by
            omega
          simp [hone, caiFuPairFlipBit_involutive]
          omega
      · have hprop : ¬(edge = edgeAt base.right pair.first ∨
            edge = edgeAt base.right pair.second) := by
          simpa [caiFuOriginalAdjacentPairTouchesEdge] using htouch
        simp only [caiFuOriginalEdgeBitAfterPairs,
          List.foldr_cons, hprop, ite_false]
        change caiFuOriginalEdgeBitAfterPairs base tail edge bit = _
        rw [ih, List.countP_cons_of_neg (by simpa using htouch)]

/-- Unit right incidence turns physical edge equality into literal
original row-port equality. This is the occurrence-safe locality fact
used for the all-row count. -/
theorem caiFuOriginalAdjacentPairTouchesPort_iff
    (base : RawCode)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (row : Fin base.right.length)
    (port : Fin (base.right.get row).ports.length)
    (pair : CaiFuOriginalAdjacentRightPair base) :
    caiFuOriginalAdjacentPairTouchesEdge base
      (edgeAt base.right ⟨row, port⟩) pair = true ↔
      (⟨row, port⟩ : RowPort base.right) = pair.first ∨
        (⟨row, port⟩ : RowPort base.right) = pair.second := by
  simp only [caiFuOriginalAdjacentPairTouchesEdge,
    decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl ((edgeAt_bijective base.right hright).1 h)
    · exact Or.inr ((edgeAt_bijective base.right hright).1 h)
  · rintro (h | h)
    · exact Or.inl (congrArg (edgeAt base.right) h)
    · exact Or.inr (congrArg (edgeAt base.right) h)

/-- One paid nonwrapping sector touches a named right occurrence's
port exactly when both the original row and one of its two port
indices agree. -/
theorem caiFuOriginalAdjacentRightPath_one_touchCount
    (base : RawCode)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (selected row : Fin base.right.length)
    (edge : ℕ)
    (hbound : edge + 1 < (base.right.get selected).ports.length)
    (port : Fin (base.right.get row).ports.length) :
    (caiFuOriginalAdjacentRightPath base selected edge 1 hbound).countP
      (caiFuOriginalAdjacentPairTouchesEdge base
        (edgeAt base.right ⟨row, port⟩)) =
      if row = selected ∧ (port.val = edge ∨ port.val = edge + 1)
      then 1 else 0 := by
  let pair := (caiFuOriginalAdjacentRightPath base selected edge 1
    hbound).head (by simp [caiFuOriginalAdjacentRightPath])
  have hpath : caiFuOriginalAdjacentRightPath base selected edge 1
      hbound = [pair] := by
    simp [pair, caiFuOriginalAdjacentRightPath]
  rw [hpath]
  simp only [List.countP_cons, List.countP_nil]
  have hfirst : pair.first.1 = selected := rfl
  have hfirstPort : pair.first.2.val = edge := rfl
  have hsecond : pair.second.1 = selected := rfl
  have hsecondPort : pair.second.2.val = edge + 1 := rfl
  have hiff :
      caiFuOriginalAdjacentPairTouchesEdge base
        (edgeAt base.right ⟨row, port⟩) pair = true ↔
      row = selected ∧ (port.val = edge ∨ port.val = edge + 1) := by
    rw [caiFuOriginalAdjacentPairTouchesPort_iff base hright]
    constructor
    · rintro (h | h)
      · exact ⟨(congrArg Sigma.fst h).trans hfirst,
          Or.inl ((congrArg (fun p : RowPort base.right => p.2.val) h).trans
            hfirstPort)⟩
      · exact ⟨(congrArg Sigma.fst h).trans hsecond,
          Or.inr ((congrArg (fun p : RowPort base.right => p.2.val) h).trans
            hsecondPort)⟩
    · rintro ⟨hrow, hport | hport⟩
      · subst row
        apply Or.inl
        apply Sigma.ext
        · exact hfirst.symm
        · apply (Fin.heq_ext_iff (by simp [hfirst])).2
          exact hport.trans hfirstPort.symm
      · subst row
        apply Or.inr
        apply Sigma.ext
        · exact hsecond.symm
        · apply (Fin.heq_ext_iff (by simp [hsecond])).2
          exact hport.trans hsecondPort.symm
  simp only [Nat.zero_add]
  simp [hiff]

private theorem caiFuList_countP_eq_sum_map
    {α : Type} (xs : List α) (p : α → Bool) :
    xs.countP p = (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
      by_cases hx : p x = true
      · simp [List.countP_cons_of_pos hx, hx, ih, Nat.add_comm]
      · simp [List.countP_cons_of_neg hx, hx, ih]

/-- One source right row contributes to a named target port only when
it is the same original occurrence. In that case the number of
touches is the fixed selected-sector count at that ordered port. -/
theorem caiFuOrderedNamedRow_touchCount
    (base : RawCode)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (selected row : Fin base.right.length)
    (selectedEdges : List ℕ)
    (hbound : ∀ edge ∈ selectedEdges,
      edge + 1 < (base.right.get selected).ports.length)
    (port : Fin (base.right.get row).ports.length) :
    (selectedEdges.attach.flatMap fun edge =>
      caiFuOriginalAdjacentRightPath base selected edge.val 1
        (hbound edge.val edge.property)).countP
        (caiFuOriginalAdjacentPairTouchesEdge base
          (edgeAt base.right ⟨row, port⟩)) =
      if row = selected then
        selectedEdges.countP (fun edge =>
          decide (port.val = edge ∨ port.val = edge + 1))
      else 0 := by
  rw [List.countP_flatMap]
  simp only [Function.comp_def]
  have hmap :
      (selectedEdges.attach.map fun edge =>
        (caiFuOriginalAdjacentRightPath base selected edge.val 1
          (hbound edge.val edge.property)).countP
          (caiFuOriginalAdjacentPairTouchesEdge base
            (edgeAt base.right ⟨row, port⟩))) =
        selectedEdges.attach.map (fun edge =>
          if row = selected ∧
              (port.val = edge.val ∨ port.val = edge.val + 1)
          then 1 else 0) := by
    apply List.map_congr_left
    intro edge hedge
    exact caiFuOriginalAdjacentRightPath_one_touchCount
      base hright selected row edge.val
      (hbound edge.val edge.property) port
  rw [hmap]
  by_cases hrow : row = selected
  · subst row
    simp only [true_and, ite_true]
    rw [caiFuList_countP_eq_sum_map]
    congr 1
    calc
      selectedEdges.attach.map (fun edge =>
          if port.val = edge.val ∨ port.val = edge.val + 1
          then 1 else 0) =
        (selectedEdges.attach.map Subtype.val).map (fun edge =>
          if port.val = edge ∨ port.val = edge + 1
          then 1 else 0) := by rw [List.map_map]; rfl
      _ = _ := by rw [List.attach_map_subtype_val]; simp
  · simp [hrow]

/-- The total all-occurrence schedule touches a named original port
only through its own row's fixed selected adjacent sectors. Every
other row contributes zero by unit right incidence. -/
theorem caiFuOrderedNamedPairSchedule_touchCount
    (base : RawCode)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (hbound : ∀ row : Fin base.right.length,
      (base.right.get row).label = targetLabel →
      ∀ edge ∈ selectedEdges,
        edge + 1 < (base.right.get row).ports.length)
    (row : Fin base.right.length)
    (port : Fin (base.right.get row).ports.length) :
    (caiFuOrderedNamedPairSchedule base targetLabel
      selectedEdges hbound).countP
      (caiFuOriginalAdjacentPairTouchesEdge base
        (edgeAt base.right ⟨row, port⟩)) =
      if (base.right.get row).label = targetLabel then
        selectedEdges.countP (fun edge =>
          decide (port.val = edge ∨ port.val = edge + 1))
      else 0 := by
  unfold caiFuOrderedNamedPairSchedule
  rw [List.countP_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def]
  simp only [apply_dite, List.countP_nil]
  calc
    (∑ i : Fin base.right.length,
        (if hlabel : (base.right.get i).label = targetLabel then
          (selectedEdges.attach.flatMap fun edge =>
            caiFuOriginalAdjacentRightPath base i edge.val 1
              (hbound i hlabel edge.val edge.property)).countP
            (caiFuOriginalAdjacentPairTouchesEdge base
              (edgeAt base.right ⟨row, port⟩))
        else 0)) =
      ∑ i : Fin base.right.length,
        if row = i then
          (if (base.right.get row).label = targetLabel then
            selectedEdges.countP (fun edge =>
              decide (port.val = edge ∨ port.val = edge + 1))
          else 0)
        else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : row = i
          · subst i
            by_cases hlabel : (base.right.get row).label = targetLabel
            · simp only [dite_eq_left hlabel, ite_eq_left hlabel]
              simpa only [ite_true] using caiFuOrderedNamedRow_touchCount base hright
                row row selectedEdges (hbound row hlabel) port
            · simp only [dite_eq_right hlabel, ite_eq_right hlabel,
                ite_true]
          · by_cases hlabel : (base.right.get i).label = targetLabel
            · simp only [dite_eq_left hlabel, ite_eq_right hi]
              rw [caiFuOrderedNamedRow_touchCount base hright
                i row selectedEdges (hbound i hlabel) port]
              simp [hi]
            · simp only [dite_eq_right hlabel, ite_eq_right hi]
    _ = _ := by
      exact Finset.sum_ite_eq_of_mem
        (Finset.univ : Finset (Fin base.right.length)) row
        (fun _ => if (base.right.get row).label = targetLabel then
          selectedEdges.countP (fun edge =>
            decide (port.val = edge ∨ port.val = edge + 1))
          else 0) (Finset.mem_univ row)

/-- The local ordered port word of one original right occurrence
after all selected original edge flips. -/
def caiFuOriginalRightRowBitsAfterPairs
    (base : RawCode)
    (pairs : List (CaiFuOriginalAdjacentRightPair base))
    (row : Fin base.right.length)
    (bits : Fin base.edgeCount → Fin 2) :
    Fin (base.right.get row).ports.length → Fin 2 :=
  fun port =>
    caiFuOriginalAdjacentEdgeFlipFold base pairs bits
      ((base.right.get row).ports.get port)

/-- The fixed bit action at an ordered port after the selected
adjacent sectors are all applied. Repeated selected sectors are
handled by the parity of their touch count. -/
def caiFuSelectedEdgesPortBit
    (selectedEdges : List ℕ) (port : ℕ) (bit : Fin 2) : Fin 2 :=
  if selectedEdges.countP (fun edge =>
      decide (port = edge ∨ port = edge + 1)) % 2 = 0
  then bit else caiFuPairFlipBit bit

/-- Every occurrence reads either its own fixed transformed port
word or its unchanged original word. This is valid with repeated
palette labels and shared left vertices. -/
theorem cai_fu_ordered_named_right_row_bits
    (base : RawCode)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (hbound : ∀ row : Fin base.right.length,
      (base.right.get row).label = targetLabel →
      ∀ edge ∈ selectedEdges,
        edge + 1 < (base.right.get row).ports.length)
    (row : Fin base.right.length)
    (port : Fin (base.right.get row).ports.length)
    (bits : Fin base.edgeCount → Fin 2) :
    caiFuOriginalRightRowBitsAfterPairs base
      (caiFuOrderedNamedPairSchedule base targetLabel
        selectedEdges hbound) row bits port =
      if (base.right.get row).label = targetLabel then
        caiFuSelectedEdgesPortBit selectedEdges port.val
          (bits ((base.right.get row).ports.get port))
      else bits ((base.right.get row).ports.get port) := by
  unfold caiFuOriginalRightRowBitsAfterPairs
  change caiFuOriginalAdjacentEdgeFlipFold base
      (caiFuOrderedNamedPairSchedule base targetLabel selectedEdges hbound)
      bits (edgeAt base.right ⟨row, port⟩) = _
  rw [caiFuOriginalAdjacentEdgeFlipFold_apply,
    caiFuOriginalEdgeBitAfterPairs_eq_countP,
    caiFuOrderedNamedPairSchedule_touchCount base hright
      targetLabel selectedEdges hbound row port]
  by_cases hlabel : (base.right.get row).label = targetLabel
  · have hlabel' : base.right[row.val].label = targetLabel := by
      simpa only [List.get_eq_getElem] using hlabel
    simp [hlabel', caiFuSelectedEdgesPortBit, edgeAt]
  · have hlabel' : ¬base.right[row.val].label = targetLabel := by
      simpa only [List.get_eq_getElem] using hlabel
    simp [hlabel', edgeAt]

/-- The source-level signature obtained by applying every selected
adjacent two-port flip. Its arity is literally unchanged. -/
def caiFuSelectedEdgesSignature
    {F : Type} (signature : Statement.Signature F 2)
    (selectedEdges : List ℕ) : Statement.Signature F 2 where
  arity := signature.arity
  table bits := signature.table (fun port =>
    caiFuSelectedEdgesPortBit selectedEdges port.val (bits port))

/-- A row's fixed signature table evaluated on its explicitly
flipped original ordered port word. -/
def caiFuOriginalRightRowTableAfterPairs
    {F : Type} [Zero F]
    (right : List (Statement.Signature F 2))
    (base : RawCode)
    (pairs : List (CaiFuOriginalAdjacentRightPair base))
    (row : Fin base.right.length)
    (hvalid : (base.right.get row).Valid right)
    (bits : Fin base.edgeCount → Fin 2) : F :=
  let signature := right.get ⟨(base.right.get row).label, hvalid.1⟩
  signature.table (fun port : Fin signature.arity =>
    caiFuOriginalRightRowBitsAfterPairs base pairs row bits
      ⟨port.val, hvalid.2.symm ▸ port.isLt⟩)

/-- The actual `rowValue` reader uses exactly the local original
ordered port word; the signature-label and arity casts are literal. -/
theorem caiFuOriginalRightRowTableAfterPairs_eq_rowValue
    {F : Type} [Zero F]
    (right : List (Statement.Signature F 2))
    (base : RawCode)
    (pairs : List (CaiFuOriginalAdjacentRightPair base))
    (row : Fin base.right.length)
    (hvalid : (base.right.get row).Valid right)
    (bits : Fin base.edgeCount → Fin 2) :
    caiFuOriginalRightRowTableAfterPairs right base pairs row
        hvalid bits =
      rowValue right
        (caiFuOriginalAdjacentEdgeFlipFold base pairs bits)
        (base.right.get row) := by
  rcases hvalid with ⟨hlabel, harity⟩
  simp only [caiFuOriginalRightRowTableAfterPairs,
    caiFuOriginalRightRowBitsAfterPairs, rowValue,
    dite_eq_left hlabel, dite_eq_left harity]

/-- A fixed transformed signature read on the original edge bits of
one indexed right occurrence. -/
def caiFuSelectedEdgesRightRowValue
    {F : Type} [Zero F]
    (right : List (Statement.Signature F 2))
    (base : RawCode)
    (row : Fin base.right.length)
    (hvalid : (base.right.get row).Valid right)
    (selectedEdges : List ℕ)
    (bits : Fin base.edgeCount → Fin 2) : F :=
  let signature := right.get ⟨(base.right.get row).label, hvalid.1⟩
  (caiFuSelectedEdgesSignature signature selectedEdges).table
    (fun port : Fin signature.arity =>
      bits ((base.right.get row).ports.get
        ⟨port.val, hvalid.2.symm ▸ port.isLt⟩))

/-- Every indexed right row after the full all-occurrence schedule is
read from a fixed transformed signature when its label is selected;
all other indexed rows read the original table. -/
theorem cai_fu_ordered_named_right_row_table
    {F : Type} [Zero F]
    (right : List (Statement.Signature F 2))
    (base : RawCode)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (hbound : ∀ row : Fin base.right.length,
      (base.right.get row).label = targetLabel →
      ∀ edge ∈ selectedEdges,
        edge + 1 < (base.right.get row).ports.length)
    (row : Fin base.right.length)
    (hvalid : (base.right.get row).Valid right)
    (bits : Fin base.edgeCount → Fin 2) :
    caiFuOriginalRightRowTableAfterPairs right base
      (caiFuOrderedNamedPairSchedule base targetLabel
        selectedEdges hbound) row hvalid bits =
      if (base.right.get row).label = targetLabel then
        caiFuSelectedEdgesRightRowValue right base row hvalid
          selectedEdges bits
      else rowValue right bits (base.right.get row) := by
  by_cases hlabel : (base.right.get row).label = targetLabel
  · simp only [ite_eq_left hlabel]
    dsimp only [caiFuOriginalRightRowTableAfterPairs,
      caiFuSelectedEdgesRightRowValue, caiFuSelectedEdgesSignature]
    congr 1
    funext port
    let rowPort : Fin (base.right.get row).ports.length :=
      ⟨port.val, hvalid.2.symm ▸ port.isLt⟩
    simpa only [rowPort, ite_eq_left hlabel] using
      cai_fu_ordered_named_right_row_bits base hright targetLabel
        selectedEdges hbound row rowPort bits
  · simp only [ite_eq_right hlabel]
    rw [caiFuOriginalRightRowTableAfterPairs_eq_rowValue]
    simp only [rowValue, dite_eq_left hvalid.1,
      dite_eq_left hvalid.2]
    congr 1
    funext port
    let rowPort : Fin (base.right.get row).ports.length :=
      ⟨port.val, hvalid.2.symm ▸ port.isLt⟩
    simpa only [caiFuOriginalRightRowBitsAfterPairs,
      rowPort, ite_eq_right hlabel] using
      cai_fu_ordered_named_right_row_bits base hright targetLabel
        selectedEdges hbound row rowPort bits

/-- The full right product separates into one indexed original table
factor per right occurrence. Identical labels remain separate indexed
factors, and the left incidence pattern is untouched. -/
theorem caiFuOriginalRightProductAfterPairs_eq_indexedTables
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val))
    (bits : Fin original.val.edgeCount → Fin 2) :
    (original.val.right.map (rowValue right
      (caiFuOriginalAdjacentEdgeFlipFold original.val pairs bits))).prod =
      (List.ofFn fun row : Fin original.val.right.length =>
        caiFuOriginalRightRowTableAfterPairs right original.val
          pairs row
          (original.property.rightValid _
            (List.get_mem original.val.right row)) bits).prod := by
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.prod
  apply List.ofFn_inj.mpr
  funext row
  exact (caiFuOriginalRightRowTableAfterPairs_eq_rowValue
    right original.val pairs row
    (original.property.rightValid _
      (List.get_mem original.val.right row)) bits).symm

/-- The full right product after every named occurrence is a product
of one fixed transformed signature at each selected indexed row and
the unchanged table at every other indexed row. -/
theorem caiFuOrderedNamedRightProduct_eq_fixedTables
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (targetLabel : ℕ) (selectedEdges : List ℕ)
    (hbound : ∀ row : Fin original.val.right.length,
      (original.val.right.get row).label = targetLabel →
      ∀ edge ∈ selectedEdges,
        edge + 1 < (original.val.right.get row).ports.length)
    (bits : Fin original.val.edgeCount → Fin 2) :
    (original.val.right.map (rowValue right
      (caiFuOriginalAdjacentEdgeFlipFold original.val
        (caiFuOrderedNamedPairSchedule original.val
          targetLabel selectedEdges hbound) bits))).prod =
      (List.ofFn fun row : Fin original.val.right.length =>
        let hvalid := original.property.rightValid _
          (List.get_mem original.val.right row)
        if (original.val.right.get row).label = targetLabel then
          caiFuSelectedEdgesRightRowValue right original.val row
            hvalid selectedEdges bits
        else rowValue right bits (original.val.right.get row)).prod := by
  rw [caiFuOriginalRightProductAfterPairs_eq_indexedTables]
  apply congrArg List.prod
  apply List.ofFn_inj.mpr
  funext row
  exact cai_fu_ordered_named_right_row_table right original.val
    original.property.rightOnce targetLabel selectedEdges hbound row
    (original.property.rightValid _
      (List.get_mem original.val.right row)) bits

/-- The complete all-occurrence virtual value is expressed with
the same original edge assignment and a fixed transformed signature
at every selected row occurrence. This is the simultaneous table law
needed by the paper's parity normalization. -/
theorem caiFuOrderedAllOccurrenceVirtualValue_fixedTables
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (targetLabel : Fin right.length) (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (right.get targetLabel).arity) :
    let original := input.arityNormalized right
    caiFuOrderedAllOccurrenceVirtualValue right targetLabel
        selectedEdges hedges input =
      ∑ bits : Fin original.val.edgeCount → Fin 2,
        (original.val.left.map
          (caiFuEvenParityRowValue (F := F) bits)).prod *
        (List.ofFn fun row : Fin original.val.right.length =>
          let hvalid := original.property.rightValid _
            (List.get_mem original.val.right row)
          if (original.val.right.get row).label = targetLabel.val then
            caiFuSelectedEdgesRightRowValue right original.val row
              hvalid selectedEdges bits
          else rowValue right bits (original.val.right.get row)).prod := by
  let original := input.arityNormalized right
  let hbound := caiFuOrderedAllOccurrence_namedArityBound
    right input targetLabel selectedEdges hedges
  rw [caiFuOrderedAllOccurrenceVirtualValue_edgeFlipSum]
  apply Finset.sum_congr rfl
  intro bits _
  rw [caiFuOrderedNamedRightProduct_eq_fixedTables right original
    targetLabel.val selectedEdges hbound bits]

end SymPlGH.Bridge
