module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedAllOccurrenceActualResource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMaskedEndpointTable

/-!
# Assignment reindexing for several original right-port pairs

The paid physical fold returns a parity mask on the original left
rows. These lemmas identify each mask toggle with complementing the
two corresponding original edge-assignment bits. The argument keeps
an arbitrary incoming mask, so shared left rows and repeated right
labels are covered without distinct-variable assumptions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped BigOperators

private theorem caiFuParityRowWithMask_xor
    {F : Type} [Field F] {e : ℕ}
    (mask toggle : Bool) (bits : Fin e → Fin 2) (row : Row e) :
    caiFuParityRowWithMask (F := F) (mask ^^ toggle) bits row =
      if mask then 1 - caiFuParityRowWithMask (F := F) toggle bits row
      else caiFuParityRowWithMask (F := F) toggle bits row := by
  cases mask <;> cases toggle <;>
    simp [caiFuParityRowWithMask]

private theorem caiFuTwoRowMaskAction_affine
    {m : ℕ} (a b : Fin m) (mask : Fin m → Bool) (row : Fin m) :
    caiFuTwoRowMaskAction a b mask row =
      (mask row ^^ caiFuTwoRowMaskAction a b (fun _ => false) row) := by
  rw [caiFuTwoRowMaskAction_xor,
    caiFuTwoRowMaskAction_xor]
  cases mask row <;> cases decide (row = a) <;>
    cases decide (row = b) <;> rfl

/-- One two-edge assignment flip transports an arbitrary incoming
left parity mask through the two corresponding endpoint toggles.
Coincident left rows cancel automatically. -/
theorem caiFuTwoRowMaskAction_maskedRow_eq_edgeFlip
    {F : Type} [Field F]
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (first second : Fin base.edgeCount) (hneq : first ≠ second)
    (mask : Fin base.left.length → Bool)
    (row : Fin base.left.length)
    (bits : Fin base.edgeCount → Fin 2) :
    let firstRow := ((sidePortEquiv base.left hleft).symm first).1
    let secondRow := ((sidePortEquiv base.left hleft).symm second).1
    caiFuParityRowWithMask (F := F)
        (caiFuTwoRowMaskAction firstRow secondRow mask row)
        bits (base.left.get row) =
      caiFuParityRowWithMask (F := F) (mask row)
        (caiFuPairFlipEdgeAssignment first second bits)
        (base.left.get row) := by
  let firstRow := ((sidePortEquiv base.left hleft).symm first).1
  let secondRow := ((sidePortEquiv base.left hleft).symm second).1
  have hzero := caiFuEndpointMask_leftRow_eq_edgeFlip (F := F)
    base hleft first second hneq row bits
  change caiFuParityRowWithMask (F := F)
      (caiFuTwoRowMaskAction firstRow secondRow (fun _ => false) row)
      bits (base.left.get row) =
    caiFuEvenParityRowValue (F := F)
      (caiFuPairFlipEdgeAssignment first second bits)
      (base.left.get row) at hzero
  change caiFuParityRowWithMask (F := F)
      (caiFuTwoRowMaskAction firstRow secondRow mask row)
      bits (base.left.get row) =
    caiFuParityRowWithMask (F := F) (mask row)
      (caiFuPairFlipEdgeAssignment first second bits)
      (base.left.get row)
  calc
    caiFuParityRowWithMask (F := F)
        (caiFuTwoRowMaskAction firstRow secondRow mask row)
        bits (base.left.get row) =
      caiFuParityRowWithMask (F := F)
        (mask row ^^
          caiFuTwoRowMaskAction firstRow secondRow (fun _ => false) row)
        bits (base.left.get row) := by
          exact congrArg
            (fun value => caiFuParityRowWithMask (F := F)
              value bits (base.left.get row))
            (caiFuTwoRowMaskAction_affine firstRow secondRow mask row)
    _ = caiFuParityRowWithMask (F := F) (mask row)
        (caiFuPairFlipEdgeAssignment first second bits)
        (base.left.get row) := by
          rw [caiFuParityRowWithMask_xor (F := F)
            (mask row)
            (caiFuTwoRowMaskAction firstRow secondRow
              (fun _ => false) row) bits (base.left.get row)]
          cases hmask : mask row
          · simpa [caiFuParityRowWithMask] using hzero
          · change 1 - caiFuParityRowWithMask (F := F)
                (caiFuTwoRowMaskAction firstRow secondRow
                  (fun _ => false) row) bits (base.left.get row) =
              1 - caiFuEvenParityRowValue (F := F)
                (caiFuPairFlipEdgeAssignment first second bits)
                (base.left.get row)
            exact congrArg (fun value : F => 1 - value) hzero

/-- A two-edge flip transports any incoming mask across the complete
left product. The row sites may coincide, in which case their XOR
cancels. -/
theorem caiFuTwoRowMaskAction_maskedLeftProduct_eq_edgeFlip
    {F : Type} [Field F]
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (first second : Fin base.edgeCount) (hneq : first ≠ second)
    (mask : Fin base.left.length → Bool)
    (bits : Fin base.edgeCount → Fin 2) :
    caiFuMaskedParityLeftProduct (F := F) base
      (caiFuTwoRowMaskAction
        ((sidePortEquiv base.left hleft).symm first).1
        ((sidePortEquiv base.left hleft).symm second).1 mask) bits =
      caiFuMaskedParityLeftProduct (F := F) base mask
        (caiFuPairFlipEdgeAssignment first second bits) := by
  unfold caiFuMaskedParityLeftProduct
  apply congrArg List.prod
  apply List.ofFn_inj.mpr
  funext row
  exact caiFuTwoRowMaskAction_maskedRow_eq_edgeFlip (F := F)
    base hleft first second hneq mask row bits

/-- Assignment reindexing moves one XOR mask action from the left
parity product into an arbitrary right-side weight. -/
theorem caiFuTwoRowMaskAction_maskedSum_eq_rightFlip
    {F : Type} [Field F]
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (first second : Fin base.edgeCount) (hneq : first ≠ second)
    (mask : Fin base.left.length → Bool)
    (rightWeight : (Fin base.edgeCount → Fin 2) → F) :
    (∑ bits : Fin base.edgeCount → Fin 2,
      caiFuMaskedParityLeftProduct base
        (caiFuTwoRowMaskAction
          ((sidePortEquiv base.left hleft).symm first).1
          ((sidePortEquiv base.left hleft).symm second).1 mask) bits *
        rightWeight bits) =
      ∑ bits : Fin base.edgeCount → Fin 2,
        caiFuMaskedParityLeftProduct base mask bits *
          rightWeight
            (caiFuPairFlipEdgeAssignment first second bits) := by
  let term : (Fin base.edgeCount → Fin 2) → F :=
    fun bits =>
      caiFuMaskedParityLeftProduct base mask
        (caiFuPairFlipEdgeAssignment first second bits) *
      rightWeight bits
  calc
    _ = ∑ bits : Fin base.edgeCount → Fin 2, term bits := by
      apply Finset.sum_congr rfl
      intro bits _
      exact congrArg (· * rightWeight bits)
        (caiFuTwoRowMaskAction_maskedLeftProduct_eq_edgeFlip
          base hleft first second hneq mask bits)
    _ = ∑ bits : Fin base.edgeCount → Fin 2,
        term (caiFuPairFlipEdgeAssignment first second bits) :=
      caiFuPairFlipEdgeAssignment_sum first second term
    _ = _ := by
      apply Finset.sum_congr rfl
      intro bits _
      simp only [term, caiFuPairFlipEdgeAssignment_involutive]

/-- One distinct original right-port pair moves its parity mask to
the right tables by reindexing the original physical edge bits. -/
theorem caiFuOriginalAdjacentPair_maskedSum_eq_rightFlip
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (original : CaiFuEQcRawSource right)
    (pair : CaiFuOriginalAdjacentRightPair original.val)
    (hports : pair.first ≠ pair.second)
    (mask : Fin original.val.left.length → Bool)
    (rightWeight : (Fin original.val.edgeCount → Fin 2) → F) :
    (∑ bits : Fin original.val.edgeCount → Fin 2,
      caiFuMaskedParityLeftProduct original.val
        (caiFuOriginalAdjacentMaskAction original pair mask) bits *
        rightWeight bits) =
      ∑ bits : Fin original.val.edgeCount → Fin 2,
        caiFuMaskedParityLeftProduct original.val mask bits *
          rightWeight
            (caiFuPairFlipEdgeAssignment
              (edgeAt original.val.right pair.first)
              (edgeAt original.val.right pair.second) bits) := by
  have hneq : edgeAt original.val.right pair.first ≠
      edgeAt original.val.right pair.second := by
    intro heq
    exact hports ((edgeAt_bijective original.val.right
      original.property.rightOnce).1 heq)
  rw [caiFuOriginalAdjacentMaskAction_eq_twoRow]
  exact caiFuTwoRowMaskAction_maskedSum_eq_rightFlip
    original.val original.property.leftOnce
    (edgeAt original.val.right pair.first)
    (edgeAt original.val.right pair.second) hneq mask rightWeight

/-- Compose original physical edge flips in the same chronological
orientation as the reverse-time left parity mask. -/
def caiFuOriginalAdjacentEdgeFlipFold
    (base : RawCode)
    (pairs : List (CaiFuOriginalAdjacentRightPair base))
    (bits : Fin base.edgeCount → Fin 2) :
    Fin base.edgeCount → Fin 2 :=
  pairs.foldr (fun pair current =>
    caiFuPairFlipEdgeAssignment
      (edgeAt base.right pair.first)
      (edgeAt base.right pair.second) current) bits

/-- The full physical left-mask fold is equivalent, after one
bijection of assignments per original adjacent pair, to evaluating
the old right product on the corresponding edge-flipped assignment.
The proof allows arbitrary overlaps of left rows and repeated right
palette labels. -/
theorem caiFuOriginalAdjacentMaskFold_sum_eq_rightFlipFold
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (original : CaiFuEQcRawSource right)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val))
    (hports : ∀ pair ∈ pairs, pair.first ≠ pair.second)
    (mask : Fin original.val.left.length → Bool)
    (rightWeight : (Fin original.val.edgeCount → Fin 2) → F) :
    (∑ bits : Fin original.val.edgeCount → Fin 2,
      caiFuMaskedParityLeftProduct original.val
        (caiFuOriginalAdjacentMaskFold original pairs mask) bits *
        rightWeight bits) =
      ∑ bits : Fin original.val.edgeCount → Fin 2,
        caiFuMaskedParityLeftProduct original.val mask bits *
          rightWeight
            (caiFuOriginalAdjacentEdgeFlipFold original.val pairs bits) := by
  induction pairs generalizing rightWeight with
  | nil =>
      rfl
  | cons pair tail ih =>
      have hpair : pair.first ≠ pair.second :=
        hports pair (List.mem_cons_self ..)
      have htail : ∀ p ∈ tail, p.first ≠ p.second := by
        intro p hp
        exact hports p (List.mem_cons_of_mem pair hp)
      change (∑ bits : Fin original.val.edgeCount → Fin 2,
          caiFuMaskedParityLeftProduct original.val
            (caiFuOriginalAdjacentMaskAction original pair
              (caiFuOriginalAdjacentMaskFold original tail mask)) bits *
            rightWeight bits) = _
      rw [caiFuOriginalAdjacentPair_maskedSum_eq_rightFlip
        original pair hpair
        (caiFuOriginalAdjacentMaskFold original tail mask)
        rightWeight]
      rw [ih htail (fun bits => rightWeight
        (caiFuPairFlipEdgeAssignment
          (edgeAt original.val.right pair.first)
          (edgeAt original.val.right pair.second) bits))]
      rfl

/-- The one-step nonwrapping sector used by the paid scanner has two
different original ordered ports. -/
theorem caiFuOriginalAdjacentRightPath_one_ports_ne
    (base : RawCode) (row : Fin base.right.length) (edge : ℕ)
    (hbound : edge + 1 < (base.right.get row).ports.length) :
    ∀ pair ∈ caiFuOriginalAdjacentRightPath base row edge 1 hbound,
      pair.first ≠ pair.second := by
  intro pair hp
  simp [caiFuOriginalAdjacentRightPath] at hp
  subst pair
  intro heq
  have hv := congrArg (fun port : RowPort base.right => port.2.val) heq
  simp at hv

/-- Every physical pair in the paid all-occurrence schedule has
distinct original right ports, even when several occurrences share
the same palette label or left variable. -/
theorem caiFuOrderedNamedPairSchedule_ports_ne
    (base : RawCode) (targetLabel : ℕ) (selectedEdges : List ℕ)
    (hbound : ∀ row : Fin base.right.length,
      (base.right.get row).label = targetLabel →
      ∀ edge ∈ selectedEdges,
        edge + 1 < (base.right.get row).ports.length) :
    ∀ pair ∈ caiFuOrderedNamedPairSchedule base targetLabel
      selectedEdges hbound, pair.first ≠ pair.second := by
  intro pair hp
  unfold caiFuOrderedNamedPairSchedule at hp
  rw [List.mem_flatten] at hp
  obtain ⟨rowList, hrowList, hpair⟩ := hp
  rw [List.mem_ofFn] at hrowList
  obtain ⟨row, rfl⟩ := hrowList
  split at hpair
  · rename_i hlabel
    rw [List.mem_flatMap] at hpair
    obtain ⟨edge, hedge, hpath⟩ := hpair
    exact caiFuOriginalAdjacentRightPath_one_ports_ne
      base row edge.val (hbound row hlabel edge.val edge.property)
      pair hpath
  · simp at hpair

/-- The zero left mask is the ordinary even-parity product, pointwise
on every original assignment. -/
theorem caiFuMaskedParityLeftProduct_zeroMask
    {F : Type} [Field F]
    (base : RawCode) (bits : Fin base.edgeCount → Fin 2) :
    caiFuMaskedParityLeftProduct (F := F) base (fun _ => false) bits =
      (base.left.map (caiFuEvenParityRowValue bits)).prod := by
  unfold caiFuMaskedParityLeftProduct
  simp only [caiFuParityRowWithMask, Bool.false_eq_true, ite_false]
  simpa only [List.get_eq_getElem] using
    congrArg List.prod
      (List.ofFn_getElem_eq_map base.left
        (caiFuEvenParityRowValue bits))

/-- The paid all-occurrence virtual source is the original even-left
assignment sum with the old right product evaluated after the
composed physical edge flips. Every edge name stays tied to its
original right row and ordered port. -/
theorem caiFuOrderedAllOccurrenceVirtualValue_edgeFlipSum
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (targetLabel : Fin right.length) (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (right.get targetLabel).arity) :
    let original := input.arityNormalized right
    let pairs := caiFuOrderedNamedPairSchedule original.val
      targetLabel.val selectedEdges
      (caiFuOrderedAllOccurrence_namedArityBound
        right input targetLabel selectedEdges hedges)
    caiFuOrderedAllOccurrenceVirtualValue right targetLabel
        selectedEdges hedges input =
      ∑ bits : Fin original.val.edgeCount → Fin 2,
        (original.val.left.map
          (caiFuEvenParityRowValue (F := F) bits)).prod *
        (original.val.right.map (rowValue right
          (caiFuOriginalAdjacentEdgeFlipFold original.val pairs bits))).prod := by
  let original := input.arityNormalized right
  let hbound := caiFuOrderedAllOccurrence_namedArityBound
    right input targetLabel selectedEdges hedges
  let pairs := caiFuOrderedNamedPairSchedule original.val
    targetLabel.val selectedEdges hbound
  have hports := caiFuOrderedNamedPairSchedule_ports_ne
    original.val targetLabel.val selectedEdges hbound
  have hsum := caiFuOriginalAdjacentMaskFold_sum_eq_rightFlipFold
    original pairs hports (fun _ => false)
    (fun bits => (original.val.right.map (rowValue right bits)).prod)
  change caiFuOrderedAllOccurrenceVirtualValue right targetLabel
      selectedEdges hedges input = _
  unfold caiFuOrderedAllOccurrenceVirtualValue
  change (∑ bits : Fin original.val.edgeCount → Fin 2,
      caiFuMaskedParityLeftProduct original.val
        (caiFuOriginalAdjacentMaskFold original pairs
          (fun _ => false)) bits *
      (original.val.right.map (rowValue right bits)).prod) = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro bits _
  rw [caiFuMaskedParityLeftProduct_zeroMask original.val bits]

end SymPlGH.Bridge
