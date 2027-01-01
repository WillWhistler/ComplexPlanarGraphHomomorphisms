module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubledIncidenceProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCopyParity
public import SymPlGH.Core.Finite.FiniteThreeBlockAssignment

/-!
# Exact partition value on the doubled incidence graph

The doubled left copy row forces its paired edge assignments to coincide.
On those assignments the new right table reads two consecutive copies
of every original port, in the original cyclic order.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiFuDoubledIncidence

open SymPlGH.Statement SymPlGH.Core

noncomputable section
open scoped Classical

variable {K : Type} [Field K] {e : ℕ}

/-- The palette with one copy signature of a degree and one right table. -/
def copySinglePalette (degree : ℕ) {n : ℕ} (table : (Fin n → Fin 2) → K) : Palette K 2 :=
  ⟨[caiFuCopySignature degree], [⟨n, table⟩]⟩

/-- The palette with one copy signature and one binary right table. -/
def binaryPalette (degree : ℕ) (table : (Fin 2 → Fin 2) → K) : Palette K 2 :=
  ⟨[caiFuCopySignature degree], [⟨2, table⟩]⟩

/-- The palette with the copy signature of twice the degree and one four-ary right table. -/
def doubledBinaryPalette (degree : ℕ) (table : (Fin 4 → Fin 2) → K) : Palette K 2 :=
  ⟨[caiFuCopySignature (2 * degree)], [⟨4, table⟩]⟩

/-- Each original colour appears twice at consecutive ports. -/
def doubledWord {n : ℕ} (word : Fin n → Fin 2) (port : Fin (2 * n)) : Fin 2 :=
  word ⟨port.val / 2, by omega⟩

/-- The doubled word of `(u, v)` is `(u, u, v, v)`. -/
theorem doubledWord_pair (u v : Fin 2) : doubledWord ![u,v] = ![u,u,v,v] := by
  funext port
  fin_cases port <;> rfl

private def copyFactor (assignment : Fin e → Fin 2) (row : List (Fin e)) : K :=
  ∑ bit : Fin 2, if ∀ edge ∈ row, assignment edge = bit then 1 else 0

private theorem rowValue_copyFactor (arity : ℕ) (assignment : Fin e → Fin 2) (row : Row e)
    (label : row.label = 0) (width : row.ports.length = arity) :
    rowValue [caiFuCopySignature (F := K) arity] assignment row = copyFactor assignment row.ports := by
  rcases row with ⟨index, ports⟩
  change index = 0 at label
  change ports.length = arity at width
  subst index
  subst arity
  have constant (bit : Fin 2) :
      ((fun i : Fin ports.length => assignment (ports.get i)) = fun _ => bit) ↔
        ∀ edge ∈ ports, assignment edge = bit := by
    constructor
    · intro equal edge member
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
      exact congrFun equal i
    · intro equal
      funext i
      exact equal _ (List.mem_iff_get.mpr ⟨i, rfl⟩)
  simp [rowValue, caiFuCopySignature]
  rw [copyFactor, Fin.sum_univ_two]
  simp only [List.get_eq_getElem] at constant
  simp only [constant]

private abbrev assignmentPair (low high : Fin e → Fin 2) : Fin (e + e) → Fin 2 :=
  (finiteTwoBlockAssignmentEquiv e e (Fin 2)).symm (low, high)

private theorem assignment_low (low high : Fin e → Fin 2) (edge : Fin e) :
    assignmentPair low high (Fin.castAdd e edge) = low edge := by
  simpa only [finiteTwoBlockAssignmentEquiv_first] using
    congrArg (fun pair : (Fin e → Fin 2) × (Fin e → Fin 2) => pair.1 edge)
      ((finiteTwoBlockAssignmentEquiv e e (Fin 2)).apply_symm_apply (low, high))

private theorem assignment_high (low high : Fin e → Fin 2) (edge : Fin e) :
    assignmentPair low high (Fin.natAdd e edge) = high edge := by
  simpa only [finiteTwoBlockAssignmentEquiv_second] using
    congrArg (fun pair : (Fin e → Fin 2) × (Fin e → Fin 2) => pair.2 edge)
      ((finiteTwoBlockAssignmentEquiv e e (Fin 2)).apply_symm_apply (low, high))

private theorem assignment_addNat (low high : Fin e → Fin 2) (edge : Fin e) :
    assignmentPair low high (edge.addNat e) = high edge := by
  have same : edge.addNat e = Fin.natAdd e edge := Fin.ext (Nat.add_comm _ _)
  exact (congrArg (assignmentPair low high) same).trans (assignment_high low high edge)

private theorem constant_doubled_iff (shore : Bool) (row : List (Fin e)) (assignment : Fin e → Fin 2) (bit : Fin 2) :
    (∀ edge ∈ ports shore row, assignmentPair assignment assignment edge = bit) ↔
      ∀ edge ∈ row, assignment edge = bit := by
  have first (edge : Fin e) : assignmentPair assignment assignment (firstPort shore edge) = assignment edge := by
    cases shore <;> simp [firstPort, assignment_low, assignment_addNat]
  have second (edge : Fin e) : assignmentPair assignment assignment (secondPort shore edge) = assignment edge := by
    cases shore <;> simp [secondPort, assignment_low, assignment_addNat]
  constructor
  · intro uniform edge belongs
    have member : firstPort shore edge ∈ ports shore row :=
      List.mem_flatMap.mpr ⟨edge, belongs, by simp⟩
    exact (first edge).symm.trans (uniform _ member)
  · intro uniform edge belongs
    obtain ⟨original, belongs, within⟩ := List.mem_flatMap.mp belongs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at within
    rcases within with equal | equal
    · exact (congrArg (assignmentPair assignment assignment) equal).trans ((first original).trans (uniform _ belongs))
    · exact (congrArg (assignmentPair assignment assignment) equal).trans ((second original).trans (uniform _ belongs))

private theorem copyFactor_same (row : List (Fin e)) (assignment : Fin e → Fin 2) :
    (copyFactor (assignmentPair assignment assignment) (ports false row) : K) = copyFactor assignment row := by
  unfold copyFactor
  simp only [constant_doubled_iff]

private theorem copyFactor_zero (row : List (Fin e)) (low high : Fin e → Fin 2) (edge : Fin e)
    (member : edge ∈ row) (different : high edge ≠ low edge) :
    (copyFactor (assignmentPair low high) (ports false row) : K) = 0 := by
  unfold copyFactor
  apply Finset.sum_eq_zero
  intro bit _
  have first : Fin.castAdd e edge ∈ ports false row :=
    List.mem_flatMap.mpr ⟨edge, member, by simp [firstPort]⟩
  have second : Fin.natAdd e edge ∈ ports false row :=
    List.mem_flatMap.mpr ⟨edge, member, by simp [secondPort]⟩
  split
  · rename_i uniform
    have l := (assignment_low low high edge).symm.trans (uniform _ first)
    have h := (assignment_high low high edge).symm.trans (uniform _ second)
    exact (different (h.trans l.symm)).elim
  · rfl

private theorem doubled_right_row (arity : ℕ) {n : ℕ} (table : (Fin n → Fin 2) → K)
    (doubled : (Fin (2 * n) → Fin 2) → K)
    (relation : ∀ word, doubled (doubledWord word) = table word)
    (assignment : Fin e → Fin 2) (row : Row e) (label : row.label = 0) (width : row.ports.length = n) :
    rowValue (copySinglePalette (2 * arity) doubled).right (assignmentPair assignment assignment)
      (doubledRow true row) = rowValue (copySinglePalette arity table).right assignment row := by
  rcases row with ⟨index, entries⟩
  change index = 0 at label
  change entries.length = n at width
  subst index
  subst n
  let row : Row e := ⟨0, entries⟩
  let original : Fin entries.length → Fin 2 := fun i => assignment (entries.get i)
  let port (i : Fin (2 * entries.length)) : Fin (doubledRow true row).ports.length :=
    Fin.cast (ports_length true entries).symm i
  have read : (fun i => assignmentPair assignment assignment
      ((doubledRow true row).ports.get (port i))) = doubledWord original := by
    funext i
    obtain ⟨j, first | second⟩ := index_cases true row (port i)
    · have same : (⟨i.val / 2, by omega⟩ : Fin entries.length) = j := by
        apply Fin.ext
        change i.val / 2 = j.val
        have num := congrArg Fin.val first
        change i.val = 2 * j.val at num
        omega
      rw [first, get_firstIndex]
      simp [doubledWord, firstPort, assignment_addNat, original, row, same]
    · have same : (⟨i.val / 2, by omega⟩ : Fin entries.length) = j := by
        apply Fin.ext
        change i.val / 2 = j.val
        have num := congrArg Fin.val second
        change i.val = 2 * j.val + 1 at num
        omega
      rw [second, get_secondIndex]
      simp [doubledWord, secondPort, assignment_low, original, row, same]
  let left : List (Statement.Signature K 2) := [⟨2 * entries.length, doubled⟩]
  let right : List (Statement.Signature K 2) := [⟨entries.length, table⟩]
  have leftLabel : (doubledRow true row).label < left.length := Nat.zero_lt_succ 0
  have rightLabel : row.label < right.length := Nat.zero_lt_succ 0
  have left_width : (doubledRow true row).ports.length =
      (left.get ⟨(doubledRow true row).label, leftLabel⟩).arity := ports_length true entries
  have right_width : row.ports.length = (right.get ⟨row.label, rightLabel⟩).arity := rfl
  change rowValue left (assignmentPair assignment assignment) (doubledRow true row) =
    rowValue right assignment row
  unfold rowValue
  rw [dite_eq_left leftLabel, dite_eq_left rightLabel,
    dite_eq_left left_width, dite_eq_left right_width]
  exact (congrArg doubled read).trans (relation original)

private def weight (palette : Palette K 2) (code : RawCode) (assignment : Fin code.edgeCount → Fin 2) : K :=
  (code.left.map (rowValue palette.left assignment)).prod *
    (code.right.map (rowValue palette.right assignment)).prod

private theorem sum_on_paired_assignments
    (doubled : (Fin (e + e) → Fin 2) → K) (original : (Fin e → Fin 2) → K)
    (same : ∀ a, doubled (assignmentPair a a) = original a)
    (zero : ∀ low high, high ≠ low → doubled (assignmentPair low high) = 0) :
    (∑ a, doubled a) = ∑ a, original a := by
  let split := finiteTwoBlockAssignmentEquiv e e (Fin 2)
  have reindex : (∑ a, doubled a) =
      ∑ pair : (Fin e → Fin 2) × (Fin e → Fin 2), doubled (assignmentPair pair.1 pair.2) := by
    apply Fintype.sum_equiv split
    intro a
    exact congrArg doubled (split.symm_apply_apply a).symm
  rw [reindex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro low _
  rw [Finset.sum_eq_single low]
  · exact same low
  · intro high _ different
    exact zero low high different
  · intro missing
    exact (missing (Finset.mem_univ _)).elim

variable (arity : ℕ) {n : ℕ} (table : (Fin n → Fin 2) → K) (doubled : (Fin (2 * n) → Fin 2) → K)
variable (code : RawCode)

private theorem weight_same
    (relation : ∀ word, doubled (doubledWord word) = table word)
    (left : ∀ row ∈ code.left, row.label = 0 ∧ row.ports.length = arity)
    (right : ∀ row ∈ code.right, row.label = 0 ∧ row.ports.length = n)
    (assignment : Fin code.edgeCount → Fin 2) :
    weight (copySinglePalette (2 * arity) doubled) (doubledRawCode code) (assignmentPair assignment assignment) =
      weight (copySinglePalette arity table) code assignment := by
  unfold weight doubledRawCode
  simp only [List.map_map, Function.comp_def]
  congr 2
  · apply List.map_congr_left
    intro row occurs
    obtain ⟨label, width⟩ := left row occurs
    have left_width : (doubledRow false row).ports.length = 2 * arity := by simp [doubledRow, width]
    unfold copySinglePalette
    rw [rowValue_copyFactor _ _ _ rfl left_width, rowValue_copyFactor _ _ _ label width]
    exact copyFactor_same row.ports assignment
  · apply List.map_congr_left
    intro row occurs
    obtain ⟨label, width⟩ := right row occurs
    exact doubled_right_row arity table doubled relation assignment row label width

private theorem weight_different
    (left : ∀ row ∈ code.left, row.ports.length = arity)
    (incidence : ∀ edge : Fin code.edgeCount, (sidePorts code.left).count edge = 1)
    (low high : Fin code.edgeCount → Fin 2) (different : high ≠ low) :
    weight (copySinglePalette (2 * arity) doubled) (doubledRawCode code) (assignmentPair low high) = 0 := by
  obtain ⟨edge, mismatch⟩ := not_forall.mp (fun equal => different (funext equal))
  have present : edge ∈ sidePorts code.left := List.count_pos_iff.mp (by rw [incidence]; decide)
  obtain ⟨row, rowOccurs, edgeOccurs⟩ := List.mem_flatMap.mp present
  have width : (doubledRow false row).ports.length = 2 * arity := by simp [doubledRow, left row rowOccurs]
  have zero : rowValue (copySinglePalette (2 * arity) doubled).left (assignmentPair low high)
      (doubledRow false row) = 0 := by
    unfold copySinglePalette
    rw [rowValue_copyFactor _ _ _ rfl width]
    exact copyFactor_zero row.ports low high edge edgeOccurs mismatch
  unfold weight doubledRawCode
  simp only [List.map_map, Function.comp_def]
  have leftZero : (code.left.map (fun r => rowValue (copySinglePalette (2 * arity) doubled).left
      (assignmentPair low high) (doubledRow false r))).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨row, rowOccurs, zero⟩)
  rw [leftZero, zero_mul]

/-- Exact partition value for a singleton right table of any arity. -/
theorem doubledCopySingleRawCode_value
    (relation : ∀ word, doubled (doubledWord word) = table word)
    (left : ∀ row ∈ code.left, row.label = 0 ∧ row.ports.length = arity)
    (right : ∀ row ∈ code.right, row.label = 0 ∧ row.ports.length = n)
    (incidence : ∀ edge : Fin code.edgeCount, (sidePorts code.left).count edge = 1) :
    holant (copySinglePalette (2 * arity) doubled) (doubledRawCode code) = holant (copySinglePalette arity table) code := by
  change (∑ assignment : Fin (code.edgeCount + code.edgeCount) → Fin 2,
    weight (copySinglePalette (2 * arity) doubled) (doubledRawCode code) assignment) =
    ∑ assignment : Fin code.edgeCount → Fin 2, weight (copySinglePalette arity table) code assignment
  exact sum_on_paired_assignments _ _
    (weight_same arity table doubled code relation left right)
    (weight_different arity doubled code (fun row h => (left row h).2) incidence)

/-- Exact original-field partition value for an ordered binary table and
its doubled four-port table. -/
theorem doubledRawCode_value (degree : ℕ) (f : (Fin 2 → Fin 2) → K) (g : (Fin 4 → Fin 2) → K)
    (raw : RawCode) (relation : ∀ u v : Fin 2, g ![u,u,v,v] = f ![u,v])
    (left : ∀ row ∈ raw.left, row.label = 0 ∧ row.ports.length = degree)
    (right : ∀ row ∈ raw.right, row.label = 0 ∧ row.ports.length = 2)
    (incidence : ∀ edge : Fin raw.edgeCount, (sidePorts raw.left).count edge = 1) :
    holant (doubledBinaryPalette degree g) (doubledRawCode raw) = holant (binaryPalette degree f) raw := by
  apply doubledCopySingleRawCode_value degree f g raw _ left right incidence
  intro word
  have wordEq : ![word 0,word 1] = word := by
    funext i
    fin_cases i <;> rfl
  rw [← wordEq, doubledWord_pair]
  exact relation _ _

end

section Roster

variable {K : Type} [Field K] {e : ℕ}

/-- A right table together with its replacement on the doubled incidence
word. Only the diagonal assignments can survive the left copies. -/
structure PairedRightTable (K : Type) where
  original : Statement.Signature K 2
  table : (Fin (2 * original.arity) → Fin 2) → K
  agrees : ∀ word, table (doubledWord word) = original.table word

/-- The signature of a paired right table, of twice the original arity. -/
def PairedRightTable.signature (row : PairedRightTable K) : Statement.Signature K 2 :=
  ⟨2 * row.original.arity, row.table⟩

end Roster

end SymPlGH.Bridge.CaiFuDoubledIncidence
