module

public import SymPlGH.Statement.Defs
public import Mathlib.Tactic

/-!
# Ordered incidence rows with two strands per edge

The low and high copies are adjacent in every row. Their order
is reversed at the right end of each edge, as required by parallel
doubling of a plane rotation system.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiFuDoubledIncidence

open SymPlGH.Statement

variable {e : ℕ}

/-- The first of the two strands of an edge on a shore. -/
def firstPort (side : Bool) (edge : Fin e) : Fin (e + e) :=
  if side then Fin.natAdd e edge else Fin.castAdd e edge

/-- The second of the two strands of an edge on a shore. -/
def secondPort (side : Bool) (edge : Fin e) : Fin (e + e) :=
  if side then Fin.castAdd e edge else Fin.natAdd e edge

/-- The doubled port list of a row: both strands of every original port. -/
def ports (side : Bool) (original : List (Fin e)) : List (Fin (e + e)) :=
  original.flatMap fun edge => [firstPort side edge, secondPort side edge]

/-- A doubled row has twice as many ports as the original row. -/
@[simp] theorem ports_length (side : Bool) (original : List (Fin e)) :
    (ports side original).length = 2 * original.length := by
  induction original with
  | nil => rfl
  | cons edge rest ih =>
    change ([firstPort side edge, secondPort side edge] ++ ports side rest).length = 2 * (rest.length + 1)
    rw [List.length_append, ih]
    simp
    omega

/-- The even positions of the doubled port list are the first copies of the original ports. -/
theorem ports_get_first (side : Bool) (original : List (Fin e)) (index : ℕ) (valid : index < original.length) :
    (ports side original)[2 * index]'(by rw [ports_length]; omega) = firstPort side original[index] := by
  induction original generalizing index with
  | nil => simp at valid
  | cons edge rest ih =>
    cases index with
    | zero => rfl
    | succ index =>
      have next : index < rest.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using valid
      exact ih index next

/-- The odd positions of the doubled port list are the second copies of the original ports. -/
theorem ports_get_second (side : Bool) (original : List (Fin e)) (index : ℕ) (valid : index < original.length) :
    (ports side original)[2 * index + 1]'(by rw [ports_length]; omega) = secondPort side original[index] := by
  induction original generalizing index with
  | nil => simp at valid
  | cons edge rest ih =>
    cases index with
    | zero => rfl
    | succ index =>
      have next : index < rest.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using valid
      exact ih index next

private theorem count_low_pair (side : Bool) (a b : Fin e) :
    [firstPort side a, secondPort side a].count (Fin.castAdd e b) = if a = b then 1 else 0 := by
  have bound := b.isLt
  cases side <;> simp [firstPort, secondPort, List.count_cons, Fin.ext_iff] <;> omega

private theorem count_high_pair (side : Bool) (a b : Fin e) :
    [firstPort side a, secondPort side a].count (Fin.natAdd e b) = if a = b then 1 else 0 := by
  have bound := a.isLt
  cases side <;> simp [firstPort, secondPort, List.count_cons, Fin.ext_iff] <;> omega

/-- Each low copy of an edge occurs in the doubled port list as often as the edge occurs in the
    original. -/
theorem count_low (side : Bool) (original : List (Fin e)) (edge : Fin e) :
    (ports side original).count (Fin.castAdd e edge) = original.count edge := by
  induction original with
  | nil => rfl
  | cons a rest ih =>
    change ([firstPort side a, secondPort side a] ++ ports side rest).count (Fin.castAdd e edge) = _
    rw [List.count_append, count_low_pair, ih]
    simp [List.count_cons, add_comm]

/-- Each high copy of an edge occurs in the doubled port list as often as the edge occurs in the
    original. -/
theorem count_high (side : Bool) (original : List (Fin e)) (edge : Fin e) :
    (ports side original).count (Fin.natAdd e edge) = original.count edge := by
  induction original with
  | nil => rfl
  | cons a rest ih =>
    change ([firstPort side a, secondPort side a] ++ ports side rest).count (Fin.natAdd e edge) = _
    rw [List.count_append, count_high_pair, ih]
    simp [List.count_cons, add_comm]

/-- Each side receives one new fixed signature label. -/
def doubledRow (side : Bool) (original : Row e) : Row (e + e) :=
  ⟨0, ports side original.ports⟩

/-- The position of the first strand of a port in the doubled row. -/
def firstIndex (side : Bool) (original : Row e) (index : Fin original.ports.length) :
    Fin (doubledRow side original).ports.length :=
  ⟨2 * index.val, by simp only [doubledRow, ports_length]; omega⟩

/-- The position of the second strand of a port in the doubled row. -/
def secondIndex (side : Bool) (original : Row e) (index : Fin original.ports.length) :
    Fin (doubledRow side original).ports.length :=
  ⟨2 * index.val + 1, by simp only [doubledRow, ports_length]; omega⟩

/-- The doubled row has, at the first copy of an index, the first port copy of the original port at
    that index. -/
theorem get_firstIndex (side : Bool) (original : Row e) (index : Fin original.ports.length) :
    (doubledRow side original).ports.get (firstIndex side original index) =
      firstPort side (original.ports.get index) :=
  ports_get_first side original.ports index.val index.isLt

/-- The doubled row has, at the second copy of an index, the second port copy of the original port
    at that index. -/
theorem get_secondIndex (side : Bool) (original : Row e) (index : Fin original.ports.length) :
    (doubledRow side original).ports.get (secondIndex side original index) =
      secondPort side (original.ports.get index) :=
  ports_get_second side original.ports index.val index.isLt

/-- In the doubled row, the port after the first copy of an index is the second copy of the same
    original port. -/
theorem next_firstIndex (side : Bool) (original : Row e) (index : Fin original.ports.length) :
    (doubledRow side original).nextPort (firstIndex side original index) =
      secondPort side (original.ports.get index) := by
  let row := doubledRow side original
  have indexEq : (⟨(2 * index.val + 1) % row.ports.length,
       Nat.mod_lt _ (Nat.zero_lt_of_lt (firstIndex side original index).isLt)⟩ : Fin row.ports.length) =
      secondIndex side original index :=
    Fin.ext (Nat.mod_eq_of_lt (secondIndex side original index).isLt)
  change row.ports.get ⟨(2 * index.val + 1) % row.ports.length, _⟩ = _
  rw [indexEq]
  exact get_secondIndex side original index

/-- In the doubled row, the port after the second copy of an index is the first copy of the
    original row's next port. -/
theorem next_secondIndex (side : Bool) (original : Row e) (index : Fin original.ports.length) :
    (doubledRow side original).nextPort (secondIndex side original index) =
      firstPort side (original.nextPort index) := by
  let row := doubledRow side original
  let next : Fin original.ports.length :=
    ⟨(index.val + 1) % original.ports.length, Nat.mod_lt _ (Nat.zero_lt_of_lt index.isLt)⟩
  have indexEq : (⟨(2 * index.val + 1 + 1) % row.ports.length,
       Nat.mod_lt _ (Nat.zero_lt_of_lt (secondIndex side original index).isLt)⟩ : Fin row.ports.length) =
      firstIndex side original next := by
    apply Fin.ext
    change (2 * index.val + 1 + 1) % (ports side original.ports).length =
      2 * ((index.val + 1) % original.ports.length)
    rw [ports_length, show 2 * index.val + 1 + 1 = 2 * (index.val + 1) by omega, Nat.mul_mod_mul_left]
  change row.ports.get ⟨(2 * index.val + 1 + 1) % row.ports.length, _⟩ = _
  rw [indexEq]
  exact get_firstIndex side original next

/-- Every position of a doubled row is the first or the second copy of a position of the original
    row. -/
theorem index_cases (side : Bool) (original : Row e) (index : Fin (doubledRow side original).ports.length) :
    ∃ old : Fin original.ports.length,
      index = firstIndex side original old ∨ index = secondIndex side original old := by
  have range : index.val < 2 * original.ports.length := by
    simpa only [doubledRow, ports_length] using index.isLt
  let old : Fin original.ports.length := ⟨index.val / 2, by omega⟩
  refine ⟨old, ?_⟩
  by_cases even : index.val % 2 = 0
  · left
    apply Fin.ext
    change index.val = 2 * (index.val / 2)
    omega
  · right
    apply Fin.ext
    change index.val = 2 * (index.val / 2) + 1
    omega

/-- The raw code with two strands per edge. -/
def doubledRawCode (original : RawCode) : RawCode :=
  ⟨original.edgeCount + original.edgeCount,
    original.left.map (doubledRow false), original.right.map (doubledRow true)⟩

/-- The side ports of the doubled rows are the doubled side ports. -/
theorem sidePorts_doubledRows (side : Bool) (rows : List (Row e)) :
    sidePorts (rows.map (doubledRow side)) = ports side (sidePorts rows) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    change ports side row.ports ++ sidePorts (rest.map (doubledRow side)) =
      ports side (row.ports ++ sidePorts rest)
    rw [ih]
    exact List.flatMap_append.symm

/-- Doubling rows that use each edge once gives rows that use each doubled edge once. -/
theorem doubledRows_incidence (side : Bool) (rows : List (Row e))
    (once : ∀ edge : Fin e, (sidePorts rows).count edge = 1) (edge : Fin (e + e)) :
    (sidePorts (rows.map (doubledRow side))).count edge = 1 := by
  obtain ⟨old, rfl⟩ := (finSumFinEquiv : Fin e ⊕ Fin e ≃ Fin (e + e)).surjective edge
  rw [sidePorts_doubledRows]
  cases old with
  | inl old => exact (count_low side _ old).trans (once old)
  | inr old => exact (count_high side _ old).trans (once old)

end SymPlGH.Bridge.CaiFuDoubledIncidence
