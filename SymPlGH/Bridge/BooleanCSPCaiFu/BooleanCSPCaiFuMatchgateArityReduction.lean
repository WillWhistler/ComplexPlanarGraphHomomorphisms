module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateTopDefect

/-!
# Algebraic arity reduction for the Cai–Fu matchgate obstruction

One zero pin or one adjacent diagonal trace strictly reduces the
arity of a non-matchgate signature and keeps its vacuum nonzero.
The descent applies to any actual family that supplies these two
ordered operations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian

variable {K : Type} [Field K] [CharZero K]

/-- Pinning the selected port to zero leaves the other physical ports
in increasing order. -/
def caiFuMatchgateZeroPin {n : ℕ} (table : Finset (Fin (n + 1)) → K)
    (removed : Fin (n + 1)) : Finset (Fin n) → K :=
  fun s => table (s.map removed.succAboveOrderEmb.toEmbedding)

omit [Field K] [CharZero K] in
/-- Pinning a port to zero keeps the coefficient of the empty set. -/
@[simp] theorem caiFuMatchgateZeroPin_empty {n : ℕ} (table : Finset (Fin (n + 1)) → K)
    (removed : Fin (n + 1)) : caiFuMatchgateZeroPin table removed ∅ = table ∅ := rfl

/-- The order embedding of `Fin n` into `Fin (n + 2)` missing the first two ports. -/
def caiFuHeadTracePorts (n : ℕ) : Fin n ↪o Fin (n + 2) :=
  (Fin.succAboveOrderEmb (0 : Fin (n + 1))).trans
    (Fin.succAboveOrderEmb (0 : Fin (n + 2)))

/-- The `i`-th remaining port after the head trace has index `i + 2`. -/
@[simp] theorem caiFuHeadTracePorts_val (n : ℕ) (i : Fin n) : (caiFuHeadTracePorts n i).val = i.val + 2 := by
  simp [caiFuHeadTracePorts]

private theorem caiFuHeadTracePorts_complete (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).map (caiFuHeadTracePorts n).toEmbedding ∪ {0, 1}) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  rcases le_or_gt 2 i.val with after | atHead
  · let j : Fin n := ⟨i.val - 2, by omega⟩
    have index : (caiFuHeadTracePorts n) j = i := Fin.ext (by rw [caiFuHeadTracePorts_val]; simp [j, after])
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, index⟩)
  · have head : i.val = 0 ∨ i.val = 1 := by omega
    have atFirst : i = 0 ∨ i = 1 := head.imp Fin.ext Fin.ext
    rcases atFirst with rfl | rfl <;> exact Finset.mem_union_right _ (by simp)

/-- Contract the first two adjacent ports with `[1,0,t]`. The output
retains their complement in its original order. -/
def caiFuMatchgateDiagonalTrace {n : ℕ} (table : Finset (Fin (n + 2)) → K)
    (t : K) : Finset (Fin n) → K :=
  fun s => table (s.map (caiFuHeadTracePorts n).toEmbedding) +
    t * table (s.map (caiFuHeadTracePorts n).toEmbedding ∪ {0, 1})

omit [CharZero K] in
/-- The diagonal trace at the empty set is `table ∅ + t * table {0, 1}`. -/
@[simp] theorem caiFuMatchgateDiagonalTrace_empty {n : ℕ}
    (table : Finset (Fin (n + 2)) → K) (t : K) :
    caiFuMatchgateDiagonalTrace table t ∅ = table ∅ + t * table {0, 1} := rfl

/-- Cai–Fu §5.1's descent operates on ordered tables. The operations
have their literal one-port and adjacent two-port coefficients. -/
theorem caiFuMatchgate_nonmatchgate_step_with_trigger {n : ℕ} (tailSize : 3 ≤ n)
    (table : Finset (Fin (n + 2)) → K) (vacuum : table ∅ ≠ 0)
    (nonmatchgate : ¬ CaiFuMatchgateIdentities table) :
    (∃ removed, ¬ CaiFuMatchgateIdentities (caiFuMatchgateZeroPin table removed)) ∨
      ∃ t : K, (t = 1 ∨ t = -1) ∧
        (t = -1 → table ∅ + table {0, 1} = 0) ∧
        caiFuMatchgateDiagonalTrace table t ∅ ≠ 0 ∧
        ¬ CaiFuMatchgateIdentities (caiFuMatchgateDiagonalTrace table t) := by
  classical
  by_cases pin : ∃ removed, ¬ CaiFuMatchgateIdentities (caiFuMatchgateZeroPin table removed)
  · exact Or.inl pin
  right
  simp only [not_exists, not_not] at pin
  let M := caiFuMatchgateVacuumSkew table
  let reference := fun s => table ∅ * pfaffianSet M s
  have refMGI : CaiFuMatchgateIdentities reference :=
    (caiFuMatchgateIdentities_pfaffianSet M (caiFuMatchgateVacuumSkew_skew table)).scale (table ∅)
  have proper : ∀ s : Finset (Fin (n + 2)), s ≠ Finset.univ → table s = reference s :=
    caiFuMatchgate_eq_proper_vacuumPfaffian table vacuum pin
  have defect : table Finset.univ ≠ reference Finset.univ := by
    intro full
    apply nonmatchgate
    have equality : table = reference := by
      funext s
      by_cases all : s = Finset.univ
      · simpa [all] using full
      · exact proper s all
    exact equality ▸ refMGI
  have before (i : Fin n) : (1 : Fin (n + 2)) < caiFuHeadTracePorts n i := by
    change 1 < (caiFuHeadTracePorts n i).val
    rw [caiFuHeadTracePorts_val]
    omega
  obtain ⟨t, signs, trigger, stillNonzero, remains⟩ :=
    caiFuMatchgate_topDefect_survives_headTrace_with_trigger
    table reference vacuum proper defect refMGI (caiFuHeadTracePorts n) 0 1 (by change (0 : ℕ) < 1; omega)
    before (caiFuHeadTracePorts_complete n) (by simpa using tailSize)
  exact ⟨t, signs, trigger, stillNonzero, remains⟩

/-- Even parity for an ordered table indexed by occupied port sets. -/
def CaiFuCoefficientEvenParity {n : ℕ} (table : Finset (Fin n) → K) : Prop :=
  ∀ s, Odd s.card → table s = 0

omit [CharZero K] in
/-- Pinning a port of an even-parity table to zero gives an even-parity table. -/
theorem CaiFuCoefficientEvenParity.zero_pin {n : ℕ} {table : Finset (Fin (n + 1)) → K}
    (even : CaiFuCoefficientEvenParity table) (removed : Fin (n + 1)) :
    CaiFuCoefficientEvenParity (caiFuMatchgateZeroPin table removed) := by
  intro s odd
  exact even _ (by simpa only [Finset.card_map] using odd)

omit [CharZero K] in
/-- The diagonal trace of an even-parity coefficient table has even parity. -/
theorem CaiFuCoefficientEvenParity.diagonal_trace {n : ℕ} {table : Finset (Fin (n + 2)) → K}
    (even : CaiFuCoefficientEvenParity table) (t : K) :
    CaiFuCoefficientEvenParity (caiFuMatchgateDiagonalTrace table t) := by
  intro s odd
  let support := s.map (caiFuHeadTracePorts n).toEmbedding
  have apart : Disjoint support ({0, 1} : Finset (Fin (n + 2))) := by
    apply Finset.disjoint_left.mpr
    intro x selected head
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp selected
    have position : caiFuHeadTracePorts n i = 0 ∨ caiFuHeadTracePorts n i = 1 := by simpa using head
    rcases position with h | h
    · have impossible : i.val + 2 = 0 := (caiFuHeadTracePorts_val n i).symm.trans (congrArg Fin.val h)
      omega
    · have impossible : i.val + 2 = 1 := (caiFuHeadTracePorts_val n i).symm.trans (congrArg Fin.val h)
      omega
  have card : support.card = s.card := Finset.card_map _
  have two : ({0, 1} : Finset (Fin (n + 2))).card = 2 := by
    have distinct : (0 : Fin (n + 2)) ≠ 1 := by
      intro same
      have h : (0 : ℕ) = 1 := congrArg Fin.val same
      omega
    simp [distinct]
  have card' : (support ∪ {0, 1}).card = s.card + 2 := by
    rw [Finset.card_union_of_disjoint apart, card, two]
  have odd' : Odd (support ∪ {0, 1}).card := by
    obtain ⟨j, hj⟩ := odd
    exact ⟨j + 1, by omega⟩
  change table support + t * table (support ∪ {0, 1}) = 0
  rw [even support (by simpa only [card] using odd), even _ odd', mul_zero, zero_add]

/-- An even-parity coefficient table of arity at most three satisfies the matchgate identities. -/
theorem CaiFuCoefficientEvenParity.matchgate_of_arity_le_three {n : ℕ}
    {table : Finset (Fin n) → K} (even : CaiFuCoefficientEvenParity table)
    (small : n ≤ 3) (vacuum : table ∅ ≠ 0) : CaiFuMatchgateIdentities table := by
  let M := caiFuMatchgateVacuumSkew table
  have exactTable : table = fun s => table ∅ * pfaffianSet M s := by
    funext s
    have size : s.card ≤ n := by simpa using Finset.card_le_univ s
    have sizes : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    rcases sizes with empty | one | two | three
    · rw [Finset.card_eq_zero.mp empty, pfaffianSet_empty, mul_one]
    · have odd : Odd s.card := ⟨0, by omega⟩
      have zero : pfaffianSet M s = 0 := pfaffianSet_zero_of_odd (fun i j => M i j) s odd
      rw [even _ odd, zero, mul_zero]
    · obtain ⟨i, j, distinct, rfl⟩ := Finset.card_eq_two.mp two
      exact caiFuMatchgate_vacuumPfaffian_pair table vacuum i j distinct
    · have odd : Odd s.card := ⟨1, by omega⟩
      have zero : pfaffianSet M s = 0 := pfaffianSet_zero_of_odd (fun i j => M i j) s odd
      rw [even _ odd, zero, mul_zero]
  exact exactTable ▸
    (caiFuMatchgateIdentities_pfaffianSet M (caiFuMatchgateVacuumSkew_skew table)).scale (table ∅)

/-- Any family of actually available signatures closed under these
ordered operations contains a four-port non-matchgate whenever it
contains one with nonzero vacuum at larger arity. -/
theorem caiFuMatchgate_exists_four_of_triggered_closed
    (available : ∀ n : ℕ, (Finset (Fin n) → K) → Prop)
    (pinClosed : ∀ {n} (table : Finset (Fin (n + 1)) → K) (removed : Fin (n + 1)),
      available (n + 1) table → available n (caiFuMatchgateZeroPin table removed))
    (traceClosed : ∀ {n} (table : Finset (Fin (n + 2)) → K) (t : K), (t = 1 ∨ t = -1) →
      (t = -1 → table ∅ + table {0, 1} = 0) →
      CaiFuCoefficientEvenParity table →
      table ∅ ≠ 0 →
      available (n + 2) table → available n (caiFuMatchgateDiagonalTrace table t))
    (n : ℕ) (arity : 4 ≤ n) (table : Finset (Fin n) → K)
    (actual : available n table) (even : CaiFuCoefficientEvenParity table) (vacuum : table ∅ ≠ 0)
    (nonmatchgate : ¬ CaiFuMatchgateIdentities table) :
    ∃ witness : Finset (Fin 4) → K, available 4 witness ∧ CaiFuCoefficientEvenParity witness ∧
      witness ∅ ≠ 0 ∧ ¬ CaiFuMatchgateIdentities witness := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases four : n = 4
    · subst n
      exact ⟨table, actual, even, vacuum, nonmatchgate⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    rcases caiFuMatchgate_nonmatchgate_step_with_trigger
        (show 3 ≤ m by omega) table vacuum nonmatchgate with
      ⟨removed, bad⟩ | ⟨t, signs, trigger, nonzero, bad⟩
    · exact ih (m + 1) (by omega) (by omega) _ (pinClosed table removed actual) (even.zero_pin removed) vacuum bad
    · by_cases three : m = 3
      · subst m
        exact (bad ((even.diagonal_trace t).matchgate_of_arity_le_three (by omega) nonzero)).elim
      · exact ih m (by omega) (by omega) _
          (traceClosed table t signs trigger even vacuum actual)
          (even.diagonal_trace t) nonzero bad

end SymPlGH.Bridge
