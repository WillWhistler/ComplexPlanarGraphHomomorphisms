module

public import SymPlGH.Complexity.Structured.MalTsevPrefixPinFoldProgram

/-!
# Correctness of consecutive prefix pins

For a supplied frame, the source-paid fold pins the first `k`
coordinates to a displayed target tuple. The induction retains the
relation-preservation and common-prefix invariant needed by each
indexed pin. The final row list is still a frame, including when
the pinned relation is empty.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The relation after fixing the first `k` coordinates to `target`. -/
def MalTsevPinnedPrefix {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (target : Fin n → Fin d) (k : ℕ) :
    (Fin n → Fin d) → Prop :=
  fun tuple => relation tuple ∧
    ∀ j : Fin n, j.val < k → tuple j = target j

/-- Pinning no coordinates leaves the relation unchanged. -/
theorem malTsevPinnedPrefix_zero
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (target : Fin n → Fin d) :
    MalTsevPinnedPrefix relation target 0 = relation := by
  funext tuple
  simp [MalTsevPinnedPrefix]

/-- Pinning `k + 1` coordinates is pinning `k` coordinates and then coordinate `k`. -/
theorem malTsevPinnedPrefix_succ
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (target : Fin n → Fin d)
    (k : ℕ) (hk : k < n) :
    (fun tuple =>
        MalTsevPinnedPrefix relation target k tuple ∧
          tuple ⟨k, hk⟩ = target ⟨k, hk⟩) =
      MalTsevPinnedPrefix relation target (k + 1) := by
  funext tuple
  apply propext
  constructor
  · rintro ⟨⟨hrelation, hbefore⟩, hcurrent⟩
    refine ⟨hrelation, ?_⟩
    intro j hj
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hj) with
      hlt | heq
    · exact hbefore j hlt
    · have hjk : j = ⟨k, hk⟩ := Fin.ext heq
      simpa [hjk] using hcurrent
  · rintro ⟨hrelation, hfixed⟩
    refine ⟨⟨hrelation, ?_⟩, ?_⟩
    · intro j hj
      exact hfixed j (by omega)
    · exact hfixed ⟨k, hk⟩ (by simp)

/-- For a Mal'tsev operation preserving the relation, the relation with its first `k` coordinates
    pinned to the target is also preserved. -/
theorem malTsevPinnedPrefix_preserves
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (target : Fin n → Fin d) (k : ℕ) :
    SymPlGH.PreservesRelation operation
      (MalTsevPinnedPrefix relation target k) := by
  intro first second third hfirst hsecond hthird
  refine ⟨hpreserves first second third
    hfirst.1 hsecond.1 hthird.1, ?_⟩
  intro j hj
  change operation (first j) (second j)
    (third j) = target j
  rw [hfirst.2 j hj, hsecond.2 j hj,
    hthird.2 j hj, hmalTsev.1]

private theorem prefixRows_length
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (k : ℕ) (hk : k ≤ n) :
    let entries := (List.ofFn target).mapIdx
      fun index value => (index, value)
    ∀ row ∈
      (stateAfter
        (malTsevPrefixPinFoldClient d default
          operation).run (markers, rows)
          (entries.take k)).2,
      row.length = n := by
  let entries := (List.ofFn target).mapIdx
    fun index value => (index, value)
  change ∀ row ∈
    (stateAfter
      (malTsevPrefixPinFoldClient d default
        operation).run (markers, rows)
        (entries.take k)).2,
      row.length = n
  by_cases hzero : k = 0
  · subst k
    simpa [entries, stateAfter] using hrows
  · have hne : entries.take k ≠ [] := by
      intro hempty
      have hlength := congrArg List.length hempty
      simp [entries] at hlength
      omega
    intro row hrow
    exact (malTsevPrefixPin_stateAfter_rowLength
      d default operation (markers, rows)
      (entries.take k) hne row hrow).trans hlen

/-- Every row printed after a canonical prefix has the original
assignment arity. This includes the empty-prefix output. -/
theorem malTsevPrefixPinFoldProgram_row_length
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (k : ℕ) (hk : k ≤ n) :
    let entries := (List.ofFn target).mapIdx
      fun index value => (index, value)
    ∀ row ∈
      ((malTsevPrefixPinFoldProgram d default
        operation).run
          ((markers, rows), entries.take k)).2,
      row.length = n := by
  simp only [malTsevPrefixPinFoldProgram_run]
  exact prefixRows_length default operation target
    markers hlen rows hrows k hk

/-- The costed prefix fold prints a frame of the exactly pinned
relation. The source frame and the Mal'tsev operation are supplied;
this theorem makes no claim to construct either of them. -/
theorem malTsevPrefixPinFoldProgram_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (target : Fin n → Fin d)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (k : ℕ) (hk : k ≤ n) :
    let entries := (List.ofFn target).mapIdx
      fun index value => (index, value)
    MalTsevFrame
      (MalTsevPinnedPrefix relation target k)
      (fun tuple => List.ofFn tuple ∈
        ((malTsevPrefixPinFoldProgram d default
          operation).run
            ((markers, rows), entries.take k)).2) := by
  let entries := (List.ofFn target).mapIdx
    fun index value => (index, value)
  dsimp only
  rw [malTsevPrefixPinFoldProgram_run]
  induction k with
  | zero =>
      simpa [entries, malTsevPinnedPrefix_zero,
        stateAfter] using hframe
  | succ k ih =>
      have hk0 : k < n := by omega
      have hentryBound : k < entries.length := by
        simp [entries]
        omega
      have hentry : entries[k] =
          (k, target ⟨k, hk0⟩) := by
        simp [entries, List.getElem_mapIdx]
      let old := stateAfter
        (malTsevPrefixPinFoldClient d default
          operation).run (markers, rows)
            (entries.take k)
      have hmarkers : old.1 = markers :=
        malTsevPrefixPin_stateAfter_markers
          d default operation (markers, rows)
            (entries.take k)
      have holdRows : ∀ row ∈ old.2,
          row.length = n := by
        exact prefixRows_length default operation
          target markers hlen rows hrows k
            (by omega)
      have holdFrame : MalTsevFrame
          (MalTsevPinnedPrefix relation target k)
          (fun tuple => List.ofFn tuple ∈ old.2) :=
        ih (by omega)
      have hconstant : ∀ first second,
          MalTsevPinnedPrefix relation target k first →
          MalTsevPinnedPrefix relation target k second →
          ∀ j : Fin n, j.val < k →
            first j = second j := by
        intro first second hfirst hsecond j hj
        exact (hfirst.2 j hj).trans
          (hsecond.2 j hj).symm
      have hstep :=
        malTsevIndexedPinCompressedProgram_isFrame
          default operation hmalTsev
          (MalTsevPinnedPrefix relation target k)
          (malTsevPinnedPrefix_preserves operation
            hmalTsev relation hpreserves target k)
          old.2 holdRows holdFrame old.1
          ((congrArg List.length hmarkers).trans hlen)
          ⟨k, hk0⟩
          (target ⟨k, hk0⟩) hconstant
      rw [malTsevPinnedPrefix_succ relation target k hk0]
        at hstep
      have htake : entries.take (k + 1) =
          entries.take k ++ [entries[k]] :=
        List.take_succ_eq_append_getElem hentryBound
      rw [htake, stateAfter_append_singleton,
        hentry]
      simpa [malTsevPrefixPinFoldClient_run,
        malTsevPrefixPinStep] using hstep

end SymPlGH.Complexity.Structured
