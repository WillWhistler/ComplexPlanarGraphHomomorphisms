module

public import SymPlGH.Bridge.Numeric.NumericMapReachabilityProgram

/-!
# Correctness of the costed numeric map closure

The machine is total on arbitrary numeric tables, including malformed
tables. On two actual `MapCode` successor rows and a valid start dart, all
intermediate numbers remain valid dart indices, and the final output
contains exactly the executable bounded reachable set.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Interpret a numeric reached row as a finite set of valid darts. -/
def numericMapReachSet (code : MapCode) (values : List ℕ) :
    Finset (Fin code.dartCount) :=
  Finset.univ.filter (fun dart => dart.val ∈ values)

/-- A dart lies in the reach set exactly when its index is among the values. -/
@[simp] theorem mem_numericMapReachSet
    (code : MapCode) (values : List ℕ)
    (dart : Fin code.dartCount) :
    dart ∈ numericMapReachSet code values ↔
      dart.val ∈ values := by
  simp [numericMapReachSet]

/-- Use validity proofs to lift the represented numbers to finite darts. -/
private def numericMapLiftReached
    (code : MapCode) (values : List ℕ)
    (hvalid : ∀ value ∈ values, value < code.dartCount) :
    List (Fin code.dartCount) :=
  values.pmap (fun value hvalue => ⟨value, hvalue⟩) hvalid

private theorem numericMapLiftReached_val
    (code : MapCode) (values : List ℕ)
    (hvalid : ∀ value ∈ values, value < code.dartCount) :
    (numericMapLiftReached code values hvalid).map Fin.val =
      values := by
  simp only [numericMapLiftReached, List.map_pmap]
  simpa only [id_eq, List.map_id] using
    (List.pmap_eq_map (f := id) hvalid)

private theorem mem_numericMapLiftReached_iff
    (code : MapCode) (values : List ℕ)
    (hvalid : ∀ value ∈ values, value < code.dartCount)
    (dart : Fin code.dartCount) :
    dart ∈ numericMapLiftReached code values hvalid ↔
      dart.val ∈ values := by
  constructor
  · intro hmem
    rw [← numericMapLiftReached_val code values hvalid]
    exact List.mem_map.mpr ⟨dart, hmem, rfl⟩
  · intro hmem
    rw [← numericMapLiftReached_val code values hvalid] at hmem
    obtain ⟨other, hother, hval⟩ := List.mem_map.mp hmem
    have heq : other = dart := Fin.val_injective hval
    exact heq ▸ hother

/-- A valid reached row stays valid after one round on actual finite
successor tables. -/
theorem numericMapReachRoundProgram_mapCode_valid
    (code : MapCode) (reached : List ℕ)
    (hvalid : ∀ value ∈ reached,
      value < code.dartCount) :
    ∀ value ∈ numericMapReachRoundProgram.run
      ((numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing), reached),
      value < code.dartCount := by
  intro value hvalue
  rcases (mem_numericMapReachRoundProgram_run
    _ _ reached value).mp hvalue with
    hprevious | hrotation | hpairing
  · exact hvalid value hprevious
  · rcases hrotation with ⟨index, hindex, hlookup⟩
    let dart : Fin code.dartCount := ⟨index, hvalid index hindex⟩
    have htable := numericSuccessorTable_getD code.rotation dart
    change (numericSuccessorTable code.rotation)[index]?.getD 0 =
      (code.rotation dart).val at htable
    rw [htable] at hlookup
    exact hlookup ▸ (code.rotation dart).isLt
  · rcases hpairing with ⟨index, hindex, hlookup⟩
    let dart : Fin code.dartCount := ⟨index, hvalid index hindex⟩
    have htable := numericSuccessorTable_getD code.pairing dart
    change (numericSuccessorTable code.pairing)[index]?.getD 0 =
      (code.pairing dart).val at htable
    rw [htable] at hlookup
    exact hlookup ▸ (code.pairing dart).isLt

/-- One machine round agrees with mathematical map closure for all
currently valid numeric rows. -/
theorem numericMapReachRoundProgram_mapCode_set
    (code : MapCode) (reached : List ℕ)
    (hvalid : ∀ value ∈ reached,
      value < code.dartCount) :
    numericMapReachSet code
        (numericMapReachRoundProgram.run
          ((numericSuccessorTable code.rotation,
            numericSuccessorTable code.pairing), reached)) =
      code.reachRound (numericMapReachSet code reached) := by
  let lifted := numericMapLiftReached code reached hvalid
  have hvalues : lifted.map Fin.val = reached :=
    numericMapLiftReached_val code reached hvalid
  have hset : lifted.toFinset =
      numericMapReachSet code reached := by
    ext dart
    simp only [List.mem_toFinset, mem_numericMapReachSet]
    exact mem_numericMapLiftReached_iff code reached hvalid dart
  ext dart
  simp only [mem_numericMapReachSet]
  have h := numericMapReachRoundProgram_mapCode_mem
    code lifted dart
  rw [hvalues, hset] at h
  exact h

/-- At every round count, the costed machine's reached row represents
exactly the corresponding iterate of the mathematical closure. -/
theorem numericMapReachRounds_mapCode
    (code : MapCode) (start : Fin code.dartCount)
    (rounds : ℕ) :
    let result := stateAfter numericMapReachMarkerStep
      ((numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing), [start.val])
      (List.replicate rounds ())
    result.1 =
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) ∧
      (∀ value ∈ result.2, value < code.dartCount) ∧
      numericMapReachSet code result.2 =
        (code.reachRound^[rounds]) {start} := by
  induction rounds with
  | zero =>
      simp only [List.replicate_zero, stateAfter_nil,
        Function.iterate_zero, id_eq, true_and]
      constructor
      · intro value hvalue
        have heq : value = start.val :=
          List.mem_singleton.mp hvalue
        simpa only [heq] using start.isLt
      · ext dart
        simp only [mem_numericMapReachSet, List.mem_singleton,
          Finset.mem_singleton, Fin.ext_iff]
  | succ rounds ih =>
      rw [List.replicate_succ', stateAfter_append_singleton]
      let previous := stateAfter numericMapReachMarkerStep
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing), [start.val])
        (List.replicate rounds ())
      rcases ih with ⟨htables, hvalid, hset⟩
      have hprevious : previous =
          ((numericSuccessorTable code.rotation,
            numericSuccessorTable code.pairing), previous.2) :=
        Prod.ext htables rfl
      simp only [numericMapReachMarkerStep]
      change previous.1 =
          (numericSuccessorTable code.rotation,
            numericSuccessorTable code.pairing) ∧
        (∀ value ∈ numericMapReachRoundProgram.run previous,
          value < code.dartCount) ∧
        numericMapReachSet code
            (numericMapReachRoundProgram.run previous) =
          (code.reachRound^[rounds + 1]) {start}
      rw [hprevious]
      refine ⟨rfl,
        numericMapReachRoundProgram_mapCode_valid
          code previous.2 hvalid, ?_⟩
      rw [numericMapReachRoundProgram_mapCode_set
        code previous.2 hvalid,
        hset, Function.iterate_succ_apply']

/-- The standard two-tape program returns precisely the physical bounded
reachability set when supplied the complete tables of a finite map. -/
theorem numericMapReachabilityProgram_mapCode_set
    (code : MapCode) (start : Fin code.dartCount) :
    numericMapReachSet code
      (numericMapReachabilityProgram.run
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing), start.val)) =
      code.reachableFrom start := by
  rw [numericMapReachabilityProgram_run,
    numericSuccessorTable_length]
  exact (numericMapReachRounds_mapCode code start code.dartCount).2.2

/-- Pointwise form of the costed reachability theorem. -/
theorem numericMapReachabilityProgram_mapCode_mem
    (code : MapCode) (start target : Fin code.dartCount) :
    target.val ∈ numericMapReachabilityProgram.run
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing), start.val) ↔
      target ∈ code.reachableFrom start := by
  rw [← mem_numericMapReachSet,
    numericMapReachabilityProgram_mapCode_set]

end SymPlGH.Bridge
