module

public import SymPlGH.Bridge.Numeric.NumericMapReachabilityCorrect
public import SymPlGH.Bridge.Numeric.NumericReachableMinimumProgram
public import SymPlGH.Source.Map.MapComponentQuotient

/-!
# Canonical numeric name of a finite-map component

The standard TM2 reachability machine enumerates a map component. A
framed minimum fold names it by its least dart. On complete successor
tables this is exactly the minimum of the generated-component setoid.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_numericMapComponentRootProgram := natBitEncoding
abbrev NumericMapComponentRootProgram.L := listBitEncoding N_numericMapComponentRootProgram
open NumericMapComponentRootProgram
abbrev NumericMapComponentRootProgram.Tables := prodBitEncoding L L
abbrev NumericMapComponentRootProgram.Input := prodBitEncoding Tables N_numericMapComponentRootProgram

/-- Standard TM2 name of the component containing one numeric dart. -/
noncomputable def numericMapComponentRootProgram :
    Program ((List ℕ × List ℕ) × ℕ) ℕ Input N_numericMapComponentRootProgram := by
  let start : Program _ _ Input N_numericMapComponentRootProgram := projectSecond Tables N_numericMapComponentRootProgram
  exact numericReachedMinimumProgram.comp
    (start.fanout numericMapReachabilityProgram)

/-- The component root program returns the minimum of the reached darts. -/
@[simp] theorem numericMapComponentRootProgram_run
    (tables : List ℕ × List ℕ) (start : ℕ) :
    numericMapComponentRootProgram.run (tables, start) =
      (numericMapReachabilityProgram.run
        (tables, start)).foldl min start := by
  simp [numericMapComponentRootProgram]

private theorem foldl_min_le_member
    (seed : ℕ) (row : List ℕ) (value : ℕ)
    (hmember : value ∈ row) :
    row.foldl min seed ≤ value := by
  induction row generalizing seed with
  | nil => simp at hmember
  | cons head tail ih =>
      rcases List.mem_cons.mp hmember with heq | htail
      · subst head
        exact (numericMinimumPrefix_le (min seed value) tail).trans
          (min_le_right seed value)
      · simpa only [List.foldl_cons] using
          ih (min seed head) htail

private theorem le_foldl_min
    (lower seed : ℕ) (row : List ℕ)
    (hseed : lower ≤ seed)
    (hrow : ∀ value ∈ row, lower ≤ value) :
    lower ≤ row.foldl min seed := by
  induction row generalizing seed with
  | nil => simpa using hseed
  | cons head tail ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact le_min hseed (hrow head (by simp))
      · intro value hvalue
        exact hrow value (by simp [hvalue])

/-- On actual finite-map successor tables the machine returns the
least dart in the generated rotation/pairing component. -/
theorem numericMapComponentRootProgram_mapCode
    (code : MapCode) (hwell : code.WellFormed)
    (start : Fin code.dartCount) :
    numericMapComponentRootProgram.run
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing), start.val) =
      (FiniteSetoid.classMinimum
        (Relation.EqvGen.setoid code.ComponentStep) start).val := by
  let relation := Relation.EqvGen.setoid code.ComponentStep
  let chosen := FiniteSetoid.classMinimum relation start
  let row := numericMapReachabilityProgram.run
    ((numericSuccessorTable code.rotation,
      numericSuccessorTable code.pairing), start.val)
  have hvalid : ∀ value ∈ row, value < code.dartCount := by
    simpa only [row, numericMapReachabilityProgram_run,
      numericSuccessorTable_length] using
      (numericMapReachRounds_mapCode code start code.dartCount).2.1
  have hseed : chosen.val ≤ start.val :=
    Fin.val_le_of_le
      (FiniteSetoid.classMinimum_le relation start start
        (Setoid.refl start))
  have hrow : ∀ value ∈ row, chosen.val ≤ value := by
    intro value hvalue
    let target : Fin code.dartCount := ⟨value, hvalid value hvalue⟩
    have hrelated : relation.r start target :=
      (code.mem_reachableFrom_iff_eqvGen hwell start target).mp
        ((numericMapReachabilityProgram_mapCode_mem
          code start target).mp hvalue)
    exact Fin.val_le_of_le
      (FiniteSetoid.classMinimum_le relation start target hrelated)
  have hmember : chosen.val ∈ row :=
    (numericMapReachabilityProgram_mapCode_mem
      code start chosen).mpr
      ((code.mem_reachableFrom_iff_eqvGen hwell start chosen).mpr
        (FiniteSetoid.related_classMinimum relation start))
  rw [numericMapComponentRootProgram_run]
  exact Nat.le_antisymm
    (foldl_min_le_member start.val row chosen.val hmember)
    (le_foldl_min chosen.val start.val row hseed hrow)

/-- Two dart numbers have the same computed component name exactly
when the darts belong to the same generated component. -/
theorem numericMapComponentRootProgram_eq_iff
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    numericMapComponentRootProgram.run
      ((numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing), first.val) =
    numericMapComponentRootProgram.run
      ((numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing), second.val) ↔
      Relation.EqvGen code.ComponentStep first second := by
  rw [numericMapComponentRootProgram_mapCode code hwell first,
    numericMapComponentRootProgram_mapCode code hwell second]
  constructor
  · intro h
    have hmin :
        FiniteSetoid.classMinimum
          (Relation.EqvGen.setoid code.ComponentStep) first =
        FiniteSetoid.classMinimum
          (Relation.EqvGen.setoid code.ComponentStep) second :=
      Fin.val_injective h
    have hleft : Relation.EqvGen code.ComponentStep first
        (FiniteSetoid.classMinimum
          (Relation.EqvGen.setoid code.ComponentStep) first) :=
      FiniteSetoid.related_classMinimum
        (Relation.EqvGen.setoid code.ComponentStep) first
    have hright : Relation.EqvGen code.ComponentStep second
        (FiniteSetoid.classMinimum
          (Relation.EqvGen.setoid code.ComponentStep) second) :=
      FiniteSetoid.related_classMinimum
        (Relation.EqvGen.setoid code.ComponentStep) second
    rw [hmin] at hleft
    exact Relation.EqvGen.trans first _ second hleft
      (Relation.EqvGen.symm second _ hright)
  · intro h
    exact congrArg Fin.val
      (FiniteSetoid.classMinimum_eq_of_related _ h)

end SymPlGH.Bridge
