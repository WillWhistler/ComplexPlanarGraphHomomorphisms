module

public import SymPlGH.Complexity.Structured.MalTsevFullFrameSemantic
public import SymPlGH.Complexity.Structured.MalTsevPointwiseProgram
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.FramedListDedupByKey

/-!
# One source-paid projected-closure round with full witnesses

All ordered triples of supplied rows are combined under a fixed
finite-domain ternary table. The original and generated rows are
keyed by a supplied coordinate-index frame; first occurrences of
projected keys retain their complete assignment rows. This is the
physical step absent from the key-only saturation theorem. Termination
at the fixed projected-key bound and pinning belong to the closure loop.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevProjectedWitnessRound.F (d : ℕ) := finBitEncoding d
open MalTsevProjectedWitnessRound
abbrev MalTsevProjectedWitnessRound.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevProjectedWitnessRound.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevProjectedWitnessRound.Indices := listBitEncoding natBitEncoding
abbrev MalTsevProjectedWitnessRound.Input (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev Keyed (d : ℕ) :=
  prodBitEncoding (Row d) (Row d)

/-- Project a row to the supplied coordinate positions. Malformed
indices use the explicit default, exactly as the physical gather
machine does. -/
def malTsevProjectedKey {d : ℕ}
    (default : Fin d) (indices : List ℕ)
    (row : List (Fin d)) : List (Fin d) :=
  indices.map fun index => row[index]?.getD default

/-- The physically ordered candidate rows before key compression. -/
noncomputable def malTsevProjectedRoundCandidates {d : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (rows : List (List (Fin d))) : List (List (Fin d)) :=
  let pairs := rows.flatMap fun first =>
    rows.map fun second => (first, second)
  let triples := pairs.flatMap fun pair =>
    rows.map fun third => (pair, third)
  rows ++ triples.map (malTsevPointwiseProgram d default operation).run

/-- Keep the first complete row for each projected key. -/
noncomputable def malTsevProjectedWitnessRound {d : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (rows : List (List (Fin d))) : List (List (Fin d)) :=
  letI : BEq (List (Fin d)) := instBEqOfDecidableEq
  let candidates :=
    malTsevProjectedRoundCandidates default operation rows
  let keyed := candidates.map fun row =>
    (malTsevProjectedKey default indices row, row)
  (keyed.mapIdx fun position entry =>
    if position = (keyed.map Prod.fst).idxOf entry.1 then
      [entry] else []).flatten.map Prod.snd

/-- A complete standard-TM2 round with an exact run on every encoded
input. All outer loops are driven by physically framed input rows. -/
noncomputable def malTsevProjectedWitnessRoundProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (List ℕ × List (List (Fin d)))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let F := F d
  let R := Row d
  let Rs := Rows d
  let I := Indices
  let In := Input d
  let P := prodBitEncoding R R
  let K := Keyed d
  let indices : Program _ (List ℕ) In I :=
    projectFirst I Rs
  let rows : Program _ (List (List (Fin d))) In Rs :=
    projectSecond I Rs
  let pairs : Program _ (List (List (Fin d) × List (Fin d)))
      In (listBitEncoding P) :=
    (cartesianFramedList R R).comp (rows.fanout rows)
  let triples : Program _
      (List ((List (Fin d) × List (Fin d)) × List (Fin d)))
      In (listBitEncoding (prodBitEncoding P R)) :=
    (cartesianFramedList P R).comp (pairs.fanout rows)
  let generated : Program _ (List (List (Fin d)))
      In Rs :=
    (mapFramedList (malTsevPointwiseProgram d default operation)).comp
      triples
  let candidates : Program _ (List (List (Fin d)))
      In Rs :=
    (appendFramedList R).comp (rows.fanout generated)
  let keyOne : Program (List ℕ × List (Fin d))
      (List (Fin d) × List (Fin d))
      (prodBitEncoding I R) K := by
    let key : Program _ (List (Fin d))
        (prodBitEncoding I R) R :=
      (gatherFramedList F default).comp (swapProduct I R)
    let row : Program _ (List (Fin d))
        (prodBitEncoding I R) R := projectSecond I R
    exact key.fanout row
  let keyed : Program _
      (List (List (Fin d) × List (Fin d)))
      In (listBitEncoding K) :=
    (retainedWordRow keyOne).comp
      (indices.fanout candidates)
  let deduped : Program _
      (List (List (Fin d) × List (Fin d)))
      In (listBitEncoding K) :=
    (dedupFramedListByKey K R
      (projectFirst R R)).comp keyed
  exact (mapFramedList (projectSecond R R)).comp deduped

/-- The program computes one projected-witness round. -/
@[simp] theorem malTsevProjectedWitnessRoundProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (rows : List (List (Fin d))) :
    (malTsevProjectedWitnessRoundProgram d default operation).run
        (indices, rows) =
      malTsevProjectedWitnessRound default operation
        indices rows := by
  have hproj : (projectSecond (Row d) (Row d)).run =
      (Prod.snd :
        (List (Fin d) × List (Fin d)) → List (Fin d)) := by
    funext pair
    rfl
  simp [malTsevProjectedWitnessRoundProgram,
    malTsevProjectedWitnessRound,
    malTsevProjectedRoundCandidates,
    malTsevProjectedKey,
    dedupFramedListByKey_run,
    Function.comp_def, hproj]

/-- Deduplication never invents a complete row. Every printed row
is either one of the original rows or a pointwise combination of
three original rows. -/
theorem malTsevProjectedWitnessRound_subset_candidates
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ) (rows : List (List (Fin d)))
    (row : List (Fin d))
    (hrow : row ∈ malTsevProjectedWitnessRound
      default operation indices rows) :
    row ∈ malTsevProjectedRoundCandidates
      default operation rows := by
  let candidates :=
    malTsevProjectedRoundCandidates default operation rows
  let keyed := candidates.map fun entry =>
    (malTsevProjectedKey default indices entry, entry)
  let keyProgram : Program
      (List (Fin d) × List (Fin d))
      (List (Fin d))
      (Keyed d) (Row d) :=
    projectFirst (Row d) (Row d)
  have hproj : keyProgram.run =
      (Prod.fst :
        (List (Fin d) × List (Fin d)) → List (Fin d)) := by
    funext entry
    rfl
  have hrepr : malTsevProjectedWitnessRound
        default operation indices rows =
      ((dedupFramedListByKey (Keyed d) (Row d)
        keyProgram).run keyed).map Prod.snd := by
    simp [malTsevProjectedWitnessRound, candidates,
      keyed, keyProgram, dedupFramedListByKey_run, hproj]
  rw [hrepr] at hrow
  obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hrow
  have hkeyed : entry ∈ keyed :=
    mem_dedupFramedListByKey_run (Keyed d) (Row d)
      keyProgram keyed entry hentry
  obtain ⟨original, horiginal, hsame⟩ :=
    List.mem_map.mp hkeyed
  have : row = original := by
    rw [← heq, ← hsame]
  exact this ▸ horiginal

/-- One projected-closure round retains full related witnesses.
The semantic preservation premise is explicit; the machine itself
is total on malformed short rows. -/
theorem malTsevProjectedWitnessRound_sound
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (indices : List ℕ) (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      ∃ tuple : Fin n → Fin d,
        row = List.ofFn tuple ∧ relation tuple)
    (row : List (Fin d))
    (hrow : row ∈ malTsevProjectedWitnessRound
      default operation indices rows) :
    ∃ tuple : Fin n → Fin d,
      row = List.ofFn tuple ∧ relation tuple := by
  have hcandidates :=
    malTsevProjectedWitnessRound_subset_candidates
      default operation indices rows row hrow
  unfold malTsevProjectedRoundCandidates at hcandidates
  obtain hsource | hgenerated := List.mem_append.mp hcandidates
  · exact hrows row hsource
  · obtain ⟨triple, htriple, rfl⟩ :=
      List.mem_map.mp hgenerated
    rcases triple with ⟨⟨first, second⟩, third⟩
    obtain ⟨pair, hpair, hthird⟩ :=
      List.mem_flatMap.mp htriple
    obtain ⟨third', hthird', htripleEq⟩ :=
      List.mem_map.mp hthird
    obtain ⟨first', hfirst, hsecond⟩ :=
      List.mem_flatMap.mp hpair
    obtain ⟨second', hsecond', hpairEq⟩ :=
      List.mem_map.mp hsecond
    have hpairValues : (first', second') =
        (first, second) :=
      hpairEq.trans (Prod.mk.inj htripleEq).1
    have hfirstEq : first' = first :=
      (Prod.mk.inj hpairValues).1
    have hsecondEq : second' = second :=
      (Prod.mk.inj hpairValues).2
    have hthirdEq : third' = third :=
      (Prod.mk.inj htripleEq).2
    obtain ⟨tupleFirst, hrowFirst, hrelFirst⟩ :=
      hrows first' hfirst
    obtain ⟨tupleSecond, hrowSecond, hrelSecond⟩ :=
      hrows second' hsecond'
    obtain ⟨tupleThird, hrowThird, hrelThird⟩ :=
      hrows third' hthird'
    let result : Fin n → Fin d := fun slot =>
      operation (tupleFirst slot) (tupleSecond slot)
        (tupleThird slot)
    refine ⟨result, ?_, ?_⟩
    · rw [← hfirstEq, ← hsecondEq, ← hthirdEq,
        hrowFirst, hrowSecond, hrowThird]
      simpa [result,
        SymPlGH.Encoding.Table.entry_ofFn] using
        (malTsevPointwiseProgram_eq_ofFn d n default operation
          (List.ofFn tupleFirst) (List.ofFn tupleSecond)
          (List.ofFn tupleThird) (by simp) (by simp) (by simp))
    · exact hpreserves tupleFirst tupleSecond tupleThird
        hrelFirst hrelSecond hrelThird

/-- Key compression preserves exactly the generated projected keys,
even though it keeps only one complete row per key. -/
theorem mem_malTsevProjectedWitnessRound_key_iff
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ) (rows : List (List (Fin d)))
    (target : List (Fin d)) :
    target ∈ (malTsevProjectedWitnessRound
      default operation indices rows).map
        (malTsevProjectedKey default indices) ↔
    target ∈ (malTsevProjectedRoundCandidates
      default operation rows).map
        (malTsevProjectedKey default indices) := by
  let candidates :=
    malTsevProjectedRoundCandidates default operation rows
  let keyed := candidates.map fun entry =>
    (malTsevProjectedKey default indices entry, entry)
  let keyProgram : Program
      (List (Fin d) × List (Fin d))
      (List (Fin d))
      (Keyed d) (Row d) :=
    projectFirst (Row d) (Row d)
  have hproj : keyProgram.run =
      (Prod.fst :
        (List (Fin d) × List (Fin d)) → List (Fin d)) := by
    funext entry
    rfl
  have hrepr : malTsevProjectedWitnessRound
        default operation indices rows =
      ((dedupFramedListByKey (Keyed d) (Row d)
        keyProgram).run keyed).map Prod.snd := by
    simp [malTsevProjectedWitnessRound, candidates,
      keyed, keyProgram, dedupFramedListByKey_run, hproj]
  rw [hrepr]
  have hleft :
      (((dedupFramedListByKey (Keyed d) (Row d)
        keyProgram).run keyed).map Prod.snd).map
          (malTsevProjectedKey default indices) =
      ((dedupFramedListByKey (Keyed d) (Row d)
        keyProgram).run keyed).map keyProgram.run := by
    rw [List.map_map]
    apply List.map_congr_left
    intro entry hentry
    have hkeyed : entry ∈ keyed :=
      mem_dedupFramedListByKey_run (Keyed d) (Row d)
        keyProgram keyed entry hentry
    obtain ⟨original, _, hsame⟩ := List.mem_map.mp hkeyed
    rw [← hsame]
    rfl
  have hright : candidates.map
      (malTsevProjectedKey default indices) =
        keyed.map keyProgram.run := by
    simp [List.map_map, keyed, hproj, Function.comp_def]
  rw [hleft, hright]
  exact mem_keys_dedupFramedListByKey
    (Keyed d) (Row d) keyProgram keyed target

end SymPlGH.Complexity.Structured
